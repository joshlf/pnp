/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet75PreUnificationSearchCore

/-!
# Soundness, Completeness, Non-MGU, and Infinite-Unifier Sharpness (Huet 1975)

This module proves the flagship theorems of Gérard P. Huet, *"A unification algorithm for typed
λ-calculus"*, *Theoretical Computer Science* **1**(1):27–57 (June 1975),
`doi:10.1016/0304-3975(75)90011-0`, over the intrinsically typed `η`-long `β`-normal calculus
(`PNP.Huet75SimplyTypedRigidFlexCore`) and pre-unification search rules
(`PNP.Huet75PreUnificationSearchCore`).

## Flagship Theorems

1. **Flagship Theorem 1 — Soundness and Completeness of Huet's Pre-Unification Tree
   (`HuetPreUnify`):**
   - **Soundness (`huet_preUnify_sound_const`, `huet_preUnify_sound_unconditional`):** Every
     success leaf (purely flexible–flexible disagreement set) in Huet's pre-unification search tree
     yields a genuine higher-order unifier of the root disagreement set (both ground-completed when
     base constants exist and unconditionally via fresh base meta-variables).
   - **Completeness / Semi-Decidability (`huet_preUnify_complete`,
     `huet_preUnify_iff_unifiable`):** Whenever a finite disagreement set `E` admits ANY
     higher-order unifier `θ`, Huet's pre-unification tree contains a finite success path reaching
     a purely flexible–flexible leaf with accumulated pre-unifier `σ` more general than `θ` on all
     original meta-variables (`MoreGeneralOn V σ θ`), proved by nested strong induction on the
     lexicographic measure `(substMeasure V θ, eqsSize E)`.
2. **Flagship Theorem 2 — Failure of Most General Unifiers (`MGU`) and Infinite Minimal-Unifier
   Sharpness:**
   - **Non-Existence of MGU in 2nd-Order Unification (`mgu2_no_mgu`, `mgu2_exact_four_unifiers`):**
     On the classic 2nd-order equation `F(a) =?= g(a, a)` (unary `F : ι → ι`, constant `a : ι`,
     binary `g : ι → ι → ι`), we classify the exact set of all unifiers as the four ground terms
     `λx. g(a, a)`, `λx. g(x, a)`, `λx. g(a, x)`, and `λx. g(x, x)`, prove all four are pairwise
     incomparable under `MoreGeneralOn {F}`, and deduce that NO single MGU subsumes them.
   - **Infinite Minimal-Unifier & Non-Termination Witness (`iterEq_exact_unifiers`,
     `iterEq_no_finite_csu`, `iterEq_huet_infinite_chain`):** On `F(g(a)) =?= g(F(a))`, we prove
     that EVERY Church-style iterate `λx. g^n(x)` (`n : Nat`) is a distinct, ground, pairwise
     incomparable minimal unifier, classify ALL unifiers as `{λx. g^n(x) | n : Nat}`, rule out any
     finite complete set of unifiers (`CSU`), and explicitly construct an infinite family of
     unbounded-depth `HuetReach` derivations (`n` Imitation steps + `1` Projection step) in Huet's
     search tree.
   - **Concrete `rfl` / `decide` Execution Witnesses:** Direct kernel-reduced traces of
     `generalBindings`, `SIMPL`, Imitation, Projection, and rigid–rigid clash rejection on concrete
     2nd-order equations.

## Prior Art and Scope

* **Prior art:** Huet (1973, undecidability of third-order unification), Huet (1975, TCS,
  `doi:10.1016/0304-3975(75)90011-0`), Snyder & Gallier (1989), Miller (1991), Dowek (2001),
  Goldfarb (1981, undecidability of 2nd-order unification), and prior mechanizations in
  Isabelle/HOL (Vukmirović–Blanchette–Heule) and Coq (Spies–Forster).
* **Scope:** This module proves soundness and completeness of Huet's pre-unification tree,
  exact MGU failure on `F(a) =?= g(a, a)`, infinite minimal unifiers and infinite Imitation
  branching on `F(g(a)) =?= g(F(a))`, and concrete kernel-checked execution witnesses. It does not
  formalize Goldfarb's Diophantine reduction for full undecidability of 2nd-order unification.
-/

namespace PNP.Huet75SoundnessCompletenessUndecTheorem

open PNP.Huet75SimplyTypedRigidFlexCore
open PNP.Huet75PreUnificationSearchCore

/-! ## Section 1: Flagship Theorem 1 — Soundness & Completeness of Huet's Pre-Unification Tree -/

section SoundnessAndCompleteness

variable {B C : Type} {constTy : C → STy B}

/-- A successful pre-unification derivation in Huet's search tree: starting from disagreement set
    `E` with fresh counter `nextId`, reaches a purely flexible–flexible leaf `E_f` accumulating
    pre-unifier `σ`. -/
def HuetPreUnify [DecidableEq B] (constTy : C → STy B)
    (E : DisagreementSet constTy) (nextId : Nat) (σ : Subst constTy) : Prop :=
  ∃ (E_f : DisagreementSet constTy) (nextId' : Nat),
    HuetReach constTy E nextId E_f σ nextId' ∧ IsFlexFlex E_f

/-- Canonical strictly fresh starting ID strictly exceeding every meta-variable ID in `V`. -/
def freshStart (V : Finset (MVar B)) : Nat :=
  1 + ∑ m ∈ V, m.id

/-- Every meta-variable in `V` has ID strictly below `freshStart V`. -/
theorem freshBound_freshStart [DecidableEq B] (V : Finset (MVar B)) :
    FreshBound (freshStart V) V := by
  intro m hm
  unfold freshStart
  have hle : ∀ (S : Finset (MVar B)), m ∈ S → m.id ≤ ∑ x ∈ S, x.id := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; cases h
    | insert a s ha ih =>
        intro hmem
        rw [Finset.sum_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · omega
        · have h1 := ih hs
          omega
  have h := hle V hm
  omega

/-- **Flagship Theorem 1a (Soundness with Ground Completion):**
    Given a base constant `c_b : b` for each base type `b : B`, every success leaf of Huet's
    pre-unification search tree yields a concrete genuine higher-order unifier of `E` by composing
    the accumulated pre-unifier `σ` with `flexFlexConstSubst baseConst`. -/
theorem huet_preUnify_sound_const [DecidableEq B]
    (baseConst : ∀ b : B, { c : C // constTy c = .base b })
    {E : DisagreementSet constTy} {nextId : Nat} {σ : Subst constTy}
    (hpre : HuetPreUnify constTy E nextId σ) :
    IsUnifier (Subst.comp (flexFlexConstSubst baseConst) σ) E := by
  rcases hpre with ⟨E_f, nextId', hreach, hff⟩
  exact huetReach_sound hreach (flexFlex_unifiable_const baseConst E_f hff)

/-- **Flagship Theorem 1b (Unconditional Signature-Free Soundness):**
    Even without any signature constants, every success leaf `(E_f, σ)` of Huet's pre-unification
    search tree extends to a genuine higher-order unifier `Subst.comp τ σ` of `E`. -/
theorem huet_preUnify_sound_unconditional [DecidableEq B]
    {E : DisagreementSet constTy} {nextId : Nat} {σ : Subst constTy}
    (hpre : HuetPreUnify constTy E nextId σ) :
    ∃ τ : Subst constTy, IsUnifier (Subst.comp τ σ) E := by
  rcases hpre with ⟨E_f, nextId', hreach, hff⟩
  exact ⟨flexFlexMVarSubst nextId',
    huetReach_sound hreach (flexFlex_unifiable_unconditional nextId' E_f hff)⟩

/-- Helper splitting a disagreement set into either purely flex–flex or a first non-flex–flex equation. -/
theorem split_nonFlexFlex (E : DisagreementSet constTy) :
    IsFlexFlex E ∨ ∃ E₁ eq E₂, E = E₁ ++ eq :: E₂ ∧ ¬ IsFlexFlexEq eq := by
  induction E with
  | nil =>
      exact Or.inl (fun _ h => by cases h)
  | cons eq rest ih =>
      by_cases hff : eq.lhs.isFlexHead = true ∧ eq.rhs.isFlexHead = true
      · rcases ih with hrest | ⟨E₁, eq', E₂, hsplit, hnot⟩
        · refine Or.inl (fun e he => ?_)
          cases he with
          | head => exact hff
          | tail _ hmem => exact hrest e hmem
        · refine Or.inr ⟨eq :: E₁, eq', E₂, ?_, hnot⟩
          simp [hsplit]
      · exact Or.inr ⟨[], eq, rest, rfl, hff⟩

/-- Helper showing `fvarsEqs` distributes over list append. -/
theorem fvarsEqs_append [DecidableEq B] (E₁ E₂ : DisagreementSet constTy) :
    fvarsEqs (E₁ ++ E₂) = fvarsEqs E₁ ∪ fvarsEqs E₂ := by
  induction E₁ with
  | nil => simp [fvarsEqs]
  | cons eq rest ih =>
      simp only [List.cons_append, fvarsEqs, ih, Finset.union_assoc]

/-- Helper bounding `fvarsEqs` after a `SIMPL` rigid–rigid decomposition step. -/
theorem fvarsEqs_simpl_subset [DecidableEq B] (E₁ E₂ : DisagreementSet constTy)
    {Γ : List (STy B)} {σ : STy B} {b : B}
    (h : Head constTy Γ σ) (sp₁ sp₂ : Spine constTy Γ σ b) :
    fvarsEqs (E₁ ++ decompSpine sp₁ sp₂ ++ E₂) ⊆
      fvarsEqs (E₁ ++ ⟨Γ, b, .app h sp₁, .app h sp₂⟩ :: E₂) := by
  intro m hm
  rw [fvarsEqs_append, fvarsEqs_append] at hm
  rw [fvarsEqs_append, fvarsEqs]
  rcases Finset.mem_union.mp hm with h1d | h2
  · rcases Finset.mem_union.mp h1d with h1 | hd
    · exact Finset.mem_union_left _ h1
    · have hsp := fvarsEqs_decompSpine_subset sp₁ sp₂ hd
      refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      simp only [BaseEq.fvars, Term.fvars]
      rcases Finset.mem_union.mp hsp with hsp₁ | hsp₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsp₁)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hsp₂)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)

/-- Core inductive proof of Huet's Pre-Unification Completeness Theorem by nested strong induction
    on the lexicographic measure `(substMeasure V θ, eqsSize E)`. -/
theorem huet_preUnify_complete_aux [DecidableEq B] :
    ∀ (M : Nat) (S : Nat) (E : DisagreementSet constTy) (V : Finset (MVar B))
      (nextId : Nat) (θ : Subst constTy),
    substMeasure V θ ≤ M →
    eqsSize E ≤ S →
    fvarsEqs E ⊆ V →
    FreshBound nextId V →
    IsUnifier θ E →
    ∃ (E_f : DisagreementSet constTy) (σ : Subst constTy) (nextId' : Nat),
      HuetReach constTy E nextId E_f σ nextId' ∧
      IsFlexFlex E_f ∧
      MoreGeneralOn V σ θ := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ihM =>
      intro S
      induction S using Nat.strongRecOn with
      | ind S ihS =>
          intro E V nextId θ hM hS hfv hfb hunif
          rcases split_nonFlexFlex E with hff | ⟨E₁, eq, E₂, rfl, hnotff⟩
          · refine ⟨E, Subst.id constTy, nextId, HuetReach.refl E nextId, hff, ?_⟩
            exact ⟨θ, fun m _ => applySubst_etaHead_mvar_nil θ m⟩
          · rcases eq with ⟨Γ, b, lhs, rhs⟩
            cases lhs with
            | app h₁ sp₁ =>
                cases rhs with
                | app h₂ sp₂ =>
                    cases h₁ with
                    | mvar F =>
                        cases h₂ with
                        | mvar G =>
                            exact absurd ⟨rfl, rfl⟩ hnotff
                        | const c =>
                            rcases huet_lifting_flexRigid_left E₁ E₂ F sp₁ (.const c) rfl sp₂
                              V nextId hfv hfb θ hunif with
                              ⟨E', β, nextId', V', θ', hstep, hunif', hfv', hfb', hfac, hdrop⟩
                            rcases ihM (substMeasure V' θ') (by omega) (eqsSize E') E' V' nextId' θ'
                              (Nat.le_refl _) (Nat.le_refl _) hfv' hfb' hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, ρ, hρ⟩
                            refine ⟨E_f, Subst.comp σ_tail β, nextId_f,
                              HuetReach.step hstep hreach, hff, ρ, fun m hm => ?_⟩
                            have ⟨hsub, hcomp⟩ := hfac m hm
                            calc
                              applySubst ρ (Subst.comp σ_tail β m)
                                  = applySubst (Subst.comp ρ σ_tail) (β m) :=
                                applySubst_comp ρ σ_tail (β m)
                              _ = applySubst θ' (β m) :=
                                applySubst_congr (β m) (fun x hx => hρ x (hsub hx))
                              _ = θ m := hcomp
                        | bvar v =>
                            rcases huet_lifting_flexRigid_left E₁ E₂ F sp₁ (.bvar v) rfl sp₂
                              V nextId hfv hfb θ hunif with
                              ⟨E', β, nextId', V', θ', hstep, hunif', hfv', hfb', hfac, hdrop⟩
                            rcases ihM (substMeasure V' θ') (by omega) (eqsSize E') E' V' nextId' θ'
                              (Nat.le_refl _) (Nat.le_refl _) hfv' hfb' hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, ρ, hρ⟩
                            refine ⟨E_f, Subst.comp σ_tail β, nextId_f,
                              HuetReach.step hstep hreach, hff, ρ, fun m hm => ?_⟩
                            have ⟨hsub, hcomp⟩ := hfac m hm
                            calc
                              applySubst ρ (Subst.comp σ_tail β m)
                                  = applySubst (Subst.comp ρ σ_tail) (β m) :=
                                applySubst_comp ρ σ_tail (β m)
                              _ = applySubst θ' (β m) :=
                                applySubst_congr (β m) (fun x hx => hρ x (hsub hx))
                              _ = θ m := hcomp
                    | const c₁ =>
                        cases h₂ with
                        | mvar F =>
                            rcases huet_lifting_rigidFlex_right E₁ E₂ (.const c₁) rfl sp₁ F sp₂
                              V nextId hfv hfb θ hunif with
                              ⟨E', β, nextId', V', θ', hstep, hunif', hfv', hfb', hfac, hdrop⟩
                            rcases ihM (substMeasure V' θ') (by omega) (eqsSize E') E' V' nextId' θ'
                              (Nat.le_refl _) (Nat.le_refl _) hfv' hfb' hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, ρ, hρ⟩
                            refine ⟨E_f, Subst.comp σ_tail β, nextId_f,
                              HuetReach.step hstep hreach, hff, ρ, fun m hm => ?_⟩
                            have ⟨hsub, hcomp⟩ := hfac m hm
                            calc
                              applySubst ρ (Subst.comp σ_tail β m)
                                  = applySubst (Subst.comp ρ σ_tail) (β m) :=
                                applySubst_comp ρ σ_tail (β m)
                              _ = applySubst θ' (β m) :=
                                applySubst_congr (β m) (fun x hx => hρ x (hsub hx))
                              _ = θ m := hcomp
                        | const c₂ =>
                            have heq := hunif _ (List.mem_append.mpr (Or.inr (List.Mem.head _)))
                            simp only [applySubst] at heq
                            have hsame := sameRigidHead_of_app_eq (h₁ := .const c₁)
                              (h₂ := .const c₂) rfl rfl heq
                            have hc : c₁ = c₂ := by
                              have hk := (SameRigidHead.toRigidKey_eq hsame).1
                              simp only [Head.toRigidKey, Option.some.injEq, Sum.inl.injEq] at hk
                              exact hk
                            subst hc
                            have hsp := spine_eq_of_app_eq (.const c₁) heq
                            have hdecomp := (isUnifier_decompSpine_iff θ sp₁ sp₂).mpr hsp
                            let E' := E₁ ++ decompSpine sp₁ sp₂ ++ E₂
                            have hunif' : IsUnifier θ E' := by
                              intro e he
                              rw [List.mem_append, List.mem_append] at he
                              rcases he with (h1 | hd) | h2
                              · exact hunif e (List.mem_append.mpr (Or.inl h1))
                              · exact hdecomp e hd
                              · exact hunif e (List.mem_append.mpr (Or.inr (List.Mem.tail _ h2)))
                            have hfv' : fvarsEqs E' ⊆ V :=
                              Finset.Subset.trans (fvarsEqs_simpl_subset E₁ E₂ (.const c₁) sp₁ sp₂) hfv
                            have hlt : eqsSize E' < S :=
                              Nat.lt_of_lt_of_le (simpl_eqsSize_lt E₁ E₂ (.const c₁) sp₁ sp₂) hS
                            rcases ihS (eqsSize E') hlt E' V nextId θ hM (Nat.le_refl _) hfv' hfb hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, hmg⟩
                            refine ⟨E_f, Subst.comp σ_tail (Subst.id constTy), nextId_f,
                              HuetReach.step (HuetStep.simpl (.const c₁) rfl sp₁ sp₂ nextId) hreach,
                              hff, ?_⟩
                            simpa [Subst.comp_id_right] using hmg
                        | bvar v₂ =>
                            have heq := hunif _ (List.mem_append.mpr (Or.inr (List.Mem.head _)))
                            simp only [applySubst] at heq
                            have hsame := sameRigidHead_of_app_eq (h₁ := .const c₁)
                              (h₂ := .bvar v₂) rfl rfl heq
                            have hk := (SameRigidHead.toRigidKey_eq hsame).1
                            simp [Head.toRigidKey] at hk
                    | bvar v₁ =>
                        cases h₂ with
                        | mvar F =>
                            rcases huet_lifting_rigidFlex_right E₁ E₂ (.bvar v₁) rfl sp₁ F sp₂
                              V nextId hfv hfb θ hunif with
                              ⟨E', β, nextId', V', θ', hstep, hunif', hfv', hfb', hfac, hdrop⟩
                            rcases ihM (substMeasure V' θ') (by omega) (eqsSize E') E' V' nextId' θ'
                              (Nat.le_refl _) (Nat.le_refl _) hfv' hfb' hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, ρ, hρ⟩
                            refine ⟨E_f, Subst.comp σ_tail β, nextId_f,
                              HuetReach.step hstep hreach, hff, ρ, fun m hm => ?_⟩
                            have ⟨hsub, hcomp⟩ := hfac m hm
                            calc
                              applySubst ρ (Subst.comp σ_tail β m)
                                  = applySubst (Subst.comp ρ σ_tail) (β m) :=
                                applySubst_comp ρ σ_tail (β m)
                              _ = applySubst θ' (β m) :=
                                applySubst_congr (β m) (fun x hx => hρ x (hsub hx))
                              _ = θ m := hcomp
                        | const c₂ =>
                            have heq := hunif _ (List.mem_append.mpr (Or.inr (List.Mem.head _)))
                            simp only [applySubst] at heq
                            have hsame := sameRigidHead_of_app_eq (h₁ := .bvar v₁)
                              (h₂ := .const c₂) rfl rfl heq
                            have hk := (SameRigidHead.toRigidKey_eq hsame).1
                            simp [Head.toRigidKey] at hk
                        | bvar v₂ =>
                            have heq := hunif _ (List.mem_append.mpr (Or.inr (List.Mem.head _)))
                            simp only [applySubst] at heq
                            have hsame := sameRigidHead_of_app_eq (h₁ := .bvar v₁)
                              (h₂ := .bvar v₂) rfl rfl heq
                            have hvn : v₁.toNat = v₂.toNat := by
                              have hk := (SameRigidHead.toRigidKey_eq hsame).1
                              simp only [Head.toRigidKey, Option.some.injEq, Sum.inr.injEq] at hk
                              exact hk
                            have hsig := BVar.eq_sigma_of_toNat_eq v₁ v₂ hvn
                            cases hsig
                            have hsp := spine_eq_of_app_eq (.bvar v₁) heq
                            have hdecomp := (isUnifier_decompSpine_iff θ sp₁ sp₂).mpr hsp
                            let E' := E₁ ++ decompSpine sp₁ sp₂ ++ E₂
                            have hunif' : IsUnifier θ E' := by
                              intro e he
                              rw [List.mem_append, List.mem_append] at he
                              rcases he with (h1 | hd) | h2
                              · exact hunif e (List.mem_append.mpr (Or.inl h1))
                              · exact hdecomp e hd
                              · exact hunif e (List.mem_append.mpr (Or.inr (List.Mem.tail _ h2)))
                            have hfv' : fvarsEqs E' ⊆ V :=
                              Finset.Subset.trans (fvarsEqs_simpl_subset E₁ E₂ (.bvar v₁) sp₁ sp₂) hfv
                            have hlt : eqsSize E' < S :=
                              Nat.lt_of_lt_of_le (simpl_eqsSize_lt E₁ E₂ (.bvar v₁) sp₁ sp₂) hS
                            rcases ihS (eqsSize E') hlt E' V nextId θ hM (Nat.le_refl _) hfv' hfb hunif' with
                              ⟨E_f, σ_tail, nextId_f, hreach, hff, hmg⟩
                            refine ⟨E_f, Subst.comp σ_tail (Subst.id constTy), nextId_f,
                              HuetReach.step (HuetStep.simpl (.bvar v₁) rfl sp₁ sp₂ nextId) hreach,
                              hff, ?_⟩
                            simpa [Subst.comp_id_right] using hmg

/-- **Flagship Theorem 1c — Completeness (Semi-Decidability) of Huet's Pre-Unification Tree:**
    If a finite disagreement set `E` has ANY higher-order unifier `θ`, then for any tracked
    variable set `V ⊇ fvarsEqs E` and fresh counter `nextId` above `V`, Huet's pre-unification
    search tree contains a finite success path reaching a purely flexible–flexible leaf with
    pre-unifier `σ` more general than `θ` on `V`. -/
theorem huet_preUnify_complete [DecidableEq B]
    (E : DisagreementSet constTy) (V : Finset (MVar B)) (nextId : Nat)
    (hfv : fvarsEqs E ⊆ V) (hfb : FreshBound nextId V)
    (θ : Subst constTy) (hunif : IsUnifier θ E) :
    ∃ σ : Subst constTy, HuetPreUnify constTy E nextId σ ∧ MoreGeneralOn V σ θ := by
  rcases huet_preUnify_complete_aux (substMeasure V θ) (eqsSize E) E V nextId θ
    (Nat.le_refl _) (Nat.le_refl _) hfv hfb hunif with
    ⟨E_f, σ, nextId', hreach, hff, hmg⟩
  exact ⟨σ, ⟨E_f, nextId', hreach, hff⟩, hmg⟩

/-- **Flagship Theorem 1d — Soundness & Completeness Equivalence (`HuetPreUnify` ↔ Unifiable):**
    A finite higher-order disagreement system `E` is unifiable if and only if Huet's
    pre-unification search tree rooted at `(E, freshStart (fvarsEqs E))` has a finite success leaf. -/
theorem huet_preUnify_iff_unifiable [DecidableEq B] (E : DisagreementSet constTy) :
    (∃ θ : Subst constTy, IsUnifier θ E) ↔
      ∃ σ : Subst constTy, HuetPreUnify constTy E (freshStart (fvarsEqs E)) σ := by
  constructor
  · rintro ⟨θ, hunif⟩
    rcases huet_preUnify_complete E (fvarsEqs E) (freshStart (fvarsEqs E))
      (Finset.Subset.refl _) (freshBound_freshStart _) θ hunif with ⟨σ, hpre, _⟩
    exact ⟨σ, hpre⟩
  · rintro ⟨σ, hpre⟩
    rcases huet_preUnify_sound_unconditional hpre with ⟨τ, hunif⟩
    exact ⟨Subst.comp τ σ, hunif⟩

/-- Soundness & completeness equivalence lifted directly to closed `EqPair` systems. -/
theorem huet_preUnify_closedPairs_iff [DecidableEq B] (P : List (EqPair constTy)) :
    (∃ θ : Subst constTy, IsUnifierPairs θ P) ↔
      ∃ σ : Subst constTy,
        HuetPreUnify constTy (P.map EqPair.toBaseEq) (freshStart (fvarsEqs (P.map EqPair.toBaseEq))) σ := by
  have hiff : (∃ θ : Subst constTy, IsUnifierPairs θ P) ↔
      (∃ θ : Subst constTy, IsUnifier θ (P.map EqPair.toBaseEq)) := by
    constructor
    · rintro ⟨θ, h⟩; exact ⟨θ, (isUnifierPairs_iff_toBaseEq θ P).mp h⟩
    · rintro ⟨θ, h⟩; exact ⟨θ, (isUnifierPairs_iff_toBaseEq θ P).mpr h⟩
  exact hiff.trans (huet_preUnify_iff_unifiable (P.map EqPair.toBaseEq))

end SoundnessAndCompleteness

/-! ## Section 2: Flagship Theorem 2a — Non-Existence of MGU in 2nd-Order Unification -/

section NonMGUSharpness

/-- Single base type `ι := STy.base ()`. -/
abbrev TyIota : STy Unit := .base ()

/-- Signature for Huet's classic non-MGU 2nd-order equation `F(a) =?= g(a, a)`. -/
inductive MGUConst : Type where
  -- Base constant `a : ι`.
  | a : MGUConst
  -- Binary function symbol `g : ι → ι → ι`.
  | g : MGUConst
  deriving DecidableEq, Repr

/-- Typing assignment for `MGUConst`. -/
def mguConstTy : MGUConst → STy Unit
  | .a => TyIota
  | .g => .arr TyIota (.arr TyIota TyIota)

/-- Unary 2nd-order meta-variable `F : ι → ι` (ID `0`). -/
abbrev mguF : MVar Unit := ⟨0, .arr TyIota TyIota⟩

/-- Ground constant term `a : ι` in any context `Γ`. -/
def tmA {Γ : List (STy Unit)} : Term mguConstTy Γ TyIota :=
  .app (.const .a) .nil

/-- Binary application `g(t₁, t₂) : ι` in context `Γ`. -/
def tmG {Γ : List (STy Unit)} (t₁ t₂ : Term mguConstTy Γ TyIota) : Term mguConstTy Γ TyIota :=
  Term.app (Head.const (constTy := mguConstTy) .g) (.cons t₁ (.cons t₂ .nil))

/-- Bound variable `x : ι` at the top of `[TyIota]`. -/
def tmX : Term mguConstTy [TyIota] TyIota :=
  .app (.bvar .here) .nil

/-- The classic 2nd-order equation `F(a) =?= g(a, a)`. -/
def mguEq : BaseEq mguConstTy :=
  ⟨[], (), .app (.mvar mguF) (.cons tmA .nil), tmG tmA tmA⟩

/-- First of the four incomparable unifiers: `u₀ := λx. g(a, a)`. -/
def mguU0 : Term mguConstTy [] (.arr TyIota TyIota) := .lam (tmG tmA tmA)

/-- Second of the four incomparable unifiers: `u₁ := λx. g(x, a)`. -/
def mguU1 : Term mguConstTy [] (.arr TyIota TyIota) := .lam (tmG tmX tmA)

/-- Third of the four incomparable unifiers: `u₂ := λx. g(a, x)`. -/
def mguU2 : Term mguConstTy [] (.arr TyIota TyIota) := .lam (tmG tmA tmX)

/-- Fourth of the four incomparable unifiers: `u₃ := λx. g(x, x)`. -/
def mguU3 : Term mguConstTy [] (.arr TyIota TyIota) := .lam (tmG tmX tmX)

/-- Substitution assigning `F ↦ mguU0`. -/
def mguS0 : Subst mguConstTy := Subst.single mguF mguU0

/-- Substitution assigning `F ↦ mguU1`. -/
def mguS1 : Subst mguConstTy := Subst.single mguF mguU1

/-- Substitution assigning `F ↦ mguU2`. -/
def mguS2 : Subst mguConstTy := Subst.single mguF mguU2

/-- Substitution assigning `F ↦ mguU3`. -/
def mguS3 : Subst mguConstTy := Subst.single mguF mguU3

/-- Applying `Subst.single m t` to `m` returns `t`. -/
private theorem subst_single_self {B C : Type} [DecidableEq B] {constTy : C → STy B}
    (m : MVar B) (t : Term constTy [] m.ty) :
    Subst.single m t m = t := by
  unfold Subst.single
  simp

/-- All four candidate substitutions unify `[mguEq]`. -/
theorem mgu_four_are_unifiers :
    IsUnifier mguS0 [mguEq] ∧ IsUnifier mguS1 [mguEq] ∧
    IsUnifier mguS2 [mguEq] ∧ IsUnifier mguS3 [mguEq] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  (intro eq heq
   cases heq with
   | tail _ h => cases h
   | head =>
       dsimp only [mguEq]
       simp only [applySubst, applySubstSpine, mguS0, mguS1, mguS2, mguS3,
         subst_single_self, weakenEmpty_nil, mguU0, mguU1, mguU2, mguU3, tmG, tmA, tmX]
       rfl)

/-- Helper: substituting `a` into a base term `e : Term mguConstTy [ι] ι` yields `a` if and only
    if `e = tmA` or `e = tmX`. -/
theorem substAt_mgu_eq_a (e : Term mguConstTy [TyIota] TyIota)
    (he : substAt .here e tmA = tmA) : e = tmA ∨ e = tmX := by
  cases e with
  | app h sp =>
      cases h with
      | const c =>
          cases c with
          | a =>
              cases sp
              exact Or.inl rfl
          | g =>
              have hk : (some (Sum.inl MGUConst.g) : Option (MGUConst ⊕ Nat)) =
                  some (Sum.inl MGUConst.a) := congrArg Term.headRigidKey he
              cases hk
      | bvar v =>
          cases v with
          | here =>
              cases sp
              exact Or.inr rfl
          | there v' => cases v'
      | mvar H =>
          have hk : (none : Option (MGUConst ⊕ Nat)) = some (Sum.inl MGUConst.a) :=
            congrArg Term.headRigidKey he
          cases hk

/-- **Exact Classification of ALL Unifiers of `F(a) =?= g(a, a)`:**
    A higher-order substitution `θ` unifies `F(a) =?= g(a, a)` if and only if `θ F` is one of the
    four ground functions `λx. g(a, a)`, `λx. g(x, a)`, `λx. g(a, x)`, or `λx. g(x, x)`. -/
theorem mgu2_exact_four_unifiers (θ : Subst mguConstTy) :
    IsUnifier θ [mguEq] ↔
      θ mguF = mguU0 ∨ θ mguF = mguU1 ∨ θ mguF = mguU2 ∨ θ mguF = mguU3 := by
  constructor
  · intro hunif
    have heq := hunif mguEq (List.Mem.head _)
    cases hF : θ mguF with
    | lam body =>
        have hbody : substAt .here body tmA = tmG tmA tmA := by
          dsimp only [mguEq] at heq
          simp only [applySubst, applySubstSpine, hF, weakenEmpty_nil, tmA, tmG] at heq
          exact heq
        cases body with
        | app h sp =>
            cases h with
            | const c =>
                cases c with
                | a =>
                    have hk : (some (Sum.inl MGUConst.a) : Option (MGUConst ⊕ Nat)) =
                        some (Sum.inl MGUConst.g) := congrArg Term.headRigidKey hbody
                    cases hk
                | g =>
                    cases sp with
                    | cons e₁ rest =>
                        cases rest with
                        | cons e₂ rest' =>
                            cases rest'
                            have h1 : substAt .here e₁ tmA = tmA := by
                              have hsp := spine_eq_of_app_eq (Head.const (constTy := mguConstTy) .g) hbody
                              exact congrArg Spine.headArg hsp
                            have h2 : substAt .here e₂ tmA = tmA := by
                              have hsp := spine_eq_of_app_eq (Head.const (constTy := mguConstTy) .g) hbody
                              exact congrArg (fun s => Spine.headArg (Spine.tailSpine s)) hsp
                            rcases substAt_mgu_eq_a e₁ h1 with rfl | rfl <;>
                            rcases substAt_mgu_eq_a e₂ h2 with rfl | rfl
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inl rfl)
                            · exact Or.inr (Or.inr (Or.inr rfl))
            | bvar v =>
                cases v with
                | here =>
                    cases sp
                    have hk : (some (Sum.inl MGUConst.a) : Option (MGUConst ⊕ Nat)) =
                        some (Sum.inl MGUConst.g) := congrArg Term.headRigidKey hbody
                    cases hk
                | there v' => cases v'
            | mvar H =>
                have hk : (none : Option (MGUConst ⊕ Nat)) = some (Sum.inl MGUConst.g) :=
                  congrArg Term.headRigidKey hbody
                cases hk
  · intro hcases eq heq
    cases heq with
    | tail _ h => cases h
    | head =>
        dsimp only [mguEq]
        rcases hcases with h | h | h | h <;>
        (simp only [applySubst, applySubstSpine, h, weakenEmpty_nil,
           mguU0, mguU1, mguU2, mguU3, tmG, tmA, tmX]; rfl)

/-- Every one of the four unifiers `mguU0`..`mguU3` is ground (`applySubst ρ u = u`). -/
theorem applySubst_mguU_eq (ρ : Subst mguConstTy) :
    applySubst ρ mguU0 = mguU0 ∧ applySubst ρ mguU1 = mguU1 ∧
    applySubst ρ mguU2 = mguU2 ∧ applySubst ρ mguU3 = mguU3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The four unifiers `mguU0`..`mguU3` are pairwise distinct. -/
theorem mguU_pairwise_distinct :
    mguU0 ≠ mguU1 ∧ mguU0 ≠ mguU2 ∧ mguU0 ≠ mguU3 ∧
    mguU1 ≠ mguU2 ∧ mguU1 ≠ mguU3 ∧ mguU2 ≠ mguU3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

/-- All four unifiers `mguS0`..`mguS3` are pairwise incomparable under `MoreGeneralOn {mguF}`. -/
theorem mgu2_four_pairwise_incomparable :
    ¬ MoreGeneralOn {mguF} mguS0 mguS1 ∧ ¬ MoreGeneralOn {mguF} mguS0 mguS2 ∧
    ¬ MoreGeneralOn {mguF} mguS0 mguS3 ∧ ¬ MoreGeneralOn {mguF} mguS1 mguS0 ∧
    ¬ MoreGeneralOn {mguF} mguS1 mguS2 ∧ ¬ MoreGeneralOn {mguF} mguS1 mguS3 ∧
    ¬ MoreGeneralOn {mguF} mguS2 mguS0 ∧ ¬ MoreGeneralOn {mguF} mguS2 mguS1 ∧
    ¬ MoreGeneralOn {mguF} mguS2 mguS3 ∧ ¬ MoreGeneralOn {mguF} mguS3 mguS0 ∧
    ¬ MoreGeneralOn {mguF} mguS3 mguS1 ∧ ¬ MoreGeneralOn {mguF} mguS3 mguS2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (rintro ⟨ρ, hρ⟩
   have h := hρ mguF (Finset.mem_singleton_self mguF)
   simp only [mguS0, mguS1, mguS2, mguS3, subst_single_self] at h
   have ⟨h0, h1, h2, h3⟩ := applySubst_mguU_eq ρ
   simp only [h0, h1, h2, h3] at h
   cases h)

/-- **Flagship Theorem 2a — Non-Existence of Most General Unifiers (`MGU`) in 2nd-Order
    Unification:** There exists NO unifier `τ` of `F(a) =?= g(a, a)` that is more general than
    all unifiers of `F(a) =?= g(a, a)` on `{F}`. -/
theorem mgu2_no_mgu :
    ¬ ∃ τ : Subst mguConstTy,
        IsUnifier τ [mguEq] ∧ ∀ θ : Subst mguConstTy, IsUnifier θ [mguEq] → MoreGeneralOn {mguF} τ θ := by
  rintro ⟨τ, hτ, hmgu⟩
  have hfour := (mgu2_exact_four_unifiers τ).mp hτ
  rcases hfour with h0 | h1 | h2 | h3
  · rcases hmgu mguS1 mgu_four_are_unifiers.2.1 with ⟨ρ, hρ⟩
    have h := hρ mguF (Finset.mem_singleton_self mguF)
    rw [h0, (applySubst_mguU_eq ρ).1] at h
    exact mguU_pairwise_distinct.1 h
  · rcases hmgu mguS0 mgu_four_are_unifiers.1 with ⟨ρ, hρ⟩
    have h := hρ mguF (Finset.mem_singleton_self mguF)
    rw [h1, (applySubst_mguU_eq ρ).2.1] at h
    exact mguU_pairwise_distinct.1 h.symm
  · rcases hmgu mguS0 mgu_four_are_unifiers.1 with ⟨ρ, hρ⟩
    have h := hρ mguF (Finset.mem_singleton_self mguF)
    rw [h2, (applySubst_mguU_eq ρ).2.2.1] at h
    exact mguU_pairwise_distinct.2.1 h.symm
  · rcases hmgu mguS0 mgu_four_are_unifiers.1 with ⟨ρ, hρ⟩
    have h := hρ mguF (Finset.mem_singleton_self mguF)
    rw [h3, (applySubst_mguU_eq ρ).2.2.2] at h
    exact mguU_pairwise_distinct.2.2.1 h.symm

end NonMGUSharpness

/-! ## Section 3: Flagship Theorem 2b — Infinite Minimal Unifiers & Non-Termination Witness -/

section InfiniteUnifiersSharpness

/-- Signature for the infinite-branching 2nd-order equation `F(g(a)) =?= g(F(a))`. -/
inductive IterConst : Type where
  -- Base constant `a : ι`.
  | a : IterConst
  -- Unary function symbol `g : ι → ι`.
  | g : IterConst
  deriving DecidableEq, Repr

/-- Typing assignment for `IterConst`. -/
def iterConstTy : IterConst → STy Unit
  | .a => TyIota
  | .g => .arr TyIota TyIota

/-- Unary 2nd-order meta-variable `F_k : ι → ι` at ID `k`. -/
abbrev iterMVar (k : Nat) : MVar Unit := ⟨k, .arr TyIota TyIota⟩

/-- Base constant `a : ι` in `IterConst`. -/
def itA {Γ : List (STy Unit)} : Term iterConstTy Γ TyIota :=
  .app (.const .a) .nil

/-- Unary application `g(t) : ι` in `IterConst`. -/
def itG {Γ : List (STy Unit)} (t : Term iterConstTy Γ TyIota) : Term iterConstTy Γ TyIota :=
  .app (Head.const (constTy := iterConstTy) IterConst.g) (.cons t .nil)

/-- Bound variable `x : ι` in `[TyIota]`. -/
def itX : Term iterConstTy [TyIota] TyIota :=
  .app (.bvar .here) .nil

/-- The infinite-branching equation `F_k(g(a)) =?= g(F_k(a))` parametrized by variable ID `k`. -/
def iterEqAt (k : Nat) : BaseEq iterConstTy :=
  ⟨[], (), .app (.mvar (iterMVar k)) (.cons (itG itA) .nil),
    itG (.app (.mvar (iterMVar k)) (.cons itA .nil))⟩

/-- Root infinite-branching equation `F(g(a)) =?= g(F(a))` at ID `0`. -/
def iterEq : BaseEq iterConstTy := iterEqAt 0

/-- Open `n`-fold iteration `g^n(x)` in context `[TyIota]`. -/
def gIterBody : Nat → Term iterConstTy [TyIota] TyIota
  | 0 => itX
  | n + 1 => itG (gIterBody n)

/-- Closed `n`-fold iteration `g^n(t)` applied to a closed base term `t`. -/
def gIterClosed : Nat → Term iterConstTy [] TyIota → Term iterConstTy [] TyIota
  | 0, t => t
  | n + 1, t => itG (gIterClosed n t)

/-- Church-style iterate `λx. g^n(x) : ι → ι`. -/
def churchIter (n : Nat) : Term iterConstTy [] (.arr TyIota TyIota) :=
  .lam (gIterBody n)

/-- Substitution assigning `F_0 ↦ λx. g^n(x)`. -/
def iterSubst (n : Nat) : Subst iterConstTy :=
  Subst.single (iterMVar 0) (churchIter n)

/-- Substituting a closed term `t` for `x` in `g^n(x)` yields `g^n(t)`. -/
theorem substAt_gIterBody (n : Nat) (t : Term iterConstTy [] TyIota) :
    substAt .here (gIterBody n) t = gIterClosed n t := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg itG ih

/-- `g^n(g(t)) = g(g^n(t))` for all `n : Nat`. -/
theorem gIterClosed_comm (n : Nat) (t : Term iterConstTy [] TyIota) :
    gIterClosed n (itG t) = itG (gIterClosed n t) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg itG ih

/-- Every Church iterate `λx. g^n(x)` is a genuine unifier of `F(g(a)) =?= g(F(a))`. -/
theorem iterSubst_isUnifier (n : Nat) : IsUnifier (iterSubst n) [iterEq] := by
  intro eq heq
  cases heq with
  | tail _ h => cases h
  | head =>
      dsimp only [iterEq, iterEqAt]
      simp only [applySubst, applySubstSpine, iterSubst, subst_single_self, weakenEmpty_nil,
        itG, itA]
      simp only [churchIter, appTerm_arr, appTerm_base, substAt_gIterBody]
      exact gIterClosed_comm n itA

/-- `appCount` of `churchIter n` equals `n + 1`. -/
theorem appCount_churchIter (n : Nat) : (churchIter n).appCount = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 1 + ((gIterBody k).appCount + 0) = k + 1 + 1
      have hk : (gIterBody k).appCount = k + 1 := ih
      omega

/-- Distinct `n` yield distinct Church iterates (`churchIter` is injective). -/
theorem churchIter_injective {m n : Nat} (h : churchIter m = churchIter n) : m = n := by
  have hc := congrArg Term.appCount h
  rw [appCount_churchIter, appCount_churchIter] at hc
  omega

/-- Every `churchIter n` is ground (`applySubst ρ (churchIter n) = churchIter n`). -/
theorem applySubst_churchIter (ρ : Subst iterConstTy) (n : Nat) :
    applySubst ρ (churchIter n) = churchIter n := by
  have hbody : ∀ k, applySubst ρ (gIterBody k) = gIterBody k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => exact congrArg itG ih
  exact congrArg Term.lam (hbody n)

/-- Every two distinct Church iterates are incomparable under `MoreGeneralOn {iterMVar 0}`. -/
theorem iterSubst_incomparable {m n : Nat} :
    MoreGeneralOn {iterMVar 0} (iterSubst m) (iterSubst n) ↔ m = n := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have h := hρ (iterMVar 0) (Finset.mem_singleton_self _)
    simp only [iterSubst, subst_single_self, applySubst_churchIter] at h
    exact churchIter_injective h
  · rintro rfl
    exact MoreGeneralOn.refl _ _

/-- Helper classifying all open bodies `body : Term iterConstTy [ι] ι` satisfying
    `body[g(a)/x] = g(body[a/x])` as `{gIterBody n | n : Nat}`. -/
theorem iterBody_classify_aux : ∀ (sz : Nat) (body : Term iterConstTy [TyIota] TyIota),
    body.termSize ≤ sz →
    substAt .here body (itG itA) = itG (substAt .here body itA) →
    ∃ n : Nat, body = gIterBody n := by
  intro sz
  induction sz with
  | zero =>
      intro body hle _
      cases body with
      | app _ _ => simp [Term.termSize] at hle
  | succ k ih =>
      intro body hle hcomm
      cases body with
      | app h sp =>
          cases h with
          | const c =>
              cases c with
              | a =>
                  cases sp
                  have hk : (some (Sum.inl IterConst.a) : Option (IterConst ⊕ Nat)) =
                      some (Sum.inl IterConst.g) := congrArg Term.headRigidKey hcomm
                  cases hk
              | g =>
                  cases sp with
                  | cons inner rest =>
                      cases rest
                      have hinner :
                          substAt .here inner (itG itA) = itG (substAt .here inner itA) := by
                        have hsp := spine_eq_of_app_eq (Head.const (constTy := iterConstTy) IterConst.g) hcomm
                        exact congrArg Spine.headArg hsp
                      have hsz : inner.termSize ≤ k := by
                        simp only [Term.termSize, Spine.spineSize] at hle
                        omega
                      rcases ih inner hsz hinner with ⟨n, rfl⟩
                      exact ⟨n + 1, rfl⟩
          | bvar v =>
              cases v with
              | here =>
                  cases sp
                  exact ⟨0, rfl⟩
              | there v' => cases v'
          | mvar H =>
              have hk : (none : Option (IterConst ⊕ Nat)) = some (Sum.inl IterConst.g) :=
                congrArg Term.headRigidKey hcomm
              cases hk

/-- **Exact Classification of ALL Unifiers of `F(g(a)) =?= g(F(a))`:**
    A higher-order substitution `θ` unifies `F(g(a)) =?= g(F(a))` if and only if
    `θ F = λx. g^n(x)` for some `n : Nat`. -/
theorem iterEq_exact_unifiers (θ : Subst iterConstTy) :
    IsUnifier θ [iterEq] ↔ ∃ n : Nat, θ (iterMVar 0) = churchIter n := by
  constructor
  · intro hunif
    have heq := hunif iterEq (List.Mem.head _)
    cases hF : θ (iterMVar 0) with
    | lam body =>
        have hcomm : substAt .here body (itG itA) = itG (substAt .here body itA) := by
          dsimp only [iterEq, iterEqAt] at heq
          simp only [applySubst, applySubstSpine, hF, weakenEmpty_nil, itG, itA] at heq
          exact heq
        rcases iterBody_classify_aux body.termSize body (Nat.le_refl _) hcomm with ⟨n, rfl⟩
        exact ⟨n, rfl⟩
  · rintro ⟨n, hn⟩ eq heq
    cases heq with
    | tail _ h => cases h
    | head =>
        dsimp only [iterEq, iterEqAt]
        simp only [applySubst, applySubstSpine, hn, weakenEmpty_nil, itG, itA]
        simp only [churchIter, appTerm_arr, appTerm_base, substAt_gIterBody]
        exact gIterClosed_comm n itA

/-- **Minimality of Every `iterSubst n`:** Any unifier `τ` more general than `iterSubst n` on `{F}`
    must agree with `iterSubst n` on `F`. -/
theorem iterSubst_minimal (n : Nat) (τ : Subst iterConstTy) (hτ : IsUnifier τ [iterEq])
    (hmg : MoreGeneralOn {iterMVar 0} τ (iterSubst n)) :
    τ (iterMVar 0) = churchIter n := by
  rcases (iterEq_exact_unifiers τ).mp hτ with ⟨m, hm⟩
  rcases hmg with ⟨ρ, hρ⟩
  have h := hρ (iterMVar 0) (Finset.mem_singleton_self _)
  rw [hm, applySubst_churchIter] at h
  simp only [iterSubst, subst_single_self] at h
  rw [hm, h]

/-- **Flagship Theorem 2b — No Finite Complete Set of Unifiers (`CSU`) Exists for
    `F(g(a)) =?= g(F(a))`:** No finite list `S` of unifiers can subsume all unifiers of
    `F(g(a)) =?= g(F(a))`. -/
theorem iterEq_no_finite_csu :
    ¬ ∃ (S : List (Subst iterConstTy)),
        (∀ τ ∈ S, IsUnifier τ [iterEq]) ∧
        (∀ θ : Subst iterConstTy, IsUnifier θ [iterEq] → ∃ τ ∈ S, MoreGeneralOn {iterMVar 0} τ θ) := by
  rintro ⟨S, hSunif, hcsu⟩
  let maxApp := S.foldr (fun τ acc => max (τ (iterMVar 0)).appCount acc) 0
  have hbound : ∀ τ ∈ S, (τ (iterMVar 0)).appCount ≤ maxApp := by
    have hgen : ∀ (L : List (Subst iterConstTy)) (τ : Subst iterConstTy),
        τ ∈ L → (τ (iterMVar 0)).appCount ≤ L.foldr (fun s acc => max (s (iterMVar 0)).appCount acc) 0 := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons s rest ih =>
          intro τ hmem
          cases hmem with
          | head => exact Nat.le_max_left _ _
          | tail _ htl => exact Nat.le_trans (ih τ htl) (Nat.le_max_right _ _)
    exact hgen S
  rcases hcsu (iterSubst maxApp) (iterSubst_isUnifier maxApp) with ⟨τ, hτmem, hmg⟩
  have heq : τ (iterMVar 0) = churchIter maxApp :=
    iterSubst_minimal maxApp τ (hSunif τ hτmem) hmg
  have hle := hbound τ hτmem
  rw [heq, appCount_churchIter] at hle
  omega

/-- Single Imitation + `SIMPL` step on `iterEqAt k`: instantiating `F_k ↦ λx. g(F_{k+1}(x))`
    reduces `[iterEqAt k]` to `[iterEqAt (k + 1)]` in Huet's search tree! -/
theorem iterEqAt_imitation_simpl_step (k : Nat) :
    HuetReach iterConstTy [iterEqAt k] (k + 1) [iterEqAt (k + 1)]
      (Subst.single (iterMVar k) (imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1)))
      (k + 2) := by
  have hImit : HuetStep iterConstTy [iterEqAt k] (k + 1)
      (applySubstEqs (Subst.single (iterMVar k)
        (imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1))) [iterEqAt k])
      (Subst.single (iterMVar k)
        (imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1)))
      ((k + 1) + 1) :=
    HuetStep.matchImitLeft (E₁ := []) (E₂ := []) (iterMVar k) (.cons (itG itA) .nil)
      IterConst.g (.cons (.app (.mvar (iterMVar k)) (.cons itA .nil)) .nil) rfl (k + 1)
  have hEqStep :
      applySubstEqs (Subst.single (iterMVar k)
        (imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1))) [iterEqAt k] =
      [⟨[], (), itG (.app (.mvar (iterMVar (k + 1))) (.cons (itG itA) .nil)),
        itG (itG (.app (.mvar (iterMVar (k + 1))) (.cons itA .nil)))⟩] := by
    dsimp only [applySubstEqs, List.map, iterEqAt]
    simp only [applySubst, applySubstSpine, subst_single_self, weakenEmpty_nil,
      imitationBinding, generalBinding, wrapLams, freshSpine, mvarCtxTerm, etaBuild, ctxSpine,
      etaHead, appTerm_arr, appTerm_base, substAt, substWith, substWithSpine, Insert.split,
      Head.rename, Ren.id, hApp,
      itG, itA, iterMVar, iterConstTy, TyIota, STy.ctxArr, STy.pushArgs, STy.retBase]
  rw [hEqStep] at hImit
  have hSimpl : HuetStep iterConstTy
      [⟨[], (), itG (.app (.mvar (iterMVar (k + 1))) (.cons (itG itA) .nil)),
        itG (itG (.app (.mvar (iterMVar (k + 1))) (.cons itA .nil)))⟩] (k + 2)
      [iterEqAt (k + 1)] (Subst.id iterConstTy) (k + 2) :=
    HuetStep.simpl (E₁ := []) (E₂ := []) (Head.const (constTy := iterConstTy) .g) rfl
      (.cons (.app (.mvar (iterMVar (k + 1))) (.cons (itG itA) .nil)) .nil)
      (.cons (itG (.app (.mvar (iterMVar (k + 1))) (.cons itA .nil))) .nil) (k + 2)
  have hreach := HuetReach.step hImit (HuetReach.step hSimpl (HuetReach.refl _ _))
  simpa [Subst.comp_id_left] using hreach

/-- Single Projection + `SIMPL` step on `iterEqAt k`: instantiating `F_k ↦ λx. x` clears
    `[iterEqAt k]` completely to `[]`! -/
theorem iterEqAt_projection_simpl_leaf (k : Nat) :
    HuetReach iterConstTy [iterEqAt k] (k + 1) []
      (Subst.single (iterMVar k) (projectionBinding (constTy := iterConstTy) (iterMVar k) BVar.here rfl (k + 1)))
      (k + 1) := by
  have hProj : HuetStep iterConstTy [iterEqAt k] (k + 1)
      (applySubstEqs (Subst.single (iterMVar k)
        (projectionBinding (constTy := iterConstTy) (iterMVar k) BVar.here rfl (k + 1))) [iterEqAt k])
      (Subst.single (iterMVar k)
        (projectionBinding (constTy := iterConstTy) (iterMVar k) BVar.here rfl (k + 1)))
      ((k + 1) + 0) :=
    HuetStep.matchProjLeft (E₁ := []) (E₂ := []) (iterMVar k) (.cons (itG itA) .nil)
      (Head.const (constTy := iterConstTy) .g) rfl
      (.cons (.app (.mvar (iterMVar k)) (.cons itA .nil)) .nil) BVar.here rfl (k + 1)
  have hEqStep :
      applySubstEqs (Subst.single (iterMVar k)
        (projectionBinding (constTy := iterConstTy) (iterMVar k) BVar.here rfl (k + 1))) [iterEqAt k] =
      [⟨[], (), itG itA, itG itA⟩] := by
    dsimp only [applySubstEqs, List.map, iterEqAt]
    simp only [applySubst, applySubstSpine, subst_single_self, weakenEmpty_nil,
      projectionBinding, generalBinding, wrapLams, freshSpine,
      appTerm_arr, appTerm_base, substAt, substWith, substWithSpine, Insert.split, hApp,
      itG, itA, iterMVar, iterConstTy, TyIota, STy.pushArgs, STy.retBase]
  rw [hEqStep] at hProj
  have hS1 : HuetStep iterConstTy [⟨[], (), itG itA, itG itA⟩] (k + 1)
      [⟨[], (), itA, itA⟩] (Subst.id iterConstTy) (k + 1) :=
    HuetStep.simpl (E₁ := []) (E₂ := []) (Head.const (constTy := iterConstTy) .g) rfl
      (.cons itA .nil) (.cons itA .nil) (k + 1)
  have hS2 : HuetStep iterConstTy [⟨[], (), itA, itA⟩] (k + 1) [] (Subst.id iterConstTy) (k + 1) :=
    HuetStep.simpl (E₁ := []) (E₂ := []) (Head.const (constTy := iterConstTy) .a) rfl
      .nil .nil (k + 1)
  have hreach := HuetReach.step hProj (HuetReach.step hS1 (HuetReach.step hS2 (HuetReach.refl _ _)))
  simpa [Subst.comp_id_left] using hreach

/-- **Flagship Theorem 2c — Explicit Infinite Branching / Non-Termination in Huet's Search Tree:**
    For EVERY depth `n : Nat`, Huet's search tree for `F(g(a)) =?= g(F(a))` contains an explicit
    finite success path (taking `n` Imitation steps followed by `1` Projection step) reaching the
    empty leaf `[]` with accumulated substitution `σ_n` satisfying `σ_n F = λx. g^n(x)`! -/
theorem iterEq_huet_infinite_chain (n : Nat) :
    ∃ σ : Subst iterConstTy,
      HuetReach iterConstTy [iterEq] 1 [] σ (n + 1) ∧ σ (iterMVar 0) = churchIter n := by
  have hgen : ∀ (d k : Nat),
      ∃ σ : Subst iterConstTy,
        HuetReach iterConstTy [iterEqAt k] (k + 1) [] σ (k + d + 1) ∧
        σ (iterMVar k) = churchIter d := by
    intro d
    induction d with
    | zero =>
        intro k
        refine ⟨Subst.single (iterMVar k)
          (projectionBinding (constTy := iterConstTy) (iterMVar k) BVar.here rfl (k + 1)),
          iterEqAt_projection_simpl_leaf k, ?_⟩
        rw [subst_single_self]
        rfl
    | succ m ih =>
        intro k
        rcases ih (k + 1) with ⟨σ_tail, hreach_tail, hval⟩
        let β := Subst.single (iterMVar k)
          (imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1))
        have hstep := iterEqAt_imitation_simpl_step k
        have hcomb : HuetReach iterConstTy [iterEqAt k] (k + 1) [] (Subst.comp σ_tail β)
            (k + 1 + m + 1) :=
          HuetReach.trans hstep hreach_tail
        have hidx : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
        rw [hidx] at hcomb
        refine ⟨Subst.comp σ_tail β, hcomb, ?_⟩
        have hβk : β (iterMVar k) =
            imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1) :=
          subst_single_self _ _
        change applySubst σ_tail (β (iterMVar k)) = churchIter (m + 1)
        rw [hβk]
        have himit_eq :
            imitationBinding (constTy := iterConstTy) (iterMVar k) .g rfl (k + 1) =
            Term.lam (itG (.app (.mvar (iterMVar (k + 1))) (.cons itX .nil))) := rfl
        rw [himit_eq]
        change Term.lam (itG (appTerm (weakenEmpty (σ_tail (iterMVar (k + 1))))
          (.cons itX .nil))) = Term.lam (itG (gIterBody m))
        rw [hval]
        have hstepApp :
            appTerm (weakenEmpty (Γ := [TyIota]) (churchIter m)) (.cons itX .nil) = gIterBody m := by
          have h := appTerm_weakenEmpty_wrapCtx_ctxSpine (Γ := [TyIota]) (Δ := [TyIota])
            (gIterBody m) Ren.id .nil
          simpa [wrapCtx, ctxSpine, churchIter, etaHead, etaBuild, Head.rename, Ren.id, itX,
            rename_id, appTerm_base, STy.ctxArr] using h
        exact congrArg (fun t => Term.lam (itG t)) hstepApp
  rcases hgen n 0 with ⟨σ, hreach, hval⟩
  have hreach' : HuetReach iterConstTy [iterEq] 1 [] σ (n + 1) := by
    simpa [iterEq] using hreach
  exact ⟨σ, hreach', hval⟩

end InfiniteUnifiersSharpness

/-! ## Section 4: Concrete Kernel-Reduced `rfl`/`decide` Execution Witnesses -/

section ConcreteWitnesses

/-- Witness 1 (`rfl`): On `F(a) =?= g(a, a)`, Huet's `generalBindings` generates EXACTLY 2
    choices: 1 Imitation (`isImitation = true`, 2 fresh vars) and 1 Projection (`isImitation = false`,
    0 fresh vars). -/
theorem witness_mgu2_generalBindings_shape :
    (generalBindings (constTy := mguConstTy) mguF (Head.const (Γ := []) .g) 1).map
      (fun b => (b.isImitation, b.freshUsed)) = [(true, 2), (false, 0)] := rfl

/-- Witness 2: Applying the Imitation binding `F ↦ λx. g(H₁(x), H₂(x))` to
    `F(a) =?= g(a, a)` yields `g(H₁(a), H₂(a)) =?= g(a, a)`. -/
theorem witness_mgu2_imitation_step :
    let β := Subst.single mguF (imitationBinding (constTy := mguConstTy) mguF .g rfl 1)
    applySubstEqs β [mguEq] =
      [⟨[], (),
        tmG (.app (.mvar ⟨1, .arr TyIota TyIota⟩) (.cons tmA .nil))
            (.app (.mvar ⟨2, .arr TyIota TyIota⟩) (.cons tmA .nil)),
        tmG tmA tmA⟩] := by
  dsimp only [applySubstEqs, List.map, mguEq]
  have himit : imitationBinding (constTy := mguConstTy) mguF .g rfl 1 =
      Term.lam (tmG (.app (.mvar ⟨1, .arr TyIota TyIota⟩) (.cons tmX .nil))
                    (.app (.mvar ⟨2, .arr TyIota TyIota⟩) (.cons tmX .nil))) := rfl
  rw [himit]
  simp only [applySubst, applySubstSpine, weakenEmpty_nil, tmG, tmA, tmX]
  rfl

/-- Witness 3 (`rfl`): Running `SIMPL` (`decompSpine`) on the imitated equation
    `g(H₁(a), H₂(a)) =?= g(a, a)` decomposes into the two independent flex–rigid equations
    `[H₁(a) =?= a, H₂(a) =?= a]`. -/
theorem witness_mgu2_simpl_decomp :
    decompSpine (constTy := mguConstTy) (Γ := []) (σ := mguConstTy .g) (b := ())
      (.cons (.app (.mvar ⟨1, .arr TyIota TyIota⟩) (.cons tmA .nil))
        (.cons (.app (.mvar ⟨2, .arr TyIota TyIota⟩) (.cons tmA .nil)) .nil))
      (.cons tmA (.cons tmA .nil)) =
    [⟨[], (), .app (.mvar ⟨1, .arr TyIota TyIota⟩) (.cons tmA .nil), tmA⟩,
     ⟨[], (), .app (.mvar ⟨2, .arr TyIota TyIota⟩) (.cons tmA .nil), tmA⟩] := rfl

-- Local `Decidable` instance for `SameRigidHead` via `decSameRigidHead`.
local instance {B C : Type} [DecidableEq C] {constTy : C → STy B} {Γ : List (STy B)}
    {σ₁ σ₂ : STy B} (h₁ : Head constTy Γ σ₁) (h₂ : Head constTy Γ σ₂) :
    Decidable (SameRigidHead h₁ h₂) :=
  decSameRigidHead h₁ h₂

/-- Witness 4 (`decide`): Rigid–rigid clash `g ≠ a` is rejected by `decSameRigidHead`. -/
theorem witness_rigid_clash_dec :
    ¬ SameRigidHead (constTy := mguConstTy) (Γ := []) (.const .g) (.const .a) := by
  decide

/-- Witness 5: On the binary 2nd-order projection problem `G(a, g(a, a)) =?= g(a, a)`
    with `G : ι → ι → ι`, Huet's `generalBindings` generates 3 bindings (1 Imitation + 2
    Projections, verified by `rfl`), and the 2nd Projection `λx y. y` immediately normalizes
    the LHS to `g(a, a)`. -/
theorem witness_binary_projection_step :
    let G : MVar Unit := ⟨5, .arr TyIota (.arr TyIota TyIota)⟩
    let eqProj : BaseEq mguConstTy :=
      ⟨[], (), .app (.mvar G) (.cons tmA (.cons (tmG tmA tmA) .nil)), tmG tmA tmA⟩
    let y2 : BVar (STy.pushArgs G.ty []) TyIota := .here
    let β := Subst.single G (projectionBinding (constTy := mguConstTy) G y2 rfl 10)
    (generalBindings (constTy := mguConstTy) G (Head.const (Γ := []) .g) 10).length = 3 ∧
    applySubstEqs β [eqProj] = [⟨[], (), tmG tmA tmA, tmG tmA tmA⟩] := by
  refine ⟨rfl, ?_⟩
  dsimp only [applySubstEqs, List.map]
  have hproj :
      projectionBinding (constTy := mguConstTy) ⟨5, .arr TyIota (.arr TyIota TyIota)⟩
        (BVar.here : BVar [TyIota, TyIota] TyIota) rfl 10 =
      Term.lam (Term.lam (.app (.bvar .here) .nil)) := rfl
  rw [hproj]
  simp only [applySubst, applySubstSpine, subst_single_self, weakenEmpty_nil, tmG, tmA]
  rfl

/-- Witness 6: On `F(g(a)) =?= g(F(a))`, one Imitation step on `F` produces
    `g(H₁(g(a))) =?= g(g(H₁(a)))`, whose `SIMPL` decomposition is literally `iterEqAt 1`. -/
theorem witness_iter_imitation_cycle :
    let β := Subst.single (iterMVar 0)
      (imitationBinding (constTy := iterConstTy) (iterMVar 0) .g rfl 1)
    applySubstEqs β [iterEq] =
      [⟨[], (), itG (.app (.mvar (iterMVar 1)) (.cons (itG itA) .nil)),
        itG (itG (.app (.mvar (iterMVar 1)) (.cons itA .nil)))⟩] := by
  dsimp only [applySubstEqs, List.map, iterEq, iterEqAt]
  have himit : imitationBinding (constTy := iterConstTy) (iterMVar 0) .g rfl 1 =
      Term.lam (itG (.app (.mvar (iterMVar 1)) (.cons itX .nil))) := rfl
  rw [himit]
  simp only [applySubst, applySubstSpine, weakenEmpty_nil, itG, itA, itX]
  rfl

end ConcreteWitnesses

end PNP.Huet75SoundnessCompletenessUndecTheorem
