/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL79PDLSyntaxKripkeCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Dedup

/-!
# Fischer–Ladner Closure, Filtration Finite Model Property & PDL Decidability

This module formalizes the core semantic finitization machinery of Michael J. Fischer and
Richard E. Ladner (*Propositional dynamic logic of regular programs*, JCSS 18(2):194–211,
1979, `doi:10.1016/0022-0000(79)90046-1`) together with a sound, complete, and kernel-computable
Hintikka-type elimination decision procedure for Propositional Dynamic Logic (`PDL`).

## Main Definitions

- `flClosure` and `flBox`: computable **Fischer–Ladner closure** `FL(φ) : Finset PDLForm`,
  closed under subformulas and regular-program box decompositions (`[α; β]ψ ↦ [α][β]ψ, [β]ψ`,
  `[α ∪ β]ψ ↦ [α]ψ, [β]ψ`, `[?χ]ψ ↦ χ, ψ`, `[α*]ψ ↦ [α][α*]ψ`).
- `IsFLClosed`: closure predicate for finite formula sets under all Fischer–Ladner rules.
- `FiltrationState M FSet` and `FiltrationModel M FSet`: the Fischer–Ladner filtration quotient
  `W / ∼_FSet` represented concretely as realized subsets of `FSet`, with existentially projected
  atomic transition relations `R_F a S T`.
- `decidePDLSat` and `decidePDLValid`: kernel-computable Pratt/Fischer–Ladner Hintikka-type
  elimination decision procedures over generator assignments for `flClosure φ`.

## Main Theorems

- `flClosure_card_le`: **Exact Linear Closure Bound** `(flClosure φ).card ≤ formSize φ`.
- `flClosure_isFLClosed`: `flClosure φ` satisfies every Fischer–Ladner closure rule.
- `fl79_filtration_lemma`: **Fischer–Ladner Filtration Lemma** — for every `ψ ∈ flClosure φ`
  and every state `w` of `M`, `pdlSat (FiltrationModel M (flClosure φ)) (filtrationRep ...) ψ ↔
  pdlSat M w ψ`, together with forward program preservation (`fl79_filtration_rel_forward`) and
  backward box simulation (`fl79_filtration_box_backward`).
- `fl79_finite_model_property` (**Flagship Theorem 1a**): `PDLSat φ` holds if and only if `φ`
  is satisfied in a finite Kripke model on `Fin n` with `n ≤ 2 ^ (flClosure φ).card`.
- `fl79_pdl_decidable` (**Flagship Theorem 1b**): `decidePDLSat φ = true ↔ PDLSat φ` and
  `decidePDLValid φ = true ↔ PDLValid φ`, yielding `Decidable (PDLSat φ)` and
  `Decidable (PDLValid φ)`.

## Prior Art & Attribution

The Fischer–Ladner closure and filtration construction follow Fischer & Ladner (1979) and
Harel–Kozen–Tiuryn (2000 *Dynamic Logic*); the generator-based Hintikka-type elimination
decider follows the Pratt (1979) / Fischer–Ladner (1979) finite-type elimination method.
Related prior mechanizations include Doczkal & Smolka's Coq formalization of PDL completeness
and decidability, Gattinger's Lean 4 `pdl` project, and `FormalizedFormalLogic/Foundation`.
-/

namespace PNP.FL79FiltrationFiniteModelCore

open PNP.FL79PDLSyntaxKripkeCore

/-! ## Section 1: Computable Fischer–Ladner Closure and Exact Linear Size Bound -/

mutual
  /-- Auxiliary box-unfolding closure `flBox α ψ`: returns the finite set of formulas obtained
  by decomposing the program `α` inside `[α]ψ` according to the Fischer–Ladner rules
  (excluding `flClosure ψ`, which is unioned by `flClosure`). -/
  def flBox : PDLProg → PDLForm → Finset PDLForm
    | .prog a, ψ => {.box (.prog a) ψ}
    | .seq α β, ψ =>
        insert (.box (.seq α β) ψ) (flBox α (.box β ψ) ∪ flBox β ψ)
    | .choice α β, ψ =>
        insert (.box (.choice α β) ψ) (flBox α ψ ∪ flBox β ψ)
    | .star α, ψ =>
        insert (.box (.star α) ψ) (flBox α (.box (.star α) ψ))
    | .test χ, ψ =>
        insert (.box (.test χ) ψ) (flClosure χ)

  /-- Computable **Fischer–Ladner Closure (`flClosure φ`)**: the smallest `Finset PDLForm`
  containing `φ`, closed under subformulas (`φ → ψ ↦ φ, ψ`; `[α]ψ ↦ ψ`) and regular-program
  box decompositions (`[α; β]ψ ↦ [α][β]ψ, [β]ψ`; `[α ∪ β]ψ ↦ [α]ψ, [β]ψ`; `[?χ]ψ ↦ χ`;
  `[α*]ψ ↦ [α][α*]ψ`). -/
  def flClosure : PDLForm → Finset PDLForm
    | .ff => {.ff}
    | .atom p => {.atom p}
    | .imp φ ψ => insert (.imp φ ψ) (flClosure φ ∪ flClosure ψ)
    | .box α ψ => flBox α ψ ∪ flClosure ψ
end

/-- `[α]ψ` always belongs to `flBox α ψ`. -/
theorem box_mem_flBox (α : PDLProg) (ψ : PDLForm) :
    .box α ψ ∈ flBox α ψ := by
  cases α <;> simp [flBox]

/-- Every formula belongs to its own Fischer–Ladner closure. -/
theorem self_mem_flClosure (φ : PDLForm) :
    φ ∈ flClosure φ := by
  cases φ with
  | ff => simp [flClosure]
  | atom p => simp [flClosure]
  | imp φ ψ => simp [flClosure]
  | box α ψ =>
    rw [flClosure, Finset.mem_union]
    exact Or.inl (box_mem_flBox α ψ)

/-- Internal mutual proof of the exact linear cardinality bounds `(flBox α ψ).card ≤ progSize α`
and `(flClosure φ).card ≤ formSize φ`. -/
private theorem fl_card_le_mutual :
    ∀ s : PDLForm ⊕ (PDLProg × PDLForm),
      match s with
      | .inl φ => (flClosure φ).card ≤ formSize φ
      | .inr (α, ψ) => (flBox α ψ).card ≤ progSize α
  | .inl .ff => by simp [flClosure, formSize]
  | .inl (.atom p) => by simp [flClosure, formSize]
  | .inl (.imp φ₁ φ₂) => by
    have h1 := fl_card_le_mutual (.inl φ₁)
    have h2 := fl_card_le_mutual (.inl φ₂)
    dsimp only
    rw [flClosure, formSize]
    have hi := Finset.card_insert_le (.imp φ₁ φ₂) (flClosure φ₁ ∪ flClosure φ₂)
    have hu := Finset.card_union_le (flClosure φ₁) (flClosure φ₂)
    omega
  | .inl (.box α ψ) => by
    have h1 := fl_card_le_mutual (.inr (α, ψ))
    have h2 := fl_card_le_mutual (.inl ψ)
    dsimp only
    rw [flClosure, formSize]
    have hu := Finset.card_union_le (flBox α ψ) (flClosure ψ)
    omega
  | .inr (.prog a, ψ) => by simp [flBox, progSize]
  | .inr (.seq α₁ α₂, ψ) => by
    have h1 := fl_card_le_mutual (.inr (α₁, .box α₂ ψ))
    have h2 := fl_card_le_mutual (.inr (α₂, ψ))
    dsimp only
    rw [flBox, progSize]
    have hi := Finset.card_insert_le (.box (.seq α₁ α₂) ψ)
      (flBox α₁ (.box α₂ ψ) ∪ flBox α₂ ψ)
    have hu := Finset.card_union_le (flBox α₁ (.box α₂ ψ)) (flBox α₂ ψ)
    omega
  | .inr (.choice α₁ α₂, ψ) => by
    have h1 := fl_card_le_mutual (.inr (α₁, ψ))
    have h2 := fl_card_le_mutual (.inr (α₂, ψ))
    dsimp only
    rw [flBox, progSize]
    have hi := Finset.card_insert_le (.box (.choice α₁ α₂) ψ) (flBox α₁ ψ ∪ flBox α₂ ψ)
    have hu := Finset.card_union_le (flBox α₁ ψ) (flBox α₂ ψ)
    omega
  | .inr (.star α₁, ψ) => by
    have h1 := fl_card_le_mutual (.inr (α₁, .box (.star α₁) ψ))
    dsimp only
    rw [flBox, progSize]
    have hi := Finset.card_insert_le (.box (.star α₁) ψ) (flBox α₁ (.box (.star α₁) ψ))
    omega
  | .inr (.test χ, ψ) => by
    have h1 := fl_card_le_mutual (.inl χ)
    dsimp only
    rw [flBox, progSize]
    have hi := Finset.card_insert_le (.box (.test χ) ψ) (flClosure χ)
    omega
termination_by s =>
  match s with
  | .inl φ => formSize φ
  | .inr (α, _) => progSize α
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- Exact linear cardinality bound on `flBox α ψ` in terms of `progSize α`. -/
theorem flBox_card_le (α : PDLProg) (ψ : PDLForm) :
    (flBox α ψ).card ≤ progSize α :=
  fl_card_le_mutual (.inr (α, ψ))

/-- **Exact Linear Cardinality Bound (`flClosure_card_le`):**
The Fischer–Ladner closure of `φ` has cardinality at most `formSize φ` (`O(|φ|)`). -/
theorem flClosure_card_le (φ : PDLForm) :
    (flClosure φ).card ≤ formSize φ :=
  fl_card_le_mutual (.inl φ)

/-- Loose `2 * formSize φ` cardinality corollary matching presentations that include single
negations alongside `FL(φ)`. -/
theorem flClosure_card_le_two_mul (φ : PDLForm) :
    (flClosure φ).card ≤ 2 * formSize φ := by
  have := flClosure_card_le φ
  omega

/-- Relative Fischer–Ladner closure predicate `IsFLClosedIn A FSet`: every formula in `A` has
all of its one-step Fischer–Ladner children inside `FSet` (implication subformulas, box bodies,
and `seq`, `choice`, `star`, and `test` decompositions). -/
structure IsFLClosedIn (A FSet : Finset PDLForm) : Prop where
  -- Closed under implication antecedent.
  imp_left : ∀ {φ ψ}, .imp φ ψ ∈ A → φ ∈ FSet
  -- Closed under implication consequent.
  imp_right : ∀ {φ ψ}, .imp φ ψ ∈ A → ψ ∈ FSet
  -- Closed under box body extraction.
  box_body : ∀ {α ψ}, .box α ψ ∈ A → ψ ∈ FSet
  -- Closed under sequential decomposition `[α; β]ψ ↦ [α][β]ψ` and `[β]ψ`.
  box_seq : ∀ {α β ψ}, .box (.seq α β) ψ ∈ A → .box α (.box β ψ) ∈ FSet ∧ .box β ψ ∈ FSet
  -- Closed under choice decomposition `[α ∪ β]ψ ↦ [α]ψ` and `[β]ψ`.
  box_choice : ∀ {α β ψ}, .box (.choice α β) ψ ∈ A → .box α ψ ∈ FSet ∧ .box β ψ ∈ FSet
  -- Closed under star unfolding `[α*]ψ ↦ [α][α*]ψ`.
  box_star : ∀ {α ψ}, .box (.star α) ψ ∈ A → .box α (.box (.star α) ψ) ∈ FSet
  -- Closed under test guard extraction `[?χ]ψ ↦ χ`.
  box_test : ∀ {χ ψ}, .box (.test χ) ψ ∈ A → χ ∈ FSet

/-- A finite set `FSet` of PDL formulas is **Fischer–Ladner closed (`IsFLClosed FSet`)** if every
formula in `FSet` has all of its Fischer–Ladner children in `FSet`. -/
abbrev IsFLClosed (FSet : Finset PDLForm) : Prop :=
  IsFLClosedIn FSet FSet

/-- Union combinator for `IsFLClosedIn`. -/
private theorem isFLClosedIn_union {A B FSet : Finset PDLForm}
    (hA : IsFLClosedIn A FSet) (hB : IsFLClosedIn B FSet) : IsFLClosedIn (A ∪ B) FSet where
  imp_left h := (Finset.mem_union.mp h).elim hA.imp_left hB.imp_left
  imp_right h := (Finset.mem_union.mp h).elim hA.imp_right hB.imp_right
  box_body h := (Finset.mem_union.mp h).elim hA.box_body hB.box_body
  box_seq h := (Finset.mem_union.mp h).elim hA.box_seq hB.box_seq
  box_choice h := (Finset.mem_union.mp h).elim hA.box_choice hB.box_choice
  box_star h := (Finset.mem_union.mp h).elim hA.box_star hB.box_star
  box_test h := (Finset.mem_union.mp h).elim hA.box_test hB.box_test

/-- Mutual proof that `flClosure φ` and `flBox α ψ` are relatively Fischer–Ladner closed inside
any ambient superset `FSet` (containing `ψ` in the `flBox` case). -/
private theorem fl_isFLClosedIn_mutual :
    ∀ s : PDLForm ⊕ PDLProg,
      match s with
      | .inl φ => ∀ FSet, flClosure φ ⊆ FSet → IsFLClosedIn (flClosure φ) FSet
      | .inr α => ∀ ψ FSet, flBox α ψ ⊆ FSet → ψ ∈ FSet → IsFLClosedIn (flBox α ψ) FSet
  | .inl .ff => by
    intro FSet _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [flClosure]
  | .inl (.atom p) => by
    intro FSet _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [flClosure]
  | .inl (.imp φ₁ φ₂) => by
    have ih₁ := fl_isFLClosedIn_mutual (.inl φ₁)
    have ih₂ := fl_isFLClosedIn_mutual (.inl φ₂)
    intro FSet hsub
    rw [flClosure] at hsub ⊢
    have h1sub : flClosure φ₁ ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    have h2sub : flClosure φ₂ ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    have hu := isFLClosedIn_union (ih₁ FSet h1sub) (ih₂ FSet h2sub)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact h1sub (self_mem_flClosure _)
      · exact hu.imp_left hm
    · intro a b h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact h2sub (self_mem_flClosure _)
      · exact hu.imp_right hm
    · intro γ χ h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_body hm
    · intro γ δ χ h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_seq hm
    · intro γ δ χ h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_choice hm
    · intro γ χ h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_star hm
    · intro χ₁ χ₂ h
      rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_test hm
  | .inl (.box α ψ) => by
    have ihα := fl_isFLClosedIn_mutual (.inr α)
    have ihψ := fl_isFLClosedIn_mutual (.inl ψ)
    intro FSet hsub
    rw [flClosure] at hsub ⊢
    have hαsub : flBox α ψ ⊆ FSet := fun x hx => hsub (Finset.mem_union_left _ hx)
    have hψsub : flClosure ψ ⊆ FSet := fun x hx => hsub (Finset.mem_union_right _ hx)
    exact isFLClosedIn_union (ihα ψ FSet hαsub (hψsub (self_mem_flClosure ψ))) (ihψ FSet hψsub)
  | .inr (.prog a) => by
    intro ψ FSet _ hψ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; simp [flBox] at h
    · intro _ _ h; simp [flBox] at h
    · intro γ χ h; simp [flBox] at h; rcases h with ⟨_, rfl⟩; exact hψ
    · intro _ _ _ h; simp [flBox] at h
    · intro _ _ _ h; simp [flBox] at h
    · intro _ _ h; simp [flBox] at h
    · intro _ _ h; simp [flBox] at h
  | .inr (.seq α₁ α₂) => by
    have ih₁ := fl_isFLClosedIn_mutual (.inr α₁)
    have ih₂ := fl_isFLClosedIn_mutual (.inr α₂)
    intro ψ FSet hsub hψ
    rw [flBox] at hsub ⊢
    have h1sub : flBox α₁ (.box α₂ ψ) ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    have h2sub : flBox α₂ ψ ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    have hbox2 : .box α₂ ψ ∈ FSet := h2sub (box_mem_flBox α₂ ψ)
    have hu := isFLClosedIn_union (ih₁ (.box α₂ ψ) FSet h1sub hbox2) (ih₂ ψ FSet h2sub hψ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.imp_left hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.imp_right hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact hψ
      · exact hu.box_body hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact ⟨h1sub (box_mem_flBox α₁ (.box α₂ ψ)), hbox2⟩
      · exact hu.box_seq hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_choice hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_star hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_test hm
  | .inr (.choice α₁ α₂) => by
    have ih₁ := fl_isFLClosedIn_mutual (.inr α₁)
    have ih₂ := fl_isFLClosedIn_mutual (.inr α₂)
    intro ψ FSet hsub hψ
    rw [flBox] at hsub ⊢
    have h1sub : flBox α₁ ψ ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    have h2sub : flBox α₂ ψ ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    have hu := isFLClosedIn_union (ih₁ ψ FSet h1sub hψ) (ih₂ ψ FSet h2sub hψ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.imp_left hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.imp_right hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact hψ
      · exact hu.box_body hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_seq hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact ⟨h1sub (box_mem_flBox α₁ ψ), h2sub (box_mem_flBox α₂ ψ)⟩
      · exact hu.box_choice hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_star hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact hu.box_test hm
  | .inr (.star α₁) => by
    have ih₁ := fl_isFLClosedIn_mutual (.inr α₁)
    intro ψ FSet hsub hψ
    rw [flBox] at hsub ⊢
    have h1sub : flBox α₁ (.box (.star α₁) ψ) ⊆ FSet := fun x hx =>
      hsub (Finset.mem_insert_of_mem hx)
    have hstar : .box (.star α₁) ψ ∈ FSet := hsub (Finset.mem_insert_self _ _)
    have htail := ih₁ (.box (.star α₁) ψ) FSet h1sub hstar
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.imp_left hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.imp_right hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact hψ
      · exact htail.box_body hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_seq hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_choice hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact h1sub (box_mem_flBox α₁ (.box (.star α₁) ψ))
      · exact htail.box_star hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_test hm
  | .inr (.test χ) => by
    have ihχ := fl_isFLClosedIn_mutual (.inl χ)
    intro ψ FSet hsub hψ
    rw [flBox] at hsub ⊢
    have hχsub : flClosure χ ⊆ FSet := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have htail := ihχ FSet hχsub
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.imp_left hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.imp_right hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact hψ
      · exact htail.box_body hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_seq hm
    · intro _ _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_choice hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq
      · exact htail.box_star hm
    · intro _ _ h; rcases Finset.mem_insert.mp h with heq | hm
      · cases heq; exact hχsub (self_mem_flClosure χ)
      · exact htail.box_test hm
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- `flClosure φ` is Fischer–Ladner closed for every PDL formula `φ`. -/
theorem flClosure_isFLClosed (φ : PDLForm) : IsFLClosed (flClosure φ) :=
  fl_isFLClosedIn_mutual (.inl φ) (flClosure φ) (Finset.Subset.refl _)

/-- A regular program `α` is active in `FSet` (`InFLProg FSet α`) if `[α]ψ ∈ FSet` for some formula `ψ`. -/
def InFLProg (FSet : Finset PDLForm) (α : PDLProg) : Prop :=
  ∃ ψ, .box α ψ ∈ FSet

/-! ## Section 2: Fischer–Ladner Filtration Quotient & Filtration Lemma -/

/-- The subset of formulas in `FSet` satisfied at state `w` of model `M`. -/
noncomputable def filtrationRepSet {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) (w : W) :
    Finset PDLForm := by
  classical
  exact FSet.filter (fun ψ => pdlSat M w ψ)

/-- Every realized filtration representative is a subset of `FSet`. -/
theorem filtrationRepSet_subset {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) (w : W) :
    filtrationRepSet M FSet w ⊆ FSet := by
  classical
  simp [filtrationRepSet]

/-- Membership characterization for `filtrationRepSet M FSet w`. -/
theorem mem_filtrationRepSet {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) (w : W)
    {ψ : PDLForm} :
    ψ ∈ filtrationRepSet M FSet w ↔ ψ ∈ FSet ∧ pdlSat M w ψ := by
  classical
  simp [filtrationRepSet]

/-- States of the Fischer–Ladner filtration quotient `W / ∼_FSet`, represented concretely as
realized subsets of `FSet`. -/
def FiltrationState {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) : Type :=
  { S : Finset PDLForm // ∃ w : W, filtrationRepSet M FSet w = S }

/-- Quotient projection `rep : W → FiltrationState M FSet`. -/
noncomputable def filtrationRep {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) (w : W) :
    FiltrationState M FSet :=
  ⟨filtrationRepSet M FSet w, ⟨w, rfl⟩⟩

-- Every filtration state embeds into `FSet.powerset`, yielding a `Fintype` instance.
noncomputable instance instFintypeFiltrationState {W : Type} (M : PDLModel W)
    (FSet : Finset PDLForm) : Fintype (FiltrationState M FSet) := by
  classical
  let f : FiltrationState M FSet → { S : Finset PDLForm // S ∈ FSet.powerset } :=
    fun S => ⟨S.1, Finset.mem_powerset.mpr (by
      rcases S.2 with ⟨w, hw⟩
      rw [← hw]
      exact filtrationRepSet_subset M FSet w)⟩
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    exact Subtype.ext (congrArg (fun x : { S : Finset PDLForm // S ∈ FSet.powerset } => x.1) h)
  exact Fintype.ofInjective f hf

/-- **Filtration Cardinality Bound:** The quotient state space `FiltrationState M FSet` has
cardinality at most `2 ^ FSet.card`. -/
theorem filtrationState_card_le {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) :
    Fintype.card (FiltrationState M FSet) ≤ 2 ^ FSet.card := by
  classical
  let f : FiltrationState M FSet → { S : Finset PDLForm // S ∈ FSet.powerset } :=
    fun S => ⟨S.1, Finset.mem_powerset.mpr (by
      rcases S.2 with ⟨w, hw⟩
      rw [← hw]
      exact filtrationRepSet_subset M FSet w)⟩
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    exact Subtype.ext (congrArg (fun x : { S : Finset PDLForm // S ∈ FSet.powerset } => x.1) h)
  calc
    Fintype.card (FiltrationState M FSet)
        ≤ Fintype.card { S : Finset PDLForm // S ∈ FSet.powerset } :=
          Fintype.card_le_of_injective f hf
    _ = FSet.powerset.card := Fintype.card_coe FSet.powerset
    _ = 2 ^ FSet.card := Finset.card_powerset FSet

/-- The **Fischer–Ladner Filtration Model** `FiltrationModel M FSet` on `FiltrationState M FSet`,
with atomic valuation `V_F p S ↔ atom p ∈ S` and existentially projected atomic transitions
`R_F a S T ↔ ∃ u v, rep u = S ∧ rep v = T ∧ M.rel a u v`. -/
noncomputable def FiltrationModel {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) :
    PDLModel (FiltrationState M FSet) where
  val p S := .atom p ∈ S.1
  rel a S T := ∃ u v : W, filtrationRep M FSet u = S ∧ filtrationRep M FSet v = T ∧ M.rel a u v

/-- Combined induction predicate for the Filtration Lemma over `PDLForm ⊕ PDLProg`. -/
private def filtrationProp {W : Type} (M : PDLModel W) (FSet : Finset PDLForm) :
    PDLForm ⊕ PDLProg → Prop
  | .inl ψ =>
      ψ ∈ FSet → ∀ S : FiltrationState M FSet, pdlSat (FiltrationModel M FSet) S ψ ↔ ψ ∈ S.1
  | .inr α =>
      InFLProg FSet α →
      (∀ u v : W, pdlRel M α u v →
        pdlRel (FiltrationModel M FSet) α (filtrationRep M FSet u) (filtrationRep M FSet v)) ∧
      (∀ ψ S T, .box α ψ ∈ FSet →
        pdlRel (FiltrationModel M FSet) α S T → .box α ψ ∈ S.1 → ψ ∈ T.1)

/-- Internal mutual well-founded proof of the Fischer–Ladner Filtration Lemma for any
Fischer–Ladner closed finite set `FSet`. -/
private theorem filtration_mutual {W : Type} (M : PDLModel W) {FSet : Finset PDLForm}
    (hFSet : IsFLClosed FSet) :
    ∀ s : PDLForm ⊕ PDLProg, filtrationProp M FSet s
  | .inl .ff => by
    intro hmem S
    rcases S.2 with ⟨w, hw⟩
    rw [pdlSat_ff, ← hw, mem_filtrationRepSet, pdlSat_ff]
    simp
  | .inl (.atom p) => by
    intro _ S
    simp [FiltrationModel]
  | .inl (.imp ψ₁ ψ₂) => by
    have ih₁ := filtration_mutual M hFSet (.inl ψ₁)
    have ih₂ := filtration_mutual M hFSet (.inl ψ₂)
    intro hmem S
    have h1 : ψ₁ ∈ FSet := hFSet.imp_left hmem
    have h2 : ψ₂ ∈ FSet := hFSet.imp_right hmem
    rw [pdlSat_imp, ih₁ h1 S, ih₂ h2 S]
    rcases S.2 with ⟨w, hw⟩
    rw [← hw, mem_filtrationRepSet, mem_filtrationRepSet, mem_filtrationRepSet, pdlSat_imp]
    tauto
  | .inl (.box α ψ) => by
    have ihα := filtration_mutual M hFSet (.inr α)
    have ihψ := filtration_mutual M hFSet (.inl ψ)
    intro hmem S
    have hψ : ψ ∈ FSet := hFSet.box_body hmem
    have hα : InFLProg FSet α := ⟨ψ, hmem⟩
    rcases ihα hα with ⟨hfwd, hbwd⟩
    rw [pdlSat_box]
    constructor
    · intro hbox
      rcases S.2 with ⟨w, hw⟩
      have hS : filtrationRep M FSet w = S := Subtype.ext hw
      rw [← hw, mem_filtrationRepSet]
      refine ⟨hmem, ?_⟩
      rw [pdlSat_box]
      intro v hrel
      have hrelF : pdlRel (FiltrationModel M FSet) α S (filtrationRep M FSet v) := by
        rw [← hS]; exact hfwd w v hrel
      have hsatF : pdlSat (FiltrationModel M FSet) (filtrationRep M FSet v) ψ := hbox _ hrelF
      have hmemv : ψ ∈ (filtrationRep M FSet v).1 := (ihψ hψ _).mp hsatF
      exact ((mem_filtrationRepSet M FSet v).mp hmemv).2
    · intro hmemS T hrelF
      exact (ihψ hψ T).mpr (hbwd ψ S T hmem hrelF hmemS)
  | .inr (.prog a) => by
    intro _
    refine ⟨?_, ?_⟩
    · intro u v hrel
      rw [pdlRel_prog] at hrel ⊢
      exact ⟨u, v, rfl, rfl, hrel⟩
    · intro ψ S T hmem hrel hS
      rw [pdlRel_prog] at hrel
      rcases hrel with ⟨u, v, hu, hv, huv⟩
      have hψ : ψ ∈ FSet := hFSet.box_body hmem
      rw [← hu] at hS
      have hsat : pdlSat M u (.box (.prog a) ψ) := ((mem_filtrationRepSet M FSet u).mp hS).2
      rw [pdlSat_box] at hsat
      have hsatv : pdlSat M v ψ := hsat v ((pdlRel_prog M a u v).mpr huv)
      rw [← hv]
      exact (mem_filtrationRepSet M FSet v).mpr ⟨hψ, hsatv⟩
  | .inr (.seq α₁ α₂) => by
    have ih₁ := filtration_mutual M hFSet (.inr α₁)
    have ih₂ := filtration_mutual M hFSet (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    rcases hFSet.box_seq hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨.box α₂ ψ₀, h1⟩ with ⟨hfwd₁, hbwd₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hfwd₂, hbwd₂⟩
    refine ⟨?_, ?_⟩
    · intro u v hrel
      rw [pdlRel_seq] at hrel ⊢
      rcases hrel with ⟨x, hux, hxv⟩
      exact ⟨filtrationRep M FSet x, hfwd₁ u x hux, hfwd₂ x v hxv⟩
    · intro ψ S T hmem hrel hS
      rw [pdlRel_seq] at hrel
      rcases hrel with ⟨X, hSX, hXT⟩
      rcases hFSet.box_seq hmem with ⟨ha, hb⟩
      rcases S.2 with ⟨w, hw⟩
      rw [← hw] at hS
      have hsatw : pdlSat M w (.box (.seq α₁ α₂) ψ) := ((mem_filtrationRepSet M FSet w).mp hS).2
      have hseqw : pdlSat M w (.box α₁ (.box α₂ ψ)) :=
        ((pdlSat_iff M w _ _).mp (pdl_valid_seq α₁ α₂ ψ W M w)).mp hsatw
      have hS' : .box α₁ (.box α₂ ψ) ∈ S.1 := by
        rw [← hw]; exact (mem_filtrationRepSet M FSet w).mpr ⟨ha, hseqw⟩
      have hX : .box α₂ ψ ∈ X.1 := hbwd₁ (.box α₂ ψ) S X ha hSX hS'
      exact hbwd₂ ψ X T hb hXT hX
  | .inr (.choice α₁ α₂) => by
    have ih₁ := filtration_mutual M hFSet (.inr α₁)
    have ih₂ := filtration_mutual M hFSet (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    rcases hFSet.box_choice hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨ψ₀, h1⟩ with ⟨hfwd₁, hbwd₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hfwd₂, hbwd₂⟩
    refine ⟨?_, ?_⟩
    · intro u v hrel
      rw [pdlRel_choice] at hrel ⊢
      exact hrel.elim (fun h => Or.inl (hfwd₁ u v h)) (fun h => Or.inr (hfwd₂ u v h))
    · intro ψ S T hmem hrel hS
      rcases hFSet.box_choice hmem with ⟨ha, hb⟩
      rcases S.2 with ⟨w, hw⟩
      rw [← hw] at hS
      have hsatw : pdlSat M w (.box (.choice α₁ α₂) ψ) := ((mem_filtrationRepSet M FSet w).mp hS).2
      have hchw := ((pdlSat_iff M w _ _).mp (pdl_valid_choice α₁ α₂ ψ W M w)).mp hsatw
      rw [pdlSat_and] at hchw
      rw [pdlRel_choice] at hrel
      rcases hrel with hrel₁ | hrel₂
      · have hS' : .box α₁ ψ ∈ S.1 := by
          rw [← hw]; exact (mem_filtrationRepSet M FSet w).mpr ⟨ha, hchw.1⟩
        exact hbwd₁ ψ S T ha hrel₁ hS'
      · have hS' : .box α₂ ψ ∈ S.1 := by
          rw [← hw]; exact (mem_filtrationRepSet M FSet w).mpr ⟨hb, hchw.2⟩
        exact hbwd₂ ψ S T hb hrel₂ hS'
  | .inr (.star α₁) => by
    have ih₁ := filtration_mutual M hFSet (.inr α₁)
    rintro ⟨ψ₀, hψ₀⟩
    rcases ih₁ ⟨.box (.star α₁) ψ₀, hFSet.box_star hψ₀⟩ with ⟨hfwd₁, hbwd₁⟩
    refine ⟨?_, ?_⟩
    · intro u v hrel
      rw [pdlRel_star] at hrel ⊢
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih (hfwd₁ b c hbc)
    · intro ψ S T hmem hrel hS
      have hstep : .box α₁ (.box (.star α₁) ψ) ∈ FSet := hFSet.box_star hmem
      have hψ : ψ ∈ FSet := hFSet.box_body hmem
      rw [pdlRel_star] at hrel
      have hTstar : .box (.star α₁) ψ ∈ T.1 := by
        induction hrel with
        | refl => exact hS
        | @tail b c _ hbc ih =>
          rcases b.2 with ⟨w, hw⟩
          rw [← hw] at ih
          have hsatw : pdlSat M w (.box (.star α₁) ψ) :=
            ((mem_filtrationRepSet M FSet w).mp ih).2
          have hmixw := ((pdlSat_iff M w _ _).mp (pdl_valid_mix α₁ ψ W M w)).mp hsatw
          rw [pdlSat_and] at hmixw
          have hb' : .box α₁ (.box (.star α₁) ψ) ∈ b.1 := by
            rw [← hw]; exact (mem_filtrationRepSet M FSet w).mpr ⟨hstep, hmixw.2⟩
          exact hbwd₁ (.box (.star α₁) ψ) b c hstep hbc hb'
      rcases T.2 with ⟨v, hv⟩
      rw [← hv] at hTstar ⊢
      have hsatv : pdlSat M v (.box (.star α₁) ψ) :=
        ((mem_filtrationRepSet M FSet v).mp hTstar).2
      have hmixv := ((pdlSat_iff M v _ _).mp (pdl_valid_mix α₁ ψ W M v)).mp hsatv
      rw [pdlSat_and] at hmixv
      exact (mem_filtrationRepSet M FSet v).mpr ⟨hψ, hmixv.1⟩
  | .inr (.test χ) => by
    have ihχ := filtration_mutual M hFSet (.inl χ)
    rintro ⟨ψ₀, hψ₀⟩
    have hχ : χ ∈ FSet := hFSet.box_test hψ₀
    refine ⟨?_, ?_⟩
    · intro u v hrel
      rw [pdlRel_test] at hrel ⊢
      rcases hrel with ⟨rfl, hsat⟩
      refine ⟨rfl, (ihχ hχ (filtrationRep M FSet u)).mpr ?_⟩
      exact (mem_filtrationRepSet M FSet u).mpr ⟨hχ, hsat⟩
    · intro ψ S T hmem hrel hS
      rw [pdlRel_test] at hrel
      rcases hrel with ⟨rfl, hsatχ⟩
      have hψ : ψ ∈ FSet := hFSet.box_body hmem
      have hχS : χ ∈ S.1 := (ihχ hχ S).mp hsatχ
      rcases S.2 with ⟨w, hw⟩
      rw [← hw] at hS hχS ⊢
      have hsatBox := ((mem_filtrationRepSet M FSet w).mp hS).2
      have hsatChi := ((mem_filtrationRepSet M FSet w).mp hχS).2
      have htest := ((pdlSat_iff M w _ _).mp (pdl_valid_test χ ψ W M w)).mp hsatBox
      rw [pdlSat_imp] at htest
      exact (mem_filtrationRepSet M FSet w).mpr ⟨hψ, htest hsatChi⟩
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- **Fischer–Ladner Filtration Lemma (`fl79_filtration_lemma`):**
For every formula `ψ ∈ flClosure φ` and every state `w` of any Kripke model `M`, `ψ` holds at
`rep w` in `FiltrationModel M (flClosure φ)` if and only if `ψ` holds at `w` in `M`. -/
theorem fl79_filtration_lemma {W : Type} (M : PDLModel W) (φ : PDLForm)
    {ψ : PDLForm} (hψ : ψ ∈ flClosure φ) (w : W) :
    pdlSat (FiltrationModel M (flClosure φ)) (filtrationRep M (flClosure φ) w) ψ ↔
      pdlSat M w ψ := by
  have h := filtration_mutual M (flClosure_isFLClosed φ) (.inl ψ) hψ
    (filtrationRep M (flClosure φ) w)
  rw [h]
  exact ⟨fun hm => ((mem_filtrationRepSet M (flClosure φ) w).mp hm).2,
         fun hs => (mem_filtrationRepSet M (flClosure φ) w).mpr ⟨hψ, hs⟩⟩

/-- Forward program relation preservation across the Fischer–Ladner filtration quotient. -/
theorem fl79_filtration_rel_forward {W : Type} (M : PDLModel W) (φ : PDLForm)
    {α : PDLProg} (hα : InFLProg (flClosure φ) α) (u v : W)
    (hrel : pdlRel M α u v) :
    pdlRel (FiltrationModel M (flClosure φ)) α
      (filtrationRep M (flClosure φ) u) (filtrationRep M (flClosure φ) v) :=
  (filtration_mutual M (flClosure_isFLClosed φ) (.inr α) hα).1 u v hrel

/-- Backward box simulation across the Fischer–Ladner filtration quotient. -/
theorem fl79_filtration_box_backward {W : Type} (M : PDLModel W) (φ : PDLForm)
    {α : PDLProg} {ψ : PDLForm} (hmem : .box α ψ ∈ flClosure φ)
    {S T : FiltrationState M (flClosure φ)}
    (hrel : pdlRel (FiltrationModel M (flClosure φ)) α S T)
    (hS : .box α ψ ∈ S.1) :
    ψ ∈ T.1 :=
  (filtration_mutual M (flClosure_isFLClosed φ) (.inr α) ⟨ψ, hmem⟩).2 ψ S T hmem hrel hS

/-! ## Section 3: Flagship Theorem 1a — Fischer–Ladner Small Model Property -/

/-- **Flagship Theorem 1a (`fl79_finite_model_property`, `Fin n` form):**
A PDL formula `φ` is satisfiable in some Kripke model if and only if it is satisfiable in a
finite Kripke model on `Fin n` with `n ≤ 2 ^ (flClosure φ).card`. -/
theorem fl79_finite_model_property (φ : PDLForm) :
    PDLSat φ ↔
      ∃ (n : ℕ) (M : PDLModel (Fin n)) (w : Fin n),
        n ≤ 2 ^ (flClosure φ).card ∧ pdlSat M w φ := by
  constructor
  · rintro ⟨W, M, w, hsat⟩
    let Q := FiltrationState M (flClosure φ)
    let F := FiltrationModel M (flClosure φ)
    let n := Fintype.card Q
    have hn : n ≤ 2 ^ (flClosure φ).card := filtrationState_card_le M (flClosure φ)
    let e : Q ≃ Fin n := Fintype.equivFin Q
    let M' : PDLModel (Fin n) :=
      { val := fun p i => F.val p (e.symm i)
        rel := fun a i j => F.rel a (e.symm i) (e.symm j) }
    have hsatF : pdlSat F (filtrationRep M (flClosure φ) w) φ :=
      (fl79_filtration_lemma M φ (self_mem_flClosure φ) w).mpr hsat
    have hiso : pdlSat F (filtrationRep M (flClosure φ) w) φ ↔
        pdlSat M' (e (filtrationRep M (flClosure φ) w)) φ :=
      pdl_iso_invariance F M' e
        (fun p q => by simp [M'])
        (fun a u v => by simp [M'])
        (filtrationRep M (flClosure φ) w) φ
    exact ⟨n, M', e (filtrationRep M (flClosure φ) w), hn, hiso.mp hsatF⟩
  · rintro ⟨n, M, w, _, hsat⟩
    exact ⟨Fin n, M, w, hsat⟩

/-- **Finite Model Property (`Fintype` form):** `PDLSat φ` is equivalent to satisfiability in
a finite type `W` of cardinality at most `2 ^ (flClosure φ).card`. -/
theorem fl79_finite_model_property_type (φ : PDLForm) :
    PDLSat φ ↔
      ∃ (W : Type) (_ : Fintype W) (M : PDLModel W) (w : W),
        Fintype.card W ≤ 2 ^ (flClosure φ).card ∧ pdlSat M w φ := by
  rw [fl79_finite_model_property]
  constructor
  · rintro ⟨n, M, w, hn, hsat⟩
    exact ⟨Fin n, inferInstance, M, w, by simpa using hn, hsat⟩
  · rintro ⟨W, _, M, w, hcard, hsat⟩
    let n := Fintype.card W
    let e : W ≃ Fin n := Fintype.equivFin W
    let M' : PDLModel (Fin n) :=
      { val := fun p i => M.val p (e.symm i)
        rel := fun a i j => M.rel a (e.symm i) (e.symm j) }
    have hiso : pdlSat M w φ ↔ pdlSat M' (e w) φ :=
      pdl_iso_invariance M M' e (fun p x => by simp [M']) (fun a u v => by simp [M']) w φ
    exact ⟨n, M', e w, hcard, hiso.mp hsat⟩

/-- **Linear-Exponent Small Model Bound (`2 ^ formSize φ`):** Every satisfiable PDL formula `φ`
has a finite model of cardinality at most `2 ^ formSize φ`. -/
theorem fl79_finite_model_property_formSize (φ : PDLForm) :
    PDLSat φ ↔
      ∃ (n : ℕ) (M : PDLModel (Fin n)) (w : Fin n),
        n ≤ 2 ^ formSize φ ∧ pdlSat M w φ := by
  rw [fl79_finite_model_property]
  constructor
  · rintro ⟨n, M, w, hn, hsat⟩
    have hpow : 2 ^ (flClosure φ).card ≤ 2 ^ formSize φ :=
      Nat.pow_le_pow_right (by omega) (flClosure_card_le φ)
    exact ⟨n, M, w, le_trans hn hpow, hsat⟩
  · rintro ⟨n, M, w, _, hsat⟩
    exact (fl79_finite_model_property φ).mp ⟨Fin n, M, w, hsat⟩

/-! ## Section 4: Computable Hintikka-Type Elimination Decision Procedure -/

mutual
  /-- Computable list version of `flBox α ψ` (before deduplication). -/
  def flBoxList : PDLProg → PDLForm → List PDLForm
    | .prog a, ψ => [.box (.prog a) ψ]
    | .seq α β, ψ =>
        .box (.seq α β) ψ :: (flBoxList α (.box β ψ) ++ flBoxList β ψ)
    | .choice α β, ψ =>
        .box (.choice α β) ψ :: (flBoxList α ψ ++ flBoxList β ψ)
    | .star α, ψ =>
        .box (.star α) ψ :: flBoxList α (.box (.star α) ψ)
    | .test χ, ψ =>
        .box (.test χ) ψ :: flClosureList χ

  /-- Computable list version of `flClosure φ` (before deduplication). -/
  def flClosureList : PDLForm → List PDLForm
    | .ff => [.ff]
    | .atom p => [.atom p]
    | .imp φ ψ => .imp φ ψ :: (flClosureList φ ++ flClosureList ψ)
    | .box α ψ => flBoxList α ψ ++ flClosureList ψ
end

/-- Mutual membership equivalence between `flClosureList` / `flBoxList` and `flClosure` / `flBox`. -/
private theorem mem_flList_mutual :
    ∀ s : PDLForm ⊕ (PDLProg × PDLForm),
      match s with
      | .inl φ => ∀ x, x ∈ flClosureList φ ↔ x ∈ flClosure φ
      | .inr (α, ψ) => ∀ x, x ∈ flBoxList α ψ ↔ x ∈ flBox α ψ
  | .inl .ff => by intro x; simp [flClosureList, flClosure]
  | .inl (.atom p) => by intro x; simp [flClosureList, flClosure]
  | .inl (.imp φ₁ φ₂) => by
    have ih₁ := mem_flList_mutual (.inl φ₁)
    have ih₂ := mem_flList_mutual (.inl φ₂)
    intro x
    simp [flClosureList, flClosure, ih₁ x, ih₂ x]
  | .inl (.box α ψ) => by
    have ihα := mem_flList_mutual (.inr (α, ψ))
    have ihψ := mem_flList_mutual (.inl ψ)
    intro x
    simp [flClosureList, flClosure, ihα x, ihψ x]
  | .inr (.prog a, ψ) => by intro x; simp [flBoxList, flBox]
  | .inr (.seq α₁ α₂, ψ) => by
    have ih₁ := mem_flList_mutual (.inr (α₁, .box α₂ ψ))
    have ih₂ := mem_flList_mutual (.inr (α₂, ψ))
    intro x
    simp [flBoxList, flBox, ih₁ x, ih₂ x]
  | .inr (.choice α₁ α₂, ψ) => by
    have ih₁ := mem_flList_mutual (.inr (α₁, ψ))
    have ih₂ := mem_flList_mutual (.inr (α₂, ψ))
    intro x
    simp [flBoxList, flBox, ih₁ x, ih₂ x]
  | .inr (.star α₁, ψ) => by
    have ih₁ := mem_flList_mutual (.inr (α₁, .box (.star α₁) ψ))
    intro x
    simp [flBoxList, flBox, ih₁ x]
  | .inr (.test χ, ψ) => by
    have ihχ := mem_flList_mutual (.inl χ)
    intro x
    simp [flBoxList, flBox, ihχ x]
termination_by s =>
  match s with
  | .inl φ => formSize φ
  | .inr (α, _) => progSize α
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- Deduplicated computable list of formulas in `flClosure φ`. -/
def flList (φ : PDLForm) : List PDLForm :=
  (flClosureList φ).dedup

/-- Exact membership equivalence `x ∈ flList φ ↔ x ∈ flClosure φ`. -/
theorem mem_flList (φ x : PDLForm) : x ∈ flList φ ↔ x ∈ flClosure φ := by
  rw [flList, List.mem_dedup]
  exact mem_flList_mutual (.inl φ) x

/-- `flList φ` has no duplicate elements. -/
theorem nodup_flList (φ : PDLForm) : (flList φ).Nodup :=
  List.nodup_dedup _

/-- A regular program `α` is **guarded** if every execution path through `α` must cross at
least one atomic program transition (never completing purely via tests or empty `star` steps). -/
def isGuarded : PDLProg → Bool
  | .prog _ => true
  | .seq α β => isGuarded α || isGuarded β
  | .choice α β => isGuarded α && isGuarded β
  | .star _ => false
  | .test _ => false

/-- Formulas whose truth value is chosen independently in a Hintikka generator assignment:
propositional atoms, atomic boxes `[a]ψ`, and unguarded star boxes `[α*]ψ`. All other
formulas (`⊥`, `φ → ψ`, `[α;β]ψ`, `[α∪β]ψ`, `[?χ]ψ`, and guarded `[α*]ψ`) are uniquely
determined by Hintikka local consistency. -/
def isGenerator : PDLForm → Bool
  | .atom _ => true
  | .box (.prog _) _ => true
  | .box (.star α) _ => !isGuarded α
  | _ => false

mutual
  /-- Evaluates a PDL formula deterministically from a Boolean assignment `g` to generators. -/
  def evalForm (g : PDLForm → Bool) : PDLForm → Bool
    | .ff => false
    | .atom p => g (.atom p)
    | .imp φ ψ => (!evalForm g φ) || evalForm g ψ
    | .box α ψ => evalBoxWith g α ψ (evalForm g ψ)

  /-- Evaluates `[α]ψ` from generator assignment `g` and already-computed body truth value `bψ`.
  When `isGuarded α = true`, `bψ` is never inspected, making guarded `[α*]ψ` unfolding strictly
  well-founded. -/
  def evalBoxWith (g : PDLForm → Bool) : PDLProg → PDLForm → Bool → Bool
    | .prog a, ψ, _ => g (.box (.prog a) ψ)
    | .seq α β, ψ, bψ => evalBoxWith g α (.box β ψ) (evalBoxWith g β ψ bψ)
    | .choice α β, ψ, bψ => evalBoxWith g α ψ bψ && evalBoxWith g β ψ bψ
    | .test χ, _, bψ => (!evalForm g χ) || bψ
    | .star α, ψ, bψ =>
        if isGuarded α then
          bψ && evalBoxWith g α (.box (.star α) ψ) false
        else
          g (.box (.star α) ψ)
end

/-- For any guarded program `α`, `evalBoxWith g α ψ b` is independent of its body-value
argument `b`. -/
private theorem evalBoxWith_guarded_irrel (g : PDLForm → Bool) :
    ∀ (α : PDLProg) (ψ : PDLForm) (b₁ b₂ : Bool),
      isGuarded α = true → evalBoxWith g α ψ b₁ = evalBoxWith g α ψ b₂
  | .prog _, _, _, _, _ => by simp [evalBoxWith]
  | .seq α₁ α₂, ψ, b₁, b₂, hg => by
    simp only [isGuarded, Bool.or_eq_true] at hg
    rw [evalBoxWith, evalBoxWith]
    rcases hg with h1 | h2
    · exact evalBoxWith_guarded_irrel g α₁ (.box α₂ ψ) _ _ h1
    · rw [evalBoxWith_guarded_irrel g α₂ ψ b₁ b₂ h2]
  | .choice α₁ α₂, ψ, b₁, b₂, hg => by
    simp only [isGuarded, Bool.and_eq_true] at hg
    rw [evalBoxWith, evalBoxWith,
        evalBoxWith_guarded_irrel g α₁ ψ b₁ b₂ hg.1,
        evalBoxWith_guarded_irrel g α₂ ψ b₁ b₂ hg.2]
  | .star _, _, _, _, hg => by simp [isGuarded] at hg
  | .test _, _, _, _, hg => by simp [isGuarded] at hg

/-- `evalForm g` satisfies the Hintikka sequential composition equation automatically. -/
private theorem evalForm_box_seq (g : PDLForm → Bool) (α β : PDLProg) (ψ : PDLForm) :
    evalForm g (.box (.seq α β) ψ) = evalForm g (.box α (.box β ψ)) := by
  simp [evalForm, evalBoxWith]

/-- `evalForm g` satisfies the Hintikka choice equation automatically. -/
private theorem evalForm_box_choice (g : PDLForm → Bool) (α β : PDLProg) (ψ : PDLForm) :
    evalForm g (.box (.choice α β) ψ) = (evalForm g (.box α ψ) && evalForm g (.box β ψ)) := by
  simp [evalForm, evalBoxWith]

/-- `evalForm g` satisfies the Hintikka test equation automatically. -/
private theorem evalForm_box_test (g : PDLForm → Bool) (χ ψ : PDLForm) :
    evalForm g (.box (.test χ) ψ) = ((!evalForm g χ) || evalForm g ψ) := by
  simp [evalForm, evalBoxWith]

/-- `evalForm g` satisfies the Hintikka star mix equation automatically whenever `α` is guarded. -/
private theorem evalForm_box_star_guarded (g : PDLForm → Bool) {α : PDLProg} (ψ : PDLForm)
    (hg : isGuarded α = true) :
    evalForm g (.box (.star α) ψ) =
      (evalForm g ψ && evalForm g (.box α (.box (.star α) ψ))) := by
  rw [evalForm, evalBoxWith, hg]
  simp only [↓reduceIte]
  rw [evalForm]
  congr 1
  exact evalBoxWith_guarded_irrel g α (.box (.star α) ψ) false _ hg

/-- Generator locality: for any Fischer–Ladner closed `FSet`, if `g₁` and `g₂` agree on all
generators in `FSet`, then `evalForm g₁` and `evalForm g₂` agree on all formulas in `FSet`. -/
private theorem evalForm_congr_generators {FSet : Finset PDLForm} (hFSet : IsFLClosed FSet)
    {g₁ g₂ : PDLForm → Bool}
    (hagree : ∀ x ∈ FSet, isGenerator x = true → g₁ x = g₂ x) :
    ∀ s : PDLForm ⊕ PDLProg,
      match s with
      | .inl φ => φ ∈ FSet → evalForm g₁ φ = evalForm g₂ φ
      | .inr α => ∀ ψ b, .box α ψ ∈ FSet → evalBoxWith g₁ α ψ b = evalBoxWith g₂ α ψ b
  | .inl .ff => by intro _; simp [evalForm]
  | .inl (.atom p) => by
    intro hmem
    simp [evalForm]
    exact hagree (.atom p) hmem rfl
  | .inl (.imp φ₁ φ₂) => by
    have ih₁ := evalForm_congr_generators hFSet hagree (.inl φ₁)
    have ih₂ := evalForm_congr_generators hFSet hagree (.inl φ₂)
    intro hmem
    rw [evalForm, evalForm, ih₁ (hFSet.imp_left hmem), ih₂ (hFSet.imp_right hmem)]
  | .inl (.box α ψ) => by
    have ihα := evalForm_congr_generators hFSet hagree (.inr α)
    have ihψ := evalForm_congr_generators hFSet hagree (.inl ψ)
    intro hmem
    rw [evalForm, evalForm, ihψ (hFSet.box_body hmem), ihα ψ _ hmem]
  | .inr (.prog a) => by
    intro ψ b hmem
    simp [evalBoxWith]
    exact hagree (.box (.prog a) ψ) hmem rfl
  | .inr (.seq α₁ α₂) => by
    have ih₁ := evalForm_congr_generators hFSet hagree (.inr α₁)
    have ih₂ := evalForm_congr_generators hFSet hagree (.inr α₂)
    intro ψ b hmem
    rcases hFSet.box_seq hmem with ⟨h1, h2⟩
    rw [evalBoxWith, evalBoxWith, ih₂ ψ b h2, ih₁ (.box α₂ ψ) _ h1]
  | .inr (.choice α₁ α₂) => by
    have ih₁ := evalForm_congr_generators hFSet hagree (.inr α₁)
    have ih₂ := evalForm_congr_generators hFSet hagree (.inr α₂)
    intro ψ b hmem
    rcases hFSet.box_choice hmem with ⟨h1, h2⟩
    rw [evalBoxWith, evalBoxWith, ih₁ ψ b h1, ih₂ ψ b h2]
  | .inr (.star α₁) => by
    have ih₁ := evalForm_congr_generators hFSet hagree (.inr α₁)
    intro ψ b hmem
    rw [evalBoxWith, evalBoxWith]
    cases hg : isGuarded α₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hgen : isGenerator (.box (.star α₁) ψ) = true := by
        simp [isGenerator, hg]
      exact hagree (.box (.star α₁) ψ) hmem hgen
    · simp only [↓reduceIte]
      rw [ih₁ (.box (.star α₁) ψ) false (hFSet.box_star hmem)]
  | .inr (.test χ) => by
    have ihχ := evalForm_congr_generators hFSet hagree (.inl χ)
    intro ψ b hmem
    rw [evalBoxWith, evalBoxWith, ihχ (hFSet.box_test hmem)]
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- Semantic agreement: when `g` reflects exact Kripke truth at state `w` of model `M`,
`evalForm g ψ` agrees with `pdlSat M w ψ` on every formula `ψ`. -/
private theorem evalForm_of_model {W : Type} (M : PDLModel W) (w : W)
    (g : PDLForm → Bool) (hg : ∀ x, g x = true ↔ pdlSat M w x) :
    ∀ s : PDLForm ⊕ PDLProg,
      match s with
      | .inl φ => evalForm g φ = true ↔ pdlSat M w φ
      | .inr α => ∀ ψ b, (b = true ↔ pdlSat M w ψ) →
          (evalBoxWith g α ψ b = true ↔ pdlSat M w (.box α ψ))
  | .inl .ff => by simp [evalForm]
  | .inl (.atom p) => by simp [evalForm, hg (.atom p)]
  | .inl (.imp φ₁ φ₂) => by
    have ih₁ := evalForm_of_model M w g hg (.inl φ₁)
    have ih₂ := evalForm_of_model M w g hg (.inl φ₂)
    dsimp only
    rw [evalForm, pdlSat_imp]
    cases h1 : evalForm g φ₁ <;> cases h2 : evalForm g φ₂ <;> simp_all
  | .inl (.box α ψ) => by
    have ihα := evalForm_of_model M w g hg (.inr α)
    have ihψ := evalForm_of_model M w g hg (.inl ψ)
    dsimp only
    rw [evalForm]
    exact ihα ψ (evalForm g ψ) ihψ
  | .inr (.prog a) => by
    intro ψ _ _
    simp [evalBoxWith, hg (.box (.prog a) ψ)]
  | .inr (.seq α₁ α₂) => by
    have ih₁ := evalForm_of_model M w g hg (.inr α₁)
    have ih₂ := evalForm_of_model M w g hg (.inr α₂)
    intro ψ b hb
    rw [evalBoxWith]
    have hstep := ih₁ (.box α₂ ψ) (evalBoxWith g α₂ ψ b) (ih₂ ψ b hb)
    have hvalid := (pdlSat_iff M w _ _).mp (pdl_valid_seq α₁ α₂ ψ W M w)
    exact hstep.trans hvalid.symm
  | .inr (.choice α₁ α₂) => by
    have ih₁ := evalForm_of_model M w g hg (.inr α₁)
    have ih₂ := evalForm_of_model M w g hg (.inr α₂)
    intro ψ b hb
    rw [evalBoxWith, Bool.and_eq_true, ih₁ ψ b hb, ih₂ ψ b hb]
    have hvalid := (pdlSat_iff M w _ _).mp (pdl_valid_choice α₁ α₂ ψ W M w)
    rw [pdlSat_and] at hvalid
    exact hvalid.symm
  | .inr (.star α₁) => by
    have ih₁ := evalForm_of_model M w g hg (.inr α₁)
    intro ψ b hb
    rw [evalBoxWith]
    cases hgrd : isGuarded α₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hg (.box (.star α₁) ψ)
    · simp only [↓reduceIte, Bool.and_eq_true]
      have hirrel := evalBoxWith_guarded_irrel g α₁ (.box (.star α₁) ψ) false
        (g (.box (.star α₁) ψ)) hgrd
      rw [hirrel, ih₁ (.box (.star α₁) ψ) (g (.box (.star α₁) ψ)) (hg _), hb]
      have hvalid := (pdlSat_iff M w _ _).mp (pdl_valid_mix α₁ ψ W M w)
      rw [pdlSat_and] at hvalid
      exact hvalid.symm
  | .inr (.test χ) => by
    have ihχ := evalForm_of_model M w g hg (.inl χ)
    intro ψ b hb
    rw [evalBoxWith]
    have hvalid := (pdlSat_iff M w _ _).mp (pdl_valid_test χ ψ W M w)
    rw [pdlSat_imp] at hvalid
    cases h1 : evalForm g χ <;> cases b <;> simp_all
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- Enumerates all sublists of a list `xs`. -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let r := allSublists xs
      r ++ r.map (x :: ·)

/-- Every element of a sublist returned by `allSublists xs` belongs to `xs`. -/
private theorem mem_of_mem_allSublists {α : Type} :
    ∀ {xs s : List α}, s ∈ allSublists xs → ∀ y ∈ s, y ∈ xs
  | [], s, hs, y, hy => by
    simp [allSublists] at hs; subst hs; cases hy
  | x :: xs, s, hs, y, hy => by
    simp only [allSublists, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩
    · exact List.mem_cons_of_mem x (mem_of_mem_allSublists hs y hy)
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_of_mem_allSublists ht y hyt)

/-- `xs.filter p` always belongs to `allSublists xs`. -/
private theorem filter_mem_allSublists {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.filter p ∈ allSublists xs
  | [] => by simp [allSublists]
  | x :: xs => by
    simp only [List.filter_cons, allSublists, List.mem_append, List.mem_map]
    cases p x
    · exact Or.inl (filter_mem_allSublists p xs)
    · exact Or.inr ⟨xs.filter p, filter_mem_allSublists p xs, rfl⟩

/-- If `xs` has no duplicates, then `allSublists xs` has no duplicates. -/
private theorem nodup_allSublists {α : Type} :
    ∀ {xs : List α}, xs.Nodup → (allSublists xs).Nodup
  | [], _ => by simp [allSublists]
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    have ih := nodup_allSublists hxs
    simp only [allSublists]
    rw [List.nodup_append]
    refine ⟨ih, ih.map (fun a b h => List.cons.inj h |>.2), ?_⟩
    intro s hs t ht hst
    subst hst
    rcases List.mem_map.mp ht with ⟨u, _, rfl⟩
    exact hx (mem_of_mem_allSublists hs x List.mem_cons_self)

/-- Evaluates a formula `ψ` at a generator subset `s : List PDLForm`. -/
def evalState (s : List PDLForm) (ψ : PDLForm) : Bool :=
  evalForm (fun x => decide (x ∈ s)) ψ

/-- Extracts all `(a, ψ)` pairs for atomic boxes `[a]ψ ∈ L`. -/
def extractAtomBoxes (L : List PDLForm) : List (ℕ × PDLForm) :=
  L.filterMap fun
    | .box (.prog a) ψ => some (a, ψ)
    | _ => none

/-- Extracts all `(α, ψ)` pairs for star boxes `[α*]ψ ∈ L`. -/
def extractStarBoxes (L : List PDLForm) : List (PDLProg × PDLForm) :=
  L.filterMap fun
    | .box (.star α) ψ => some (α, ψ)
    | _ => none

/-- Extracts all `(α, ψ)` pairs for unguarded star boxes `[α*]ψ ∈ L`. -/
def extractUnguardedStars (L : List PDLForm) : List (PDLProg × PDLForm) :=
  L.filterMap fun
    | .box (.star α) ψ => if isGuarded α then none else some (α, ψ)
    | _ => none

/-- Checks the canonical atomic filtration transition `s —a→ t`: every `[a]ψ` in `atomBoxes`
that holds at `s` forces `ψ` to hold at `t`. -/
def canStep (atomBoxes : List (ℕ × PDLForm)) (a : ℕ) (s t : List PDLForm) : Bool :=
  atomBoxes.all fun (a', ψ) =>
    if a' == a then (!evalState s (.box (.prog a') ψ)) || evalState t ψ else true

/-- Fixed-point reachability iterator for Kleene star `α*` over a finite state list `U`, exiting
early as soon as the visited set stabilizes. Filtering directly against `U` preserves
duplicate-freeness without quadratic list deduplication. -/
def starReach (U : List (List PDLForm)) (step : List PDLForm → List (List PDLForm)) :
    ℕ → List (List PDLForm) → List (List PDLForm)
  | 0, acc => acc
  | n + 1, acc =>
      let stepSets := acc.map step
      let next := U.filter (fun t => decide (t ∈ acc) || stepSets.any (fun r => decide (t ∈ r)))
      if next.length == acc.length then acc else starReach U step n next

/-- Computes all states in `U` reachable from `s` via regular program `α` under the Hintikka
transition relation. -/
def reachFrom (atomBoxes : List (ℕ × PDLForm)) (U : List (List PDLForm)) :
    PDLProg → List PDLForm → List (List PDLForm)
  | .prog a, s => U.filter (fun t => canStep atomBoxes a s t)
  | .test χ, s => if evalState s χ then [s] else []
  | .choice α β, s =>
      let r1 := reachFrom atomBoxes U α s
      let r2 := reachFrom atomBoxes U β s
      U.filter (fun t => decide (t ∈ r1) || decide (t ∈ r2))
  | .seq α β, s =>
      let r1 := reachFrom atomBoxes U α s
      let r2s := r1.map (fun x => reachFrom atomBoxes U β x)
      U.filter (fun t => r2s.any (fun r => decide (t ∈ r)))
  | .star α, s =>
      starReach U (fun x => reachFrom atomBoxes U α x) U.length [s]

/-- Local diamond-fulfillment survival test for state `s` inside candidate state set `U`. -/
def stateSurvives (atomBoxes : List (ℕ × PDLForm)) (starBoxes : List (PDLProg × PDLForm))
    (U : List (List PDLForm)) (s : List PDLForm) : Bool :=
  atomBoxes.all (fun (a, ψ) =>
    evalState s (.box (.prog a) ψ) ||
    U.any (fun t => canStep atomBoxes a s t && !evalState t ψ)) &&
  starBoxes.all (fun (α, ψ) =>
    evalState s (.box (.star α) ψ) ||
    (reachFrom atomBoxes U (.star α) s).any (fun t => !evalState t ψ))

/-- Pratt / Fischer–Ladner Hintikka-type elimination loop with early exit whenever no state
satisfies `φ` or the surviving state set reaches a fixed point. -/
def elimLoop (φ : PDLForm) (atomBoxes : List (ℕ × PDLForm))
    (starBoxes : List (PDLProg × PDLForm)) :
    ℕ → List (List PDLForm) → List (List PDLForm)
  | 0, U => U
  | n + 1, U =>
      if !(U.any (fun s => evalState s φ)) then
        []
      else
        let U' := U.filter (stateSurvives atomBoxes starBoxes U)
        if U'.length == U.length then U else elimLoop φ atomBoxes starBoxes n U'

/-- Initial Hintikka state space for `φ`: all generator subsets of `flList φ` satisfying the
unguarded-star Mix constraint. -/
def initHintikkaStates (φ : PDLForm) : List (List PDLForm) :=
  let L := flList φ
  let gens := L.filter isGenerator
  let unguarded := extractUnguardedStars L
  (allSublists gens).filter fun s =>
    unguarded.all fun (α, ψ) =>
      evalState s (.box (.star α) ψ) ==
        (evalState s ψ && evalState s (.box α (.box (.star α) ψ)))

/-- Final surviving Hintikka state space after type elimination for `φ`. -/
def finalHintikkaStates (φ : PDLForm) : List (List PDLForm) :=
  let L := flList φ
  let atomBoxes := extractAtomBoxes L
  let starBoxes := extractStarBoxes L
  let U₀ := initHintikkaStates φ
  elimLoop φ atomBoxes starBoxes U₀.length U₀

/-- **Executable PDL Satisfiability Decider (`decidePDLSat`):**
Returns `true` iff `φ` survives Pratt/Fischer–Ladner Hintikka-type elimination. -/
def decidePDLSat (φ : PDLForm) : Bool :=
  (finalHintikkaStates φ).any (fun s => evalState s φ)

/-- **Executable PDL Validity Decider (`decidePDLValid`):**
Returns `true` iff `¬φ` is unsatisfiable (`!decidePDLSat (PDLForm.neg φ)`). -/
def decidePDLValid (φ : PDLForm) : Bool :=
  !decidePDLSat (PDLForm.neg φ)

/-! ### Correctness Proofs for `starReach`, `reachFrom`, `elimLoop`, and `decidePDLSat` -/

/-- Helper: if `acc.Nodup`, `acc ⊆ next` as sets, `next.Nodup`, and `next.length = acc.length`,
then `next` and `acc` have the exact same elements. -/
private theorem nodup_subset_eq_of_length {α : Type} [DecidableEq α]
    {acc next : List α} (hacc : acc.Nodup) (hnext : next.Nodup)
    (hsub : ∀ x ∈ acc, x ∈ next) (hlen : next.length = acc.length) :
    ∀ x, x ∈ next ↔ x ∈ acc := by
  have hfs : acc.toFinset ⊆ next.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard : next.toFinset.card ≤ acc.toFinset.card := by
    rw [List.toFinset_card_of_nodup hacc, List.toFinset_card_of_nodup hnext, hlen]
  have heq := Finset.eq_of_subset_of_card_le hfs hcard
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

/-- Helper: if `acc.Nodup`, `next.Nodup`, `∀ x ∈ acc, x ∈ next`, then `acc.length ≤ next.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {acc next : List α} (hacc : acc.Nodup) (hnext : next.Nodup)
    (hsub : ∀ x ∈ acc, x ∈ next) :
    acc.length ≤ next.length := by
  have hfs : acc.toFinset ⊆ next.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have := Finset.card_le_card hfs
  rwa [List.toFinset_card_of_nodup hacc, List.toFinset_card_of_nodup hnext] at this

/-- Every element in `starReach` belongs to `U`, stays reachable by `ReflTransGen` from `acc`,
and contains `acc`; moreover, with sufficient fuel `U.length - acc.length ≤ k`, the result is
closed under `step`. -/
private theorem starReach_spec (step : List PDLForm → List (List PDLForm))
    (U : List (List PDLForm)) (hU : U.Nodup)
    (hstepU : ∀ x ∈ U, ∀ y ∈ step x, y ∈ U) :
    ∀ (k : ℕ) (acc : List (List PDLForm)),
      acc.Nodup →
      (∀ x ∈ acc, x ∈ U) →
      U.length - acc.length ≤ k →
      (∀ x ∈ acc, x ∈ starReach U step k acc) ∧
      (∀ y ∈ starReach U step k acc, y ∈ U) ∧
      (∀ y ∈ starReach U step k acc, ∃ x ∈ acc,
        Relation.ReflTransGen (fun u v => v ∈ step u) x y) ∧
      (∀ x ∈ starReach U step k acc, ∀ y ∈ step x, y ∈ starReach U step k acc)
  | 0, acc, hnd, hsub, hfuel => by
    have hlen_le : acc.length ≤ U.length := nodup_length_le_of_subset hnd hU hsub
    have hlen_eq : U.length = acc.length := by omega
    have heq := nodup_subset_eq_of_length hnd hU hsub hlen_eq
    simp only [starReach]
    refine ⟨fun x hx => hx, hsub,
            fun y hy => ⟨y, hy, Relation.ReflTransGen.refl⟩,
            fun x hx y hy => (heq y).mp (hstepU x (hsub x hx) y hy)⟩
  | k + 1, acc, hnd, hsub, hfuel => by
    let stepSets := acc.map step
    let next := U.filter (fun t => decide (t ∈ acc) || stepSets.any (fun r => decide (t ∈ r)))
    have hnext_nd : next.Nodup := hU.filter _
    have hnext_U : ∀ x ∈ next, x ∈ U := fun x hx => (List.mem_filter.mp hx).1
    have hmem_next : ∀ t, t ∈ next ↔ t ∈ acc ∨ ∃ a ∈ acc, t ∈ step a := by
      intro t
      simp only [next, stepSets, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
                 List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, ht | ⟨r, ⟨a, ha, rfl⟩, htr⟩⟩
        · exact Or.inl ht
        · exact Or.inr ⟨a, ha, htr⟩
      · rintro (ht | ⟨a, ha, hta⟩)
        · exact ⟨hsub t ht, Or.inl ht⟩
        · exact ⟨hstepU a (hsub a ha) t hta, Or.inr ⟨step a, ⟨a, ha, rfl⟩, hta⟩⟩
    have hacc_next : ∀ x ∈ acc, x ∈ next := fun x hx => (hmem_next x).mpr (Or.inl hx)
    rw [starReach]
    cases hlen : (next.length == acc.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlen_ne : next.length ≠ acc.length := by
        intro h; rw [beq_iff_eq.mpr h] at hlen; cases hlen
      have hle : acc.length ≤ next.length := nodup_length_le_of_subset hnd hnext_nd hacc_next
      have hlt : acc.length < next.length := Nat.lt_of_le_of_ne hle (Ne.symm hlen_ne)
      have hnext_le_U : next.length ≤ U.length := nodup_length_le_of_subset hnext_nd hU hnext_U
      have hfuel' : U.length - next.length ≤ k := by omega
      rcases starReach_spec step U hU hstepU k next hnext_nd hnext_U hfuel' with
        ⟨h1, h2, h3, h4⟩
      refine ⟨fun x hx => h1 x (hacc_next x hx), h2, ?_, h4⟩
      intro y hy
      rcases h3 y hy with ⟨z, hz, hzy⟩
      rcases (hmem_next z).mp hz with hz | ⟨a, ha, haz⟩
      · exact ⟨z, hz, hzy⟩
      · exact ⟨a, ha, Relation.ReflTransGen.head haz hzy⟩
    · simp only [↓reduceIte]
      have hlen_eq : next.length = acc.length := beq_iff_eq.mp hlen
      have heq := nodup_subset_eq_of_length hnd hnext_nd hacc_next hlen_eq
      refine ⟨fun x hx => hx, hsub,
              fun y hy => ⟨y, hy, Relation.ReflTransGen.refl⟩,
              fun x hx y hy => (heq y).mp ((hmem_next y).mpr (Or.inr ⟨x, hx, hy⟩))⟩

/-- `reachFrom` stays inside `U` whenever `s ∈ U`. -/
private theorem reachFrom_mem_U (atomBoxes : List (ℕ × PDLForm)) (U : List (List PDLForm))
    (hU : U.Nodup) :
    ∀ (α : PDLProg) (s : List PDLForm), s ∈ U →
      ∀ t ∈ reachFrom atomBoxes U α s, t ∈ U
  | .prog a, s, _, t, ht => by
    simp only [reachFrom, List.mem_filter] at ht
    exact ht.1
  | .test χ, s, hs, t, ht => by
    simp only [reachFrom] at ht
    split at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact hs
    · cases ht
  | .choice α β, s, _, t, ht => by
    simp only [reachFrom, List.mem_filter] at ht
    exact ht.1
  | .seq α β, s, _, t, ht => by
    simp only [reachFrom, List.mem_filter] at ht
    exact ht.1
  | .star α, s, hs, t, ht => by
    rw [reachFrom] at ht
    have hstepU : ∀ x ∈ U, ∀ y ∈ reachFrom atomBoxes U α x, y ∈ U :=
      fun x hx y hy => reachFrom_mem_U atomBoxes U hU α x hx y hy
    have hspec := starReach_spec (fun x => reachFrom atomBoxes U α x) U hU hstepU U.length [s]
      (List.nodup_singleton s) (fun x hx => by simp at hx; subst hx; exact hs) (by simp)
    exact hspec.2.1 t ht

/-- Exact characterization of `reachFrom ... (.star α)` as `ReflTransGen` of `reachFrom ... α`. -/
private theorem mem_reachFrom_star (atomBoxes : List (ℕ × PDLForm)) (U : List (List PDLForm))
    (hU : U.Nodup) (α : PDLProg) {s : List PDLForm} (hs : s ∈ U) (t : List PDLForm) :
    t ∈ reachFrom atomBoxes U (.star α) s ↔
      Relation.ReflTransGen (fun u v => v ∈ reachFrom atomBoxes U α u) s t := by
  rw [reachFrom]
  have hstepU : ∀ x ∈ U, ∀ y ∈ reachFrom atomBoxes U α x, y ∈ U :=
    fun x hx y hy => reachFrom_mem_U atomBoxes U hU α x hx y hy
  rcases starReach_spec (fun x => reachFrom atomBoxes U α x) U hU hstepU U.length [s]
    (List.nodup_singleton s) (fun x hx => by simp at hx; subst hx; exact hs) (by simp) with
    ⟨hmem, _, hreach, hclosed⟩
  constructor
  · intro ht
    rcases hreach t ht with ⟨x, hx, hxt⟩
    simp at hx; subst hx; exact hxt
  · intro hrt
    induction hrt with
    | refl => exact hmem s List.mem_cons_self
    | @tail b c _ hbc ih => exact hclosed b ih c hbc

/-- Helper: `(U.filter p).length = U.length` implies every element of `U` satisfies `p`. -/
private theorem forall_of_filter_length_eq {α : Type} (p : α → Bool) :
    ∀ {U : List α}, (U.filter p).length = U.length → ∀ x ∈ U, p x = true
  | [], _, _, hx => by cases hx
  | a :: as, hlen, x, hx => by
    simp only [List.filter_cons] at hlen
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      have hle : (as.filter p).length ≤ as.length := List.length_filter_le p as
      omega
    · simp only [hpa, ↓reduceIte, List.length_cons] at hlen
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hpa
      · exact forall_of_filter_length_eq p (Nat.succ.inj hlen) x hxs

/-- Soundness invariant of `elimLoop`: the returned list `U*` is a duplicate-free sublist of `U`
in which every state survives `stateSurvives` (whenever fuel `U.length ≤ k`). -/
private theorem elimLoop_sound (φ : PDLForm) (atomBoxes : List (ℕ × PDLForm))
    (starBoxes : List (PDLProg × PDLForm)) :
    ∀ (k : ℕ) (U : List (List PDLForm)),
      U.Nodup → U.length ≤ k →
      let Ustar := elimLoop φ atomBoxes starBoxes k U
      Ustar.Nodup ∧ (∀ s ∈ Ustar, s ∈ U) ∧
      (∀ s ∈ Ustar, stateSurvives atomBoxes starBoxes Ustar s = true)
  | 0, U, hnd, hfuel => by
    have hU : U = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    subst hU
    simp [elimLoop]
  | k + 1, U, hnd, hfuel => by
    rw [elimLoop]
    dsimp only
    cases hhas : U.any (fun s => evalState s φ)
    · simp only [Bool.not_false, ↓reduceIte]
      simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let U' := U.filter (stateSurvives atomBoxes starBoxes U)
      cases hlen : (U'.length == U.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : U'.length ≤ U.length := List.length_filter_le _ U
        have hne : U'.length ≠ U.length := by
          intro h; rw [beq_iff_eq.mpr h] at hlen; cases hlen
        have hlt : U'.length < U.length := Nat.lt_of_le_of_ne hle hne
        have hnd' : U'.Nodup := hnd.filter _
        rcases elimLoop_sound φ atomBoxes starBoxes k U' hnd' (by omega) with ⟨h1, h2, h3⟩
        exact ⟨h1, fun s hs => (List.mem_filter.mp (h2 s hs)).1, h3⟩
      · simp only [↓reduceIte]
        exact ⟨hnd, fun s hs => hs,
               forall_of_filter_length_eq _ (beq_iff_eq.mp hlen)⟩

/-- Kripke model constructed from a surviving Hintikka state space `Ustar`. -/
private def HintikkaModel (atomBoxes : List (ℕ × PDLForm)) (Ustar : List (List PDLForm)) :
    PDLModel { s : List PDLForm // s ∈ Ustar } where
  val p s := evalState s.1 (.atom p) = true
  rel a s t := canStep atomBoxes a s.1 t.1 = true

/-- Combined induction predicate for the Hintikka-Model Truth Lemma over `PDLForm ⊕ PDLProg`. -/
private def hintikkaTruthProp (φ : PDLForm) (Ustar : List (List PDLForm)) :
    PDLForm ⊕ PDLProg → Prop
  | .inl ψ =>
      ψ ∈ flClosure φ → ∀ s : { s : List PDLForm // s ∈ Ustar },
        pdlSat (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) s ψ ↔
          evalState s.1 ψ = true
  | .inr α =>
      InFLProg (flClosure φ) α →
      (∀ s t : { s : List PDLForm // s ∈ Ustar },
        pdlRel (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) α s t ↔
          t.1 ∈ reachFrom (extractAtomBoxes (flList φ)) Ustar α s.1) ∧
      (∀ ψ (s t : { s : List PDLForm // s ∈ Ustar }),
        .box α ψ ∈ flClosure φ →
        pdlRel (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) α s t →
        evalState s.1 (.box α ψ) = true → evalState t.1 ψ = true) ∧
      (∀ ψ (s : { s : List PDLForm // s ∈ Ustar }),
        .box α ψ ∈ flClosure φ →
        evalState s.1 (.box α ψ) = false →
        ∃ t : { s : List PDLForm // s ∈ Ustar },
          pdlRel (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) α s t ∧
          evalState t.1 ψ = false)

/-- Helper: `(a, ψ) ∈ extractAtomBoxes (flList φ)` iff `.box (.prog a) ψ ∈ flClosure φ`. -/
private theorem mem_extractAtomBoxes (φ : PDLForm) (a : ℕ) (ψ : PDLForm) :
    (a, ψ) ∈ extractAtomBoxes (flList φ) ↔ .box (.prog a) ψ ∈ flClosure φ := by
  simp only [extractAtomBoxes, List.mem_filterMap, mem_flList]
  constructor
  · rintro ⟨x, hx, hmatch⟩
    cases x with
    | box α χ =>
      cases α with
      | prog a' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        exact hx
      | _ => simp at hmatch
    | _ => simp at hmatch
  · intro h
    exact ⟨.box (.prog a) ψ, h, rfl⟩

/-- Helper: `(α, ψ) ∈ extractStarBoxes (flList φ)` iff `.box (.star α) ψ ∈ flClosure φ`. -/
private theorem mem_extractStarBoxes (φ : PDLForm) (α : PDLProg) (ψ : PDLForm) :
    (α, ψ) ∈ extractStarBoxes (flList φ) ↔ .box (.star α) ψ ∈ flClosure φ := by
  simp only [extractStarBoxes, List.mem_filterMap, mem_flList]
  constructor
  · rintro ⟨x, hx, hmatch⟩
    cases x with
    | box β χ =>
      cases β with
      | star α' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        exact hx
      | _ => simp at hmatch
    | _ => simp at hmatch
  · intro h
    exact ⟨.box (.star α) ψ, h, rfl⟩

/-- Helper: any state `s ∈ initHintikkaStates φ` satisfies the star Mix equation for every
`[α*]ψ ∈ flClosure φ` (both guarded and unguarded). -/
private theorem evalState_box_star_mix {φ : PDLForm} {s : List PDLForm}
    (hs : s ∈ initHintikkaStates φ) {α : PDLProg} {ψ : PDLForm}
    (hmem : .box (.star α) ψ ∈ flClosure φ) :
    evalState s (.box (.star α) ψ) =
      (evalState s ψ && evalState s (.box α (.box (.star α) ψ))) := by
  by_cases hg : isGuarded α = true
  · exact evalForm_box_star_guarded _ ψ hg
  · simp only [initHintikkaStates, List.mem_filter, List.all_eq_true] at hs
    have hu : (α, ψ) ∈ extractUnguardedStars (flList φ) := by
      simp only [extractUnguardedStars, List.mem_filterMap, mem_flList]
      exact ⟨.box (.star α) ψ, hmem, by simp [hg]⟩
    exact beq_iff_eq.mp (hs.2 (α, ψ) hu)

/-- Mutual Truth Lemma for the surviving Hintikka model `HintikkaModel`. -/
private theorem hintikka_truth_mutual (φ : PDLForm) (Ustar : List (List PDLForm))
    (hnd : Ustar.Nodup)
    (hinit : ∀ s ∈ Ustar, s ∈ initHintikkaStates φ)
    (hsurv : ∀ s ∈ Ustar,
      stateSurvives (extractAtomBoxes (flList φ)) (extractStarBoxes (flList φ)) Ustar s = true) :
    ∀ s : PDLForm ⊕ PDLProg, hintikkaTruthProp φ Ustar s
  | .inl .ff => by
    intro _ s
    simp [evalState, evalForm]
  | .inl (.atom p) => by
    intro _ s
    simp [HintikkaModel]
  | .inl (.imp ψ₁ ψ₂) => by
    have ih₁ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inl ψ₁)
    have ih₂ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inl ψ₂)
    intro hmem s
    have hFSet := flClosure_isFLClosed φ
    rw [pdlSat_imp, ih₁ (hFSet.imp_left hmem) s, ih₂ (hFSet.imp_right hmem) s]
    simp only [evalState, evalForm]
    cases evalForm (fun x => decide (x ∈ s.1)) ψ₁ <;>
      cases evalForm (fun x => decide (x ∈ s.1)) ψ₂ <;> simp
  | .inl (.box α ψ) => by
    have ihα := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α)
    have ihψ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inl ψ)
    intro hmem s
    have hψ : ψ ∈ flClosure φ := (flClosure_isFLClosed φ).box_body hmem
    rcases ihα ⟨ψ, hmem⟩ with ⟨_, hbwd, hfwd⟩
    rw [pdlSat_box]
    constructor
    · intro hall
      cases hval : evalState s.1 (.box α ψ)
      · rcases hfwd ψ s hmem hval with ⟨t, hrel, ht⟩
        have htrue := (ihψ hψ t).mp (hall t hrel)
        rw [ht] at htrue
        cases htrue
      · rfl
    · intro htrue t hrel
      exact (ihψ hψ t).mpr (hbwd ψ s t hmem hrel htrue)
  | .inr (.prog a) => by
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      simp [HintikkaModel, reachFrom, t.2]
    · intro ψ s t hmem hrel hs
      rw [pdlRel_prog] at hrel
      simp only [HintikkaModel, canStep, List.all_eq_true] at hrel
      have hpair : (a, ψ) ∈ extractAtomBoxes (flList φ) :=
        (mem_extractAtomBoxes φ a ψ).mpr hmem
      have hcheck := hrel (a, ψ) hpair
      simp [hs] at hcheck
      exact hcheck
    · intro ψ s hmem hs
      have hsv := hsurv s.1 s.2
      simp only [stateSurvives, Bool.and_eq_true, List.all_eq_true] at hsv
      have hpair : (a, ψ) ∈ extractAtomBoxes (flList φ) :=
        (mem_extractAtomBoxes φ a ψ).mpr hmem
      have hcond := hsv.1 (a, ψ) hpair
      simp only [hs, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨t, htU, hstep, htfalse⟩
      exact ⟨⟨t, htU⟩, (pdlRel_prog _ a s ⟨t, htU⟩).mpr hstep, htfalse⟩
  | .inr (.seq α₁ α₂) => by
    have ih₁ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α₁)
    have ih₂ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    have hFSet := flClosure_isFLClosed φ
    rcases hFSet.box_seq hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨.box α₂ ψ₀, h1⟩ with ⟨hrel₁, hbwd₁, hfwd₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hrel₂, hbwd₂, hfwd₂⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      rw [pdlRel_seq]
      simp only [reachFrom, List.mem_filter, List.any_eq_true, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hsx, hxt⟩
        exact ⟨t.2, _, ⟨x.1, (hrel₁ s x).mp hsx, rfl⟩, (hrel₂ x t).mp hxt⟩
      · rintro ⟨_, _, ⟨x, hsx, rfl⟩, hxt⟩
        have hxU : x ∈ Ustar :=
          reachFrom_mem_U (extractAtomBoxes (flList φ)) Ustar hnd α₁ s.1 s.2 x hsx
        exact ⟨⟨x, hxU⟩, (hrel₁ s ⟨x, hxU⟩).mpr hsx, (hrel₂ ⟨x, hxU⟩ t).mpr hxt⟩
    · intro ψ s t hmem hrel hs
      rw [pdlRel_seq] at hrel
      rcases hrel with ⟨x, hsx, hxt⟩
      rcases hFSet.box_seq hmem with ⟨ha, hb⟩
      have hs' : evalState s.1 (.box α₁ (.box α₂ ψ)) = true := by
        simpa [evalState, evalForm_box_seq] using hs
      have hx : evalState x.1 (.box α₂ ψ) = true := hbwd₁ (.box α₂ ψ) s x ha hsx hs'
      exact hbwd₂ ψ x t hb hxt hx
    · intro ψ s hmem hs
      rcases hFSet.box_seq hmem with ⟨ha, hb⟩
      have hs' : evalState s.1 (.box α₁ (.box α₂ ψ)) = false := by
        simpa [evalState, evalForm_box_seq] using hs
      rcases hfwd₁ (.box α₂ ψ) s ha hs' with ⟨x, hsx, hxf⟩
      rcases hfwd₂ ψ x hb hxf with ⟨t, hxt, htf⟩
      exact ⟨t, (pdlRel_seq _ α₁ α₂ s t).mpr ⟨x, hsx, hxt⟩, htf⟩
  | .inr (.choice α₁ α₂) => by
    have ih₁ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α₁)
    have ih₂ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    have hFSet := flClosure_isFLClosed φ
    rcases hFSet.box_choice hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨ψ₀, h1⟩ with ⟨hrel₁, hbwd₁, hfwd₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hrel₂, hbwd₂, hfwd₂⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      rw [pdlRel_choice]
      simp only [reachFrom, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
                 t.2, true_and, hrel₁ s t, hrel₂ s t]
    · intro ψ s t hmem hrel hs
      rcases hFSet.box_choice hmem with ⟨ha, hb⟩
      have hch : evalState s.1 (.box α₁ ψ) = true ∧ evalState s.1 (.box α₂ ψ) = true := by
        have := evalForm_box_choice (fun x => decide (x ∈ s.1)) α₁ α₂ ψ
        rw [evalState] at hs; rw [this, Bool.and_eq_true] at hs; exact hs
      rw [pdlRel_choice] at hrel
      exact hrel.elim (fun h => hbwd₁ ψ s t ha h hch.1) (fun h => hbwd₂ ψ s t hb h hch.2)
    · intro ψ s hmem hs
      rcases hFSet.box_choice hmem with ⟨ha, hb⟩
      have hch : evalState s.1 (.box α₁ ψ) = false ∨ evalState s.1 (.box α₂ ψ) = false := by
        have := evalForm_box_choice (fun x => decide (x ∈ s.1)) α₁ α₂ ψ
        rw [evalState] at hs; rw [this, Bool.and_eq_false_iff] at hs; exact hs
      rcases hch with hf₁ | hf₂
      · rcases hfwd₁ ψ s ha hf₁ with ⟨t, hrel, ht⟩
        exact ⟨t, (pdlRel_choice _ α₁ α₂ s t).mpr (Or.inl hrel), ht⟩
      · rcases hfwd₂ ψ s hb hf₂ with ⟨t, hrel, ht⟩
        exact ⟨t, (pdlRel_choice _ α₁ α₂ s t).mpr (Or.inr hrel), ht⟩
  | .inr (.star α₁) => by
    have ih₁ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inr α₁)
    rintro ⟨ψ₀, hψ₀⟩
    have hFSet := flClosure_isFLClosed φ
    rcases ih₁ ⟨.box (.star α₁) ψ₀, hFSet.box_star hψ₀⟩ with ⟨hrel₁, hbwd₁, _⟩
    have hrelStar : ∀ s t : { s : List PDLForm // s ∈ Ustar },
        pdlRel (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) (.star α₁) s t ↔
          t.1 ∈ reachFrom (extractAtomBoxes (flList φ)) Ustar (.star α₁) s.1 := by
      intro s t
      rw [pdlRel_star, mem_reachFrom_star _ Ustar hnd α₁ s.2]
      constructor
      · intro hrt
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          exact Relation.ReflTransGen.tail ih ((hrel₁ b c).mp hbc)
      · intro hrt
        have hlift : ∀ u v : List PDLForm,
            Relation.ReflTransGen
              (fun x y => y ∈ reachFrom (extractAtomBoxes (flList φ)) Ustar α₁ x) u v →
            ∀ (hu : u ∈ Ustar) (hv : v ∈ Ustar),
              Relation.ReflTransGen
                (pdlRel (HintikkaModel (extractAtomBoxes (flList φ)) Ustar) α₁)
                ⟨u, hu⟩ ⟨v, hv⟩ := by
          intro u v h
          induction h with
          | refl =>
            intro hu hv
            exact Relation.ReflTransGen.refl
          | @tail b c hub hbc ih =>
            intro hu hc
            have hb : b ∈ Ustar := by
              have hstepU : ∀ x ∈ Ustar, ∀ y ∈ reachFrom (extractAtomBoxes (flList φ)) Ustar α₁ x,
                  y ∈ Ustar :=
                fun x hx y hy => reachFrom_mem_U _ Ustar hnd α₁ x hx y hy
              clear hbc ih hc
              induction hub with
              | refl => exact hu
              | @tail p q _ hpq ihp => exact hstepU p ihp q hpq
            exact Relation.ReflTransGen.tail (ih hu hb) ((hrel₁ ⟨b, hb⟩ ⟨c, hc⟩).mpr hbc)
        exact hlift s.1 t.1 hrt s.2 t.2
    refine ⟨hrelStar, ?_, ?_⟩
    · intro ψ s t hmem hrel hs
      have hstep : .box α₁ (.box (.star α₁) ψ) ∈ flClosure φ := hFSet.box_star hmem
      rw [pdlRel_star] at hrel
      have hTstar : evalState t.1 (.box (.star α₁) ψ) = true := by
        induction hrel with
        | refl => exact hs
        | @tail b c _ hbc ih =>
          have hmix := evalState_box_star_mix (hinit b.1 b.2) hmem
          rw [ih] at hmix
          have hb' : evalState b.1 (.box α₁ (.box (.star α₁) ψ)) = true :=
            (Bool.and_eq_true _ _ |>.mp hmix.symm).2
          exact hbwd₁ (.box (.star α₁) ψ) b c hstep hbc hb'
      have hmixT := evalState_box_star_mix (hinit t.1 t.2) hmem
      rw [hTstar] at hmixT
      exact (Bool.and_eq_true _ _ |>.mp hmixT.symm).1
    · intro ψ s hmem hs
      have hsv := hsurv s.1 s.2
      simp only [stateSurvives, Bool.and_eq_true, List.all_eq_true] at hsv
      have hpair : (α₁, ψ) ∈ extractStarBoxes (flList φ) :=
        (mem_extractStarBoxes φ α₁ ψ).mpr hmem
      have hcond := hsv.2 (α₁, ψ) hpair
      simp only [hs, Bool.false_or, List.any_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨t, htr, htfalse⟩
      have htU : t ∈ Ustar :=
        reachFrom_mem_U (extractAtomBoxes (flList φ)) Ustar hnd (.star α₁) s.1 s.2 t htr
      exact ⟨⟨t, htU⟩, (hrelStar s ⟨t, htU⟩).mpr htr, htfalse⟩
  | .inr (.test χ) => by
    have ihχ := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inl χ)
    rintro ⟨ψ₀, hψ₀⟩
    have hχ : χ ∈ flClosure φ := (flClosure_isFLClosed φ).box_test hψ₀
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      rw [pdlRel_test, ihχ hχ s]
      simp only [reachFrom]
      cases hval : evalState s.1 χ
      · simp
      · simp only [↓reduceIte, List.mem_singleton, and_true]
        exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩
    · intro ψ s t hmem hrel hs
      rw [pdlRel_test, ihχ hχ s] at hrel
      rcases hrel with ⟨rfl, hχt⟩
      have htst := evalForm_box_test (fun x => decide (x ∈ s.1)) χ ψ
      rw [evalState] at hs hχt ⊢
      rw [htst, hχt] at hs
      simpa using hs
    · intro ψ s hmem hs
      have htst := evalForm_box_test (fun x => decide (x ∈ s.1)) χ ψ
      rw [evalState] at hs
      rw [htst, Bool.or_eq_false_iff, Bool.not_eq_false'] at hs
      exact ⟨s, (pdlRel_test _ χ s s).mpr ⟨rfl, (ihχ hχ s).mpr hs.1⟩, hs.2⟩
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

-- Completeness helper: for any model `M` and state `w`, define its generator projection
-- `modelGenRep M φ w`, which agrees with `pdlSat M w` on all formulas of `flClosure φ`.
private noncomputable def modelGenRep {W : Type} (M : PDLModel W) (φ : PDLForm) (w : W) :
    List PDLForm := by
  classical
  exact ((flList φ).filter isGenerator).filter (fun x => decide (pdlSat M w x))

/-- `modelGenRep M φ w` evaluates every formula in `flClosure φ` identically to `pdlSat M w`. -/
private theorem evalState_modelGenRep {W : Type} (M : PDLModel W) (φ : PDLForm) (w : W)
    {ψ : PDLForm} (hψ : ψ ∈ flClosure φ) :
    evalState (modelGenRep M φ w) ψ = true ↔ pdlSat M w ψ := by
  classical
  let gM : PDLForm → Bool := fun x => decide (pdlSat M w x)
  have hagree : ∀ x ∈ flClosure φ, isGenerator x = true →
      decide (x ∈ modelGenRep M φ w) = gM x := by
    intro x hx hgen
    have hmem : x ∈ modelGenRep M φ w ↔ pdlSat M w x := by
      simp [modelGenRep, List.mem_filter, mem_flList, hx, hgen]
    cases h : gM x
    · have hnot : ¬ pdlSat M w x := of_decide_eq_false h
      exact decide_eq_false (fun hm => hnot (hmem.mp hm))
    · have hsat : pdlSat M w x := of_decide_eq_true h
      exact decide_eq_true (hmem.mpr hsat)
  have heq : evalState (modelGenRep M φ w) ψ = evalForm gM ψ :=
    evalForm_congr_generators (flClosure_isFLClosed φ) hagree (.inl ψ) hψ
  rw [heq]
  exact evalForm_of_model M w gM (fun x => by simp [gM]) (.inl ψ)

/-- Every state's generator projection lies in `initHintikkaStates φ`. -/
private theorem modelGenRep_mem_init {W : Type} (M : PDLModel W) (φ : PDLForm) (w : W) :
    modelGenRep M φ w ∈ initHintikkaStates φ := by
  classical
  simp only [initHintikkaStates, List.mem_filter, List.all_eq_true]
  refine ⟨filter_mem_allSublists _ _, ?_⟩
  rintro ⟨α, ψ⟩ hu
  simp only [extractUnguardedStars, List.mem_filterMap, mem_flList] at hu
  rcases hu with ⟨x, hx, hmatch⟩
  cases x with
  | box β χ =>
    cases β with
    | star α' =>
      cases hgrd : isGuarded α'
      · simp only [hgrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        have hFSet := flClosure_isFLClosed φ
        have h1 := evalState_modelGenRep M φ w hx
        have h2 := evalState_modelGenRep M φ w (hFSet.box_body hx)
        have h3 := evalState_modelGenRep M φ w (hFSet.box_star hx)
        have hmix := (pdlSat_iff M w _ _).mp (pdl_valid_mix α' χ W M w)
        rw [pdlSat_and] at hmix
        apply beq_iff_eq.mpr
        cases ha : evalState (modelGenRep M φ w) (.box (.star α') χ) <;>
          cases hb : evalState (modelGenRep M φ w) χ <;>
          cases hc : evalState (modelGenRep M φ w) (.box α' (.box (.star α') χ)) <;>
          simp only [ha, hb, hc, Bool.and_true, Bool.and_false,
                     Bool.false_eq_true, false_iff, true_iff] at h1 h2 h3 ⊢ <;>
          tauto
      · simp [hgrd] at hmatch
    | _ => simp at hmatch
  | _ => simp at hmatch

/-- Program reachability preservation from any model `M` into any `U` containing all
`modelGenRep M φ w`. -/
private theorem modelGenRep_reachFrom {W : Type} (M : PDLModel W) (φ : PDLForm)
    (U : List (List PDLForm)) (hU : U.Nodup) (hsub : ∀ w : W, modelGenRep M φ w ∈ U) :
    ∀ α : PDLProg, InFLProg (flClosure φ) α →
      ∀ u v : W, pdlRel M α u v →
        modelGenRep M φ v ∈ reachFrom (extractAtomBoxes (flList φ)) U α (modelGenRep M φ u)
  | .prog a, _, u, v, hrel => by
    rw [pdlRel_prog] at hrel
    simp only [reachFrom, List.mem_filter, canStep, List.all_eq_true]
    refine ⟨hsub v, ?_⟩
    rintro ⟨a', ψ⟩ hpair
    cases ha : (a' == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have ha' : a' = a := beq_iff_eq.mp ha
      subst ha'
      have hmem : .box (.prog a') ψ ∈ flClosure φ := (mem_extractAtomBoxes φ a' ψ).mp hpair
      have hψ : ψ ∈ flClosure φ := (flClosure_isFLClosed φ).box_body hmem
      cases hs : evalState (modelGenRep M φ u) (.box (.prog a') ψ)
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        have hsat := (evalState_modelGenRep M φ u hmem).mp hs
        rw [pdlSat_box] at hsat
        exact (evalState_modelGenRep M φ v hψ).mpr
          (hsat v ((pdlRel_prog M a' u v).mpr hrel))
  | .test χ, ⟨ψ₀, hψ₀⟩, u, v, hrel => by
    rw [pdlRel_test] at hrel
    rcases hrel with ⟨rfl, hsat⟩
    have hχ : χ ∈ flClosure φ := (flClosure_isFLClosed φ).box_test hψ₀
    have hev : evalState (modelGenRep M φ u) χ = true :=
      (evalState_modelGenRep M φ u hχ).mpr hsat
    simp [reachFrom, hev]
  | .choice α₁ α₂, ⟨ψ₀, hψ₀⟩, u, v, hrel => by
    rcases (flClosure_isFLClosed φ).box_choice hψ₀ with ⟨h1, h2⟩
    rw [pdlRel_choice] at hrel
    simp only [reachFrom, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hsub v, ?_⟩
    exact hrel.elim
      (fun h => Or.inl (modelGenRep_reachFrom M φ U hU hsub α₁ ⟨ψ₀, h1⟩ u v h))
      (fun h => Or.inr (modelGenRep_reachFrom M φ U hU hsub α₂ ⟨ψ₀, h2⟩ u v h))
  | .seq α₁ α₂, ⟨ψ₀, hψ₀⟩, u, v, hrel => by
    rcases (flClosure_isFLClosed φ).box_seq hψ₀ with ⟨h1, h2⟩
    rw [pdlRel_seq] at hrel
    rcases hrel with ⟨x, hux, hxv⟩
    simp only [reachFrom, List.mem_filter, List.any_eq_true, List.mem_map, decide_eq_true_eq]
    exact ⟨hsub v, _,
           ⟨modelGenRep M φ x,
            modelGenRep_reachFrom M φ U hU hsub α₁ ⟨.box α₂ ψ₀, h1⟩ u x hux, rfl⟩,
           modelGenRep_reachFrom M φ U hU hsub α₂ ⟨ψ₀, h2⟩ x v hxv⟩
  | .star α₁, ⟨ψ₀, hψ₀⟩, u, v, hrel => by
    have h1 := (flClosure_isFLClosed φ).box_star hψ₀
    rw [pdlRel_star] at hrel
    rw [mem_reachFrom_star _ U hU α₁ (hsub u)]
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail ih
        (modelGenRep_reachFrom M φ U hU hsub α₁ ⟨.box (.star α₁) ψ₀, h1⟩ b c hbc)

/-- Every `modelGenRep M φ w` survives one elimination step whenever all `modelGenRep M φ v`
lie in `U`. -/
private theorem modelGenRep_survives {W : Type} (M : PDLModel W) (φ : PDLForm)
    (U : List (List PDLForm)) (hU : U.Nodup) (hsub : ∀ w : W, modelGenRep M φ w ∈ U) (w : W) :
    stateSurvives (extractAtomBoxes (flList φ)) (extractStarBoxes (flList φ))
      U (modelGenRep M φ w) = true := by
  simp only [stateSurvives, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ψ⟩ hpair
    have hmem : .box (.prog a) ψ ∈ flClosure φ := (mem_extractAtomBoxes φ a ψ).mp hpair
    have hψ : ψ ∈ flClosure φ := (flClosure_isFLClosed φ).box_body hmem
    cases hs : evalState (modelGenRep M φ w) (.box (.prog a) ψ)
    · simp only [Bool.false_or, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      have hnsat : ¬ pdlSat M w (.box (.prog a) ψ) := fun h => by
        have := (evalState_modelGenRep M φ w hmem).mpr h; rw [hs] at this; cases this
      rw [pdlSat_box] at hnsat
      push Not at hnsat
      rcases hnsat with ⟨v, hrel, hnv⟩
      have hreach := modelGenRep_reachFrom M φ U hU hsub (.prog a) ⟨ψ, hmem⟩ w v hrel
      simp only [reachFrom, List.mem_filter] at hreach
      have hvf : evalState (modelGenRep M φ v) ψ = false := by
        cases hv : evalState (modelGenRep M φ v) ψ
        · rfl
        · exact absurd ((evalState_modelGenRep M φ v hψ).mp hv) hnv
      exact ⟨modelGenRep M φ v, hreach.1, hreach.2, hvf⟩
    · simp
  · rintro ⟨α, ψ⟩ hpair
    have hmem : .box (.star α) ψ ∈ flClosure φ := (mem_extractStarBoxes φ α ψ).mp hpair
    have hψ : ψ ∈ flClosure φ := (flClosure_isFLClosed φ).box_body hmem
    cases hs : evalState (modelGenRep M φ w) (.box (.star α) ψ)
    · simp only [Bool.false_or, List.any_eq_true, Bool.not_eq_true']
      have hnsat : ¬ pdlSat M w (.box (.star α) ψ) := fun h => by
        have := (evalState_modelGenRep M φ w hmem).mpr h; rw [hs] at this; cases this
      rw [pdlSat_box] at hnsat
      push Not at hnsat
      rcases hnsat with ⟨v, hrel, hnv⟩
      have hreach := modelGenRep_reachFrom M φ U hU hsub (.star α) ⟨ψ, hmem⟩ w v hrel
      have hvf : evalState (modelGenRep M φ v) ψ = false := by
        cases hv : evalState (modelGenRep M φ v) ψ
        · rfl
        · exact absurd ((evalState_modelGenRep M φ v hψ).mp hv) hnv
      exact ⟨modelGenRep M φ v, hreach, hvf⟩
    · simp

/-- Completeness invariant of `elimLoop`: if `M, w₀ ⊨ φ` and all `modelGenRep M φ w` lie in `U`,
then all `modelGenRep M φ w` remain in `elimLoop φ ... k U`. -/
private theorem elimLoop_complete {W : Type} (M : PDLModel W) (w₀ : W) (φ : PDLForm)
    (hsat : pdlSat M w₀ φ) :
    ∀ (k : ℕ) (U : List (List PDLForm)),
      U.Nodup → (∀ w : W, modelGenRep M φ w ∈ U) →
      ∀ w : W, modelGenRep M φ w ∈
        elimLoop φ (extractAtomBoxes (flList φ)) (extractStarBoxes (flList φ)) k U
  | 0, _, _, hsub, w => hsub w
  | k + 1, U, hnd, hsub, w => by
    rw [elimLoop]
    dsimp only
    have hhas : U.any (fun s => evalState s φ) = true := by
      rw [List.any_eq_true]
      exact ⟨modelGenRep M φ w₀, hsub w₀,
             (evalState_modelGenRep M φ w₀ (self_mem_flClosure φ)).mpr hsat⟩
    rw [hhas]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let U' := U.filter (stateSurvives (extractAtomBoxes (flList φ))
      (extractStarBoxes (flList φ)) U)
    cases hlen : (U'.length == U.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub' : ∀ v : W, modelGenRep M φ v ∈ U' := fun v =>
        List.mem_filter.mpr ⟨hsub v, modelGenRep_survives M φ U hnd hsub v⟩
      exact elimLoop_complete M w₀ φ hsat k U' (hnd.filter _) hsub' w
    · simp only [↓reduceIte]
      exact hsub w

/-- **Soundness and Completeness of `decidePDLSat` (`decidePDLSat_iff`):**
`decidePDLSat φ = true` if and only if `φ` is satisfiable in some Kripke model. -/
theorem decidePDLSat_iff (φ : PDLForm) :
    decidePDLSat φ = true ↔ PDLSat φ := by
  constructor
  · intro h
    rw [decidePDLSat, List.any_eq_true] at h
    rcases h with ⟨s₀, hs₀U, hs₀φ⟩
    let U₀ := initHintikkaStates φ
    have hnd₀ : U₀.Nodup := (nodup_allSublists ((nodup_flList φ).filter _)).filter _
    rcases elimLoop_sound φ (extractAtomBoxes (flList φ)) (extractStarBoxes (flList φ))
      U₀.length U₀ hnd₀ (le_refl _) with ⟨hnd, hinit, hsurv⟩
    let Ustar := finalHintikkaStates φ
    have htruth := hintikka_truth_mutual φ Ustar hnd hinit hsurv (.inl φ)
      (self_mem_flClosure φ) ⟨s₀, hs₀U⟩
    exact ⟨{ s : List PDLForm // s ∈ Ustar },
           HintikkaModel (extractAtomBoxes (flList φ)) Ustar,
           ⟨s₀, hs₀U⟩, htruth.mpr hs₀φ⟩
  · rintro ⟨W, M, w₀, hsat⟩
    let U₀ := initHintikkaStates φ
    have hnd₀ : U₀.Nodup := (nodup_allSublists ((nodup_flList φ).filter _)).filter _
    have hsub₀ : ∀ w : W, modelGenRep M φ w ∈ U₀ := modelGenRep_mem_init M φ
    have hw₀ : modelGenRep M φ w₀ ∈ finalHintikkaStates φ :=
      elimLoop_complete M w₀ φ hsat U₀.length U₀ hnd₀ hsub₀ w₀
    rw [decidePDLSat, List.any_eq_true]
    exact ⟨modelGenRep M φ w₀, hw₀,
           (evalState_modelGenRep M φ w₀ (self_mem_flClosure φ)).mpr hsat⟩

/-- **Soundness and Completeness of `decidePDLValid` (`decidePDLValid_iff`):**
`decidePDLValid φ = true` if and only if `φ` is valid across all Kripke models. -/
theorem decidePDLValid_iff (φ : PDLForm) :
    decidePDLValid φ = true ↔ PDLValid φ := by
  rw [decidePDLValid, Bool.not_eq_true', pdlValid_iff_not_sat_neg, ← decidePDLSat_iff]
  cases decidePDLSat (PDLForm.neg φ) <;> simp

/-- **Flagship Theorem 1b (`fl79_pdl_decidable`):**
Both PDL satisfiability and PDL validity are decidable via the executable procedures
`decidePDLSat` and `decidePDLValid`. -/
theorem fl79_pdl_decidable (φ : PDLForm) :
    (decidePDLSat φ = true ↔ PDLSat φ) ∧ (decidePDLValid φ = true ↔ PDLValid φ) :=
  ⟨decidePDLSat_iff φ, decidePDLValid_iff φ⟩

/-- Computable `Decidable` instance for `PDLSat φ`. -/
instance instDecidablePDLSat (φ : PDLForm) : Decidable (PDLSat φ) :=
  decidable_of_iff (decidePDLSat φ = true) (decidePDLSat_iff φ)

/-- Computable `Decidable` instance for `PDLValid φ`. -/
instance instDecidablePDLValid (φ : PDLForm) : Decidable (PDLValid φ) :=
  decidable_of_iff (decidePDLValid φ = true) (decidePDLValid_iff φ)

end PNP.FL79FiltrationFiniteModelCore
