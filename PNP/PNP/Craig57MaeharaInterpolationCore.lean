/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Craig57SequentAndCutFreeCore

/-!
# Craig (1957) & Maehara (1960): Constructive Split-Sequent Interpolation & Lyndon Polarity

This module formalizes Maehara's constructive split-sequent interpolation lemma, Lyndon's polarity
refinement, and Craig's Interpolation Theorem for both first-order relational logic and
propositional logic, building on the cut-free Gentzen sequent calculus `LK⁻` and Schütte–Tait
completeness theorem from `PNP.Craig57SequentAndCutFreeCore`.

## Main Results

1. **Flagship Theorem 1 — Constructive Maehara–Craig Split-Sequent Interpolation (`maeharaExtract`,
   `maeharaInterp`, `maehara_split_interpolation`, `lyndon_polarity_refinement`):**
   - By direct structural recursion on any cut-free derivation `π : LKCutFree Γ Δ` and any
     exact partition `(Γ₁, Γ₂, Δ₁, Δ₂)` of `(Γ, Δ)` (`∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂` and
     `∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂`), `maeharaExtract` constructively and computably produces a
     locally closed interpolant `I : FOLFormula` together with cut-free proofs
     `LKCutFree Γ₁ (I :: Δ₁)` and `LKCutFree (I :: Γ₂) Δ₂` satisfying:
     - **Pure shared predicate vocabulary:**
       `vocab(I) ⊆ (vocab(Γ₁) ∪ vocab(Δ₁)) ∩ (vocab(Γ₂) ∪ vocab(Δ₂))`;
     - **Lyndon polarity refinement (`lyndon_polarity_refinement`):** every positive predicate in
       `I` occurs positively in `(Γ₁, Δ₁)` (`pos(Γ₁) ∪ neg(Δ₁)`) and positively in `(Γ₂, Δ₂)`
       (`neg(Γ₂) ∪ pos(Δ₂)`), and symmetrically for negative predicates;
     - **Free-parameter purity:**
       `fvars(I) ⊆ (fvars(Γ₁) ∪ fvars(Δ₁)) ∩ (fvars(Γ₂) ∪ fvars(Δ₂))`,
       handling non-shared witness terms in `allL` and `exR` via capture-free universal/existential
       closure (`closeAt`).
2. **Flagship Theorem 2 — Craig's Interpolation Theorem & Lyndon Monotone Interpolation:**
   - First-order Craig–Lyndon interpolation (`craig57_fol_interpolation_theorem`,
     `craig57_fol_sentence_interpolation`) combining `lkCutFree_complete` with `maeharaExtract`.
   - First-order and propositional Lyndon monotone interpolation
     (`craig57_lyndon_monotone_interpolation`, `craig57_prop_lyndon_monotone_interpolation`),
     together with Tarski and Boolean semantic monotonicity theorems
     (`eval_monotone_of_negVocab_nil`, `propEval_monotone_of_negVocab_nil`).
-/

namespace PNP.Craig57MaeharaInterpolationCore

open PNP.Craig57SequentAndCutFreeCore
open PNP.Craig57PropSequentCore

/-! ## Section 1: Signed List Vocabulary, Partition Helpers & Combinators -/

/-- Signed predicate vocabulary of a list of first-order formulas (`true` = positive,
`false` = negative). -/
def listSignedVocab (pol : Bool) (Γ : List FOLFormula) : List Nat :=
  Γ.flatMap (FOLFormula.signedVocab pol)

/-- Positive list vocabulary coincides with `listSignedVocab true`. -/
theorem listPosVocab_eq_signed (Γ : List FOLFormula) :
    listPosVocab Γ = listSignedVocab true Γ := rfl

/-- Negative list vocabulary coincides with `listSignedVocab false`. -/
theorem listNegVocab_eq_signed (Γ : List FOLFormula) :
    listNegVocab Γ = listSignedVocab false Γ := rfl

private theorem mem_listSigned_of_mem {pol : Bool} {r : Nat} {φ : FOLFormula}
    {Γ : List FOLFormula} (hφ : φ ∈ Γ) (hr : r ∈ φ.signedVocab pol) :
    r ∈ listSignedVocab pol Γ :=
  List.mem_flatMap.mpr ⟨φ, hφ, hr⟩

private theorem mem_listFVars_of_mem {a : Nat} {φ : FOLFormula} {Γ : List FOLFormula}
    (hφ : φ ∈ Γ) (ha : a ∈ φ.fvars) : a ∈ listFVars Γ :=
  List.mem_flatMap.mpr ⟨φ, hφ, ha⟩

private theorem not_mem_listFVars_of_iff {Γ Γ₁ Γ₂ : List FOLFormula} {a : Nat}
    (h : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hna : a ∉ listFVars Γ) :
    a ∉ listFVars Γ₁ ∧ a ∉ listFVars Γ₂ := by
  constructor
  · intro ha
    rcases List.mem_flatMap.mp ha with ⟨χ, hχ, hac⟩
    exact hna (List.mem_flatMap.mpr ⟨χ, (h χ).mpr (Or.inl hχ), hac⟩)
  · intro ha
    rcases List.mem_flatMap.mp ha with ⟨χ, hχ, hac⟩
    exact hna (List.mem_flatMap.mpr ⟨χ, (h χ).mpr (Or.inr hχ), hac⟩)

private theorem lc_cons {φ : FOLFormula} {Γ : List FOLFormula}
    (hφ : φ.LC) (hΓ : ∀ χ ∈ Γ, χ.LC) : ∀ χ ∈ φ :: Γ, χ.LC := fun χ hχ => by
  rcases List.mem_cons.mp hχ with rfl | hm
  · exact hφ
  · exact hΓ χ hm

private theorem lc_cons2 {φ ψ : FOLFormula} {Γ : List FOLFormula}
    (hφ : φ.LC) (hψ : ψ.LC) (hΓ : ∀ χ ∈ Γ, χ.LC) : ∀ χ ∈ φ :: ψ :: Γ, χ.LC :=
  lc_cons hφ (lc_cons hψ hΓ)

private theorem part_cons_left {Γ Γ₁ Γ₂ : List FOLFormula} {φ : FOLFormula}
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) :
    ∀ χ, χ ∈ φ :: Γ ↔ χ ∈ (φ :: Γ₁) ∨ χ ∈ Γ₂ := fun χ => by
  simp only [List.mem_cons, hΓ]; tauto

private theorem part_cons_right {Γ Γ₁ Γ₂ : List FOLFormula} {φ : FOLFormula}
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) :
    ∀ χ, χ ∈ φ :: Γ ↔ χ ∈ Γ₁ ∨ χ ∈ (φ :: Γ₂) := fun χ => by
  simp only [List.mem_cons, hΓ]; tauto

private theorem part_cons2_left {Γ Γ₁ Γ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) :
    ∀ χ, χ ∈ φ :: ψ :: Γ ↔ χ ∈ (φ :: ψ :: Γ₁) ∨ χ ∈ Γ₂ := fun χ => by
  simp only [List.mem_cons, hΓ]; tauto

private theorem part_cons2_right {Γ Γ₁ Γ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) :
    ∀ χ, χ ∈ φ :: ψ :: Γ ↔ χ ∈ Γ₁ ∨ χ ∈ (φ :: ψ :: Γ₂) := fun χ => by
  simp only [List.mem_cons, hΓ]; tauto

private theorem listSigned_cons_elim {pol : Bool} {r : Nat} {φ : FOLFormula}
    {Γ : List FOLFormula} (h : r ∈ listSignedVocab pol (φ :: Γ)) :
    r ∈ φ.signedVocab pol ∨ r ∈ listSignedVocab pol Γ := by
  rcases List.mem_flatMap.mp h with ⟨χ, hχ, hr⟩
  rcases List.mem_cons.mp hχ with rfl | hm
  · exact Or.inl hr
  · exact Or.inr (mem_listSigned_of_mem hm hr)

private theorem listFVars_cons_elim {a : Nat} {φ : FOLFormula} {Γ : List FOLFormula}
    (h : a ∈ listFVars (φ :: Γ)) : a ∈ φ.fvars ∨ a ∈ listFVars Γ := by
  rcases List.mem_flatMap.mp h with ⟨χ, hχ, ha⟩
  rcases List.mem_cons.mp hχ with rfl | hm
  · exact Or.inl ha
  · exact Or.inr (mem_listFVars_of_mem hm ha)

/-- Predicate stating that `I` obeys the full Lyndon signed-polarity condition across
the partition `(Γ₁, Δ₁) | (Γ₂, Δ₂)`. -/
def LyndonPolar (Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula) (I : FOLFormula) : Prop :=
  ∀ (pol : Bool) (r : Nat), r ∈ I.signedVocab pol →
    (r ∈ listSignedVocab pol Γ₁ ∨ r ∈ listSignedVocab (!pol) Δ₁) ∧
    (r ∈ listSignedVocab (!pol) Γ₂ ∨ r ∈ listSignedVocab pol Δ₂)

/-- Predicate stating that every free parameter of `I` occurs free on both sides of
the partition `(Γ₁, Δ₁) | (Γ₂, Δ₂)`. -/
def SharedFVars (Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula) (I : FOLFormula) : Prop :=
  ∀ a ∈ I.fvars, (a ∈ listFVars Γ₁ ∨ a ∈ listFVars Δ₁) ∧ (a ∈ listFVars Γ₂ ∨ a ∈ listFVars Δ₂)

/-- Complete constructive Maehara interpolation certificate for a partitioned sequent
`(Γ₁ ; Γ₂ ⊢ Δ₁ ; Δ₂)`. -/
structure MaeharaResult (Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula) : Type where
  -- Extracted Craig–Lyndon interpolant formula.
  interp : FOLFormula
  -- Local closedness of the extracted interpolant.
  lc : interp.LC
  -- Cut-free derivation of the left half `Γ₁ ⊢ I, Δ₁`.
  proofL : LKCutFree Γ₁ (interp :: Δ₁)
  -- Cut-free derivation of the right half `I, Γ₂ ⊢ Δ₂`.
  proofR : LKCutFree (interp :: Γ₂) Δ₂
  -- Exact Lyndon positive/negative polarity preservation across the split.
  polar : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ interp
  -- Free-parameter purity across the split.
  sharedFVars : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ interp

private theorem lyndon_lift_side1 {Γ₁ Γ₁' Γ₂ Δ₁ Δ₁' Δ₂ : List FOLFormula} {I : FOLFormula}
    (h : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I)
    (hL : ∀ pol r, r ∈ listSignedVocab pol Γ₁ →
      r ∈ listSignedVocab pol Γ₁' ∨ r ∈ listSignedVocab (!pol) Δ₁')
    (hR : ∀ pol r, r ∈ listSignedVocab (!pol) Δ₁ →
      r ∈ listSignedVocab pol Γ₁' ∨ r ∈ listSignedVocab (!pol) Δ₁') :
    LyndonPolar Γ₁' Γ₂ Δ₁' Δ₂ I := fun pol r hr => by
  rcases h pol r hr with ⟨s1, s2⟩
  exact ⟨by rcases s1 with a | b; exact hL pol r a; exact hR pol r b, s2⟩

private theorem lyndon_lift_side2 {Γ₁ Γ₂ Γ₂' Δ₁ Δ₂ Δ₂' : List FOLFormula} {I : FOLFormula}
    (h : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I)
    (hL : ∀ pol r, r ∈ listSignedVocab (!pol) Γ₂ →
      r ∈ listSignedVocab (!pol) Γ₂' ∨ r ∈ listSignedVocab pol Δ₂')
    (hR : ∀ pol r, r ∈ listSignedVocab pol Δ₂ →
      r ∈ listSignedVocab (!pol) Γ₂' ∨ r ∈ listSignedVocab pol Δ₂') :
    LyndonPolar Γ₁ Γ₂' Δ₁ Δ₂' I := fun pol r hr => by
  rcases h pol r hr with ⟨s1, s2⟩
  exact ⟨s1, by rcases s2 with a | b; exact hL pol r a; exact hR pol r b⟩

private theorem fvars_lift_side1 {Γ₁ Γ₁' Γ₂ Δ₁ Δ₁' Δ₂ : List FOLFormula} {I : FOLFormula}
    (h : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I)
    (hL : ∀ a, a ∈ listFVars Γ₁ → a ∈ listFVars Γ₁' ∨ a ∈ listFVars Δ₁')
    (hR : ∀ a, a ∈ listFVars Δ₁ → a ∈ listFVars Γ₁' ∨ a ∈ listFVars Δ₁') :
    SharedFVars Γ₁' Γ₂ Δ₁' Δ₂ I := fun a ha => by
  rcases h a ha with ⟨s1, s2⟩
  exact ⟨by rcases s1 with x | y; exact hL a x; exact hR a y, s2⟩

private theorem fvars_lift_side2 {Γ₁ Γ₂ Γ₂' Δ₁ Δ₂ Δ₂' : List FOLFormula} {I : FOLFormula}
    (h : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I)
    (hL : ∀ a, a ∈ listFVars Γ₂ → a ∈ listFVars Γ₂' ∨ a ∈ listFVars Δ₂')
    (hR : ∀ a, a ∈ listFVars Δ₂ → a ∈ listFVars Γ₂' ∨ a ∈ listFVars Δ₂') :
    SharedFVars Γ₁ Γ₂' Δ₁ Δ₂' I := fun a ha => by
  rcases h a ha with ⟨s1, s2⟩
  exact ⟨s1, by rcases s2 with x | y; exact hL a x; exact hR a y⟩

private theorem lyndon_or {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (h1 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I₁) (h2 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I₂) :
    LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ (.or I₁ I₂) := fun pol r hr => by
  rcases List.mem_append.mp hr with ha | hb
  · exact h1 pol r ha
  · exact h2 pol r hb

private theorem lyndon_and {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (h1 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I₁) (h2 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I₂) :
    LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ (.and I₁ I₂) := fun pol r hr => by
  rcases List.mem_append.mp hr with ha | hb
  · exact h1 pol r ha
  · exact h2 pol r hb

private theorem fvars_or {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (h1 : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I₁) (h2 : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I₂) :
    SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ (.or I₁ I₂) := fun a ha => by
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact h1 a ha1
  · exact h2 a ha2

private theorem fvars_and {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (h1 : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I₁) (h2 : SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I₂) :
    SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ (.and I₁ I₂) := fun a ha => by
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact h1 a ha1
  · exact h2 a ha2

private def mkOrR {Γ₁ Δ₁ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (pL : LKCutFree Γ₁ (I₁ :: I₂ :: Δ₁)) : LKCutFree Γ₁ (.or I₁ I₂ :: Δ₁) :=
  .orR List.mem_cons_self
    (lk_weak (fun _ h => h)
      (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) pL)

private def mkOrL {Γ₂ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (p1 : LKCutFree (I₁ :: Γ₂) Δ₂) (p2 : LKCutFree (I₂ :: Γ₂) Δ₂) :
    LKCutFree (.or I₁ I₂ :: Γ₂) Δ₂ :=
  .orL List.mem_cons_self
    (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) (fun _ h => h) p1)
    (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) (fun _ h => h) p2)

private def mkAndR {Γ₁ Δ₁ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (p1 : LKCutFree Γ₁ (I₁ :: Δ₁)) (p2 : LKCutFree Γ₁ (I₂ :: Δ₁)) :
    LKCutFree Γ₁ (.and I₁ I₂ :: Δ₁) :=
  .andR List.mem_cons_self
    (lk_weak (fun _ h => h) (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) p1)
    (lk_weak (fun _ h => h) (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) p2)

private def mkAndL {Γ₂ Δ₂ : List FOLFormula} {I₁ I₂ : FOLFormula}
    (pR : LKCutFree (I₁ :: I₂ :: Γ₂) Δ₂) : LKCutFree (.and I₁ I₂ :: Γ₂) Δ₂ :=
  .andL List.mem_cons_self
    (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) (fun _ h => h) pR)

private theorem not_mem_listFVars_close_cons {a : Nat} {I : FOLFormula} {Γ : List FOLFormula}
    (hΓ : a ∉ listFVars Γ) : a ∉ listFVars (.all (closeAt 0 a I) :: Γ) ∧
      a ∉ listFVars (.ex (closeAt 0 a I) :: Γ) := by
  constructor <;>
  · intro h
    rcases listFVars_cons_elim h with h1 | h2
    · exact (mem_fvars_closeAt.mp h1).2 rfl
    · exact hΓ h2

/-! ## Section 2: Factored Per-Rule Steps of Maehara Extraction -/

private def maeharaStep_ax {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {r : Nat} {ts : List Term}
    (hL : FOLFormula.atom r ts ∈ Γ) (hR : FOLFormula.atom r ts ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC) (hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.atom r ts ∈ Γ₁ then
    if hR1 : FOLFormula.atom r ts ∈ Δ₁ then
      { interp := .bot
        lc := trivial
        proofL := .ax r ts hL1 (List.mem_cons_of_mem _ hR1)
        proofR := .botL List.mem_cons_self
        polar := fun pol _ h => by cases pol <;> simp [FOLFormula.signedVocab] at h
        sharedFVars := fun _ h => by simp [FOLFormula.fvars] at h }
    else
      have hR2 : FOLFormula.atom r ts ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
      { interp := .atom r ts
        lc := hLCΓ₁ (.atom r ts) hL1
        proofL := .ax r ts hL1 List.mem_cons_self
        proofR := .ax r ts List.mem_cons_self hR2
        polar := fun pol r' hr' => by
          cases pol
          · simp [FOLFormula.signedVocab] at hr'
          · simp only [FOLFormula.signedVocab, ↓reduceIte, List.mem_singleton] at hr'
            subst hr'
            exact ⟨Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab])),
              Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab]))⟩
        sharedFVars := fun a ha =>
          ⟨Or.inl (mem_listFVars_of_mem hL1 ha), Or.inr (mem_listFVars_of_mem hR2 ha)⟩ }
  else
    have hL2 : FOLFormula.atom r ts ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    if hR1 : FOLFormula.atom r ts ∈ Δ₁ then
      { interp := .neg (.atom r ts)
        lc := hLCΓ₂ (.atom r ts) hL2
        proofL := .negR List.mem_cons_self
          (.ax r ts List.mem_cons_self (List.mem_cons_of_mem _ hR1))
        proofR := .negL List.mem_cons_self
          (.ax r ts (List.mem_cons_of_mem _ hL2) List.mem_cons_self)
        polar := fun pol r' hr' => by
          cases pol
          · simp only [FOLFormula.signedVocab, Bool.not_false, ↓reduceIte,
              List.mem_singleton] at hr'
            subst hr'
            exact ⟨Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab])),
              Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab]))⟩
          · simp [FOLFormula.signedVocab] at hr'
        sharedFVars := fun a ha =>
          ⟨Or.inr (mem_listFVars_of_mem hR1 ha), Or.inl (mem_listFVars_of_mem hL2 ha)⟩ }
    else
      have hR2 : FOLFormula.atom r ts ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
      { interp := .top
        lc := trivial
        proofL := .negR List.mem_cons_self (.botL List.mem_cons_self)
        proofR := .ax r ts (List.mem_cons_of_mem _ hL2) hR2
        polar := fun pol _ h => by
          cases pol <;> simp [FOLFormula.top, FOLFormula.signedVocab] at h
        sharedFVars := fun _ h => by simp [FOLFormula.top, FOLFormula.fvars] at h }

private def maeharaStep_botL {Γ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula}
    (hL : FOLFormula.bot ∈ Γ) (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.bot ∈ Γ₁ then
    { interp := .bot
      lc := trivial
      proofL := .botL hL1
      proofR := .botL List.mem_cons_self
      polar := fun pol _ h => by cases pol <;> simp [FOLFormula.signedVocab] at h
      sharedFVars := fun _ h => by simp [FOLFormula.fvars] at h }
  else
    have hL2 : FOLFormula.bot ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    { interp := .top
      lc := trivial
      proofL := .negR List.mem_cons_self (.botL List.mem_cons_self)
      proofR := .botL (List.mem_cons_of_mem _ hL2)
      polar := fun pol _ h => by
        cases pol <;> simp [FOLFormula.top, FOLFormula.signedVocab] at h
      sharedFVars := fun _ h => by simp [FOLFormula.top, FOLFormula.fvars] at h }

private def maeharaStep_negL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula}
    (hL : FOLFormula.neg φ ∈ Γ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ φ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.neg φ ∈ Γ₁ then
    let res := ih Γ₁ Γ₂ (φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons (hLCΓ₁ (.neg φ) hL1) hLCΔ₁) hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := .negL hL1 (lk_weak (fun _ h => h)
        (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) res.proofL)
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inl (mem_listSigned_of_mem hL1 (by simpa [FOLFormula.signedVocab] using h1))
        · exact Or.inr h2)
      sharedFVars := fvars_lift_side1 res.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inl (mem_listFVars_of_mem hL1 h1)
        · exact Or.inr h2) }
  else
    have hL2 : FOLFormula.neg φ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    let res := ih Γ₁ Γ₂ Δ₁ (φ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons (hLCΓ₂ (.neg φ) hL2) hLCΔ₂)
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .negL (List.mem_cons_of_mem _ hL2) res.proofR
      polar := lyndon_lift_side2 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inl (mem_listSigned_of_mem hL2 (by simpa [FOLFormula.signedVocab] using h1))
        · exact Or.inr h2)
      sharedFVars := fvars_lift_side2 res.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inl (mem_listFVars_of_mem hL2 h1)
        · exact Or.inr h2) }

private def maeharaStep_negR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula}
    (hR : FOLFormula.neg φ ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ φ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hR1 : FOLFormula.neg φ ∈ Δ₁ then
    let res := ih (φ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons (hLCΔ₁ (.neg φ) hR1) hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := .negR (List.mem_cons_of_mem _ hR1) res.proofL
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR1 (by simpa [FOLFormula.signedVocab] using h1))
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
      sharedFVars := fvars_lift_side1 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR1 h1)
        · exact Or.inl h2) (fun _ h => Or.inr h) }
  else
    have hR2 : FOLFormula.neg φ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    let res := ih Γ₁ (φ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons (hLCΔ₂ (.neg φ) hR2) hLCΓ₂) hLCΔ₁ hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .negR hR2 (lk_weak
        (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) (fun _ h => h) res.proofR)
      polar := lyndon_lift_side2 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR2 (by simpa [FOLFormula.signedVocab] using h1))
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
      sharedFVars := fvars_lift_side2 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR2 h1)
        · exact Or.inl h2) (fun _ h => Or.inr h) }

private def maeharaStep_andL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hL : FOLFormula.and φ ψ ∈ Γ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ φ :: ψ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.and φ ψ ∈ Γ₁ then
    have hlc := hLCΓ₁ (.and φ ψ) hL1
    let res := ih (φ :: ψ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons2_left hΓ) hΔ
      (lc_cons2 hlc.1 hlc.2 hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := .andL hL1 res.proofL
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | hr1
        · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h1]))
        · rcases listSigned_cons_elim hr1 with h2 | h3
          · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h2]))
          · exact Or.inl h3) (fun _ _ h => Or.inr h)
      sharedFVars := fvars_lift_side1 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | ha1
        · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h1]))
        · rcases listFVars_cons_elim ha1 with h2 | h3
          · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h2]))
          · exact Or.inl h3) (fun _ h => Or.inr h) }
  else
    have hL2 : FOLFormula.and φ ψ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    have hlc := hLCΓ₂ (.and φ ψ) hL2
    let res := ih Γ₁ (φ :: ψ :: Γ₂) Δ₁ Δ₂ (part_cons2_right hΓ) hΔ
      hLCΓ₁ (lc_cons2 hlc.1 hlc.2 hLCΓ₂) hLCΔ₁ hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .andL (List.mem_cons_of_mem _ hL2)
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) (fun _ h => h) res.proofR)
      polar := lyndon_lift_side2 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | hr1
        · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h1]))
        · rcases listSigned_cons_elim hr1 with h2 | h3
          · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h2]))
          · exact Or.inl h3) (fun _ _ h => Or.inr h)
      sharedFVars := fvars_lift_side2 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | ha1
        · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h1]))
        · rcases listFVars_cons_elim ha1 with h2 | h3
          · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h2]))
          · exact Or.inl h3) (fun _ h => Or.inr h) }

private def maeharaStep_andR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hR : FOLFormula.and φ ψ ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih1 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ φ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂)
    (ih2 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ ψ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hR1 : FOLFormula.and φ ψ ∈ Δ₁ then
    have hlc := hLCΔ₁ (.and φ ψ) hR1
    let r1 := ih1 Γ₁ Γ₂ (φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons hlc.1 hLCΔ₁) hLCΔ₂
    let r2 := ih2 Γ₁ Γ₂ (ψ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons hlc.2 hLCΔ₁) hLCΔ₂
    { interp := .or r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkOrR (.andR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR1))
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r1.proofL)
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r2.proofL))
      proofR := mkOrL r1.proofR r2.proofR
      polar := lyndon_or
        (lyndon_lift_side1 r1.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
        (lyndon_lift_side1 r2.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
      sharedFVars := fvars_or
        (fvars_lift_side1 r1.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2))
        (fvars_lift_side1 r2.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2)) }
  else
    have hR2 : FOLFormula.and φ ψ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    have hlc := hLCΔ₂ (.and φ ψ) hR2
    let r1 := ih1 Γ₁ Γ₂ Δ₁ (φ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons hlc.1 hLCΔ₂)
    let r2 := ih2 Γ₁ Γ₂ Δ₁ (ψ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons hlc.2 hLCΔ₂)
    { interp := .and r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkAndR r1.proofL r2.proofL
      proofR := mkAndL (.andR hR2
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r1.proofR)
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r2.proofR))
      polar := lyndon_and
        (lyndon_lift_side2 r1.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
        (lyndon_lift_side2 r2.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
      sharedFVars := fvars_and
        (fvars_lift_side2 r1.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2))
        (fvars_lift_side2 r2.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2)) }

private def maeharaStep_orL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hL : FOLFormula.or φ ψ ∈ Γ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih1 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ φ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂)
    (ih2 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ ψ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.or φ ψ ∈ Γ₁ then
    have hlc := hLCΓ₁ (.or φ ψ) hL1
    let r1 := ih1 (φ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons hlc.1 hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    let r2 := ih2 (ψ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons hlc.2 hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    { interp := .or r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkOrR (.orL hL1
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r1.proofL)
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r2.proofL))
      proofR := mkOrL r1.proofR r2.proofR
      polar := lyndon_or
        (lyndon_lift_side1 r1.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
        (lyndon_lift_side1 r2.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
      sharedFVars := fvars_or
        (fvars_lift_side1 r1.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h))
        (fvars_lift_side1 r2.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h)) }
  else
    have hL2 : FOLFormula.or φ ψ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    have hlc := hLCΓ₂ (.or φ ψ) hL2
    let r1 := ih1 Γ₁ (φ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons hlc.1 hLCΓ₂) hLCΔ₁ hLCΔ₂
    let r2 := ih2 Γ₁ (ψ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons hlc.2 hLCΓ₂) hLCΔ₁ hLCΔ₂
    { interp := .and r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkAndR r1.proofL r2.proofL
      proofR := mkAndL (.orL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL2))
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r1.proofR)
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r2.proofR))
      polar := lyndon_and
        (lyndon_lift_side2 r1.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
        (lyndon_lift_side2 r2.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
      sharedFVars := fvars_and
        (fvars_lift_side2 r1.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h))
        (fvars_lift_side2 r2.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h)) }

private def maeharaStep_orR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hR : FOLFormula.or φ ψ ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ φ :: ψ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hR1 : FOLFormula.or φ ψ ∈ Δ₁ then
    have hlc := hLCΔ₁ (.or φ ψ) hR1
    let res := ih Γ₁ Γ₂ (φ :: ψ :: Δ₁) Δ₂ hΓ (part_cons2_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons2 hlc.1 hlc.2 hLCΔ₁) hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := .orR (List.mem_cons_of_mem _ hR1)
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) res.proofL)
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | hr1
        · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h1]))
        · rcases listSigned_cons_elim hr1 with h2 | h3
          · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h2]))
          · exact Or.inr h3)
      sharedFVars := fvars_lift_side1 res.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | ha1
        · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h1]))
        · rcases listFVars_cons_elim ha1 with h2 | h3
          · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h2]))
          · exact Or.inr h3) }
  else
    have hR2 : FOLFormula.or φ ψ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    have hlc := hLCΔ₂ (.or φ ψ) hR2
    let res := ih Γ₁ Γ₂ Δ₁ (φ :: ψ :: Δ₂) hΓ (part_cons2_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons2 hlc.1 hlc.2 hLCΔ₂)
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .orR hR2 res.proofR
      polar := lyndon_lift_side2 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | hr1
        · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h1]))
        · rcases listSigned_cons_elim hr1 with h2 | h3
          · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h2]))
          · exact Or.inr h3)
      sharedFVars := fvars_lift_side2 res.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | ha1
        · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h1]))
        · rcases listFVars_cons_elim ha1 with h2 | h3
          · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h2]))
          · exact Or.inr h3) }

private def maeharaStep_impL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hL : FOLFormula.imp φ ψ ∈ Γ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih1 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ φ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂)
    (ih2 : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ ψ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.imp φ ψ ∈ Γ₁ then
    have hlc := hLCΓ₁ (.imp φ ψ) hL1
    let r1 := ih1 Γ₁ Γ₂ (φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons hlc.1 hLCΔ₁) hLCΔ₂
    let r2 := ih2 (ψ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons hlc.2 hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    { interp := .or r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkOrR (.impL hL1
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r1.proofL)
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) r2.proofL))
      proofR := mkOrL r1.proofR r2.proofR
      polar := lyndon_or
        (lyndon_lift_side1 r1.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
        (lyndon_lift_side1 r2.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL1 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
      sharedFVars := fvars_or
        (fvars_lift_side1 r1.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2))
        (fvars_lift_side1 r2.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL1 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h)) }
  else
    have hL2 : FOLFormula.imp φ ψ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    have hlc := hLCΓ₂ (.imp φ ψ) hL2
    let r1 := ih1 Γ₁ Γ₂ Δ₁ (φ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons hlc.1 hLCΔ₂)
    let r2 := ih2 Γ₁ (ψ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons hlc.2 hLCΓ₂) hLCΔ₁ hLCΔ₂
    { interp := .and r1.interp r2.interp
      lc := ⟨r1.lc, r2.lc⟩
      proofL := mkAndR r1.proofL r2.proofL
      proofR := mkAndL (.impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL2))
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r1.proofR)
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) r2.proofR))
      polar := lyndon_and
        (lyndon_lift_side2 r1.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inr h2))
        (lyndon_lift_side2 r2.polar (fun pol r hr => by
          rcases listSigned_cons_elim hr with h1 | h2
          · exact Or.inl (mem_listSigned_of_mem hL2 (by simp [FOLFormula.signedVocab, h1]))
          · exact Or.inl h2) (fun _ _ h => Or.inr h))
      sharedFVars := fvars_and
        (fvars_lift_side2 r1.sharedFVars (fun _ h => Or.inl h) (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inr h2))
        (fvars_lift_side2 r2.sharedFVars (fun a ha => by
          rcases listFVars_cons_elim ha with h1 | h2
          · exact Or.inl (mem_listFVars_of_mem hL2 (by simp [FOLFormula.fvars, h1]))
          · exact Or.inl h2) (fun _ h => Or.inr h)) }

private def maeharaStep_impR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ ψ : FOLFormula}
    (hR : FOLFormula.imp φ ψ ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ φ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ ψ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hR1 : FOLFormula.imp φ ψ ∈ Δ₁ then
    have hlc := hLCΔ₁ (.imp φ ψ) hR1
    let res := ih (φ :: Γ₁) Γ₂ (ψ :: Δ₁) Δ₂ (part_cons_left hΓ) (part_cons_left hΔ)
      (lc_cons hlc.1 hLCΓ₁) hLCΓ₂ (lc_cons hlc.2 hLCΔ₁) hLCΔ₂
    { interp := res.interp
      lc := res.lc
      proofL := .impR (List.mem_cons_of_mem _ hR1)
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) res.proofL)
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h1]))
        · exact Or.inl h2) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR1 (by simp [FOLFormula.signedVocab, h1]))
        · exact Or.inr h2)
      sharedFVars := fvars_lift_side1 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h1]))
        · exact Or.inl h2) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR1 (by simp [FOLFormula.fvars, h1]))
        · exact Or.inr h2) }
  else
    have hR2 : FOLFormula.imp φ ψ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    have hlc := hLCΔ₂ (.imp φ ψ) hR2
    let res := ih Γ₁ (φ :: Γ₂) Δ₁ (ψ :: Δ₂) (part_cons_right hΓ) (part_cons_right hΔ)
      hLCΓ₁ (lc_cons hlc.1 hLCΓ₂) hLCΔ₁ (lc_cons hlc.2 hLCΔ₂)
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .impR hR2
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) res.proofR)
      polar := lyndon_lift_side2 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h1]))
        · exact Or.inl h2) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · exact Or.inr (mem_listSigned_of_mem hR2 (by simp [FOLFormula.signedVocab, h1]))
        · exact Or.inr h2)
      sharedFVars := fvars_lift_side2 res.sharedFVars (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h1]))
        · exact Or.inl h2) (fun a ha => by
        rcases listFVars_cons_elim ha with h1 | h2
        · exact Or.inr (mem_listFVars_of_mem hR2 (by simp [FOLFormula.fvars, h1]))
        · exact Or.inr h2) }

private def maeharaStep_allL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula} {a : Nat}
    (hL : FOLFormula.all φ ∈ Γ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ openAt 0 a φ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hL1 : FOLFormula.all φ ∈ Γ₁ then
    let res := ih (openAt 0 a φ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons (lcAt_openAt (hLCΓ₁ (.all φ) hL1)) hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    have hpol0 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ res.interp :=
      lyndon_lift_side1 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inl (mem_listSigned_of_mem hL1 h1)
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
    if ha1 : a ∈ listFVars Γ₁ ∨ a ∈ listFVars Δ₁ then
      { interp := res.interp
        lc := res.lc
        proofL := .allL a hL1 res.proofL
        proofR := res.proofR
        polar := hpol0
        sharedFVars := fun c hc => by
          rcases res.sharedFVars c hc with ⟨s1, s2⟩
          refine ⟨?_, s2⟩
          rcases s1 with h1 | h2
          · rcases listFVars_cons_elim h1 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact ha1
              · exact Or.inl (mem_listFVars_of_mem hL1 hfφ)
            · exact Or.inl hm
          · exact Or.inr h2 }
    else
      have hnaΓ₁ : a ∉ listFVars Γ₁ := fun h => ha1 (Or.inl h)
      have hnaΔ₁ : a ∉ listFVars Δ₁ := fun h => ha1 (Or.inr h)
      have hop : openAt 0 a (closeAt 0 a res.interp) = res.interp := openAt_closeAt res.lc
      { interp := .all (closeAt 0 a res.interp)
        lc := lcAt_closeAt res.lc
        proofL := .allR a List.mem_cons_self hnaΓ₁ (not_mem_listFVars_close_cons hnaΔ₁).1
          (.allL a hL1 (lk_weak (fun _ h => h)
            (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto) res.proofL))
        proofR := .allL a List.mem_cons_self
          (lk_weak (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto)
            (fun _ h => h) res.proofR)
        polar := fun pol r hr => by
          rw [FOLFormula.signedVocab, signedVocab_closeAt] at hr; exact hpol0 pol r hr
        sharedFVars := fun c hc => by
          rcases mem_fvars_closeAt.mp hc with ⟨hc0, hne⟩
          rcases res.sharedFVars c hc0 with ⟨s1, s2⟩
          refine ⟨?_, s2⟩
          rcases s1 with h1 | h2
          · rcases listFVars_cons_elim h1 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact False.elim (hne rfl)
              · exact Or.inl (mem_listFVars_of_mem hL1 hfφ)
            · exact Or.inl hm
          · exact Or.inr h2 }
  else
    have hL2 : FOLFormula.all φ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    let res := ih Γ₁ (openAt 0 a φ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons (lcAt_openAt (hLCΓ₂ (.all φ) hL2)) hLCΓ₂) hLCΔ₁ hLCΔ₂
    have hpol0 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ res.interp :=
      lyndon_lift_side2 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inl (mem_listSigned_of_mem hL2 h1)
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
    if ha2 : a ∈ listFVars Γ₂ ∨ a ∈ listFVars Δ₂ then
      { interp := res.interp
        lc := res.lc
        proofL := res.proofL
        proofR := .allL a (List.mem_cons_of_mem _ hL2)
          (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
            (fun _ h => h) res.proofR)
        polar := hpol0
        sharedFVars := fun c hc => by
          rcases res.sharedFVars c hc with ⟨s1, s2⟩
          refine ⟨s1, ?_⟩
          rcases s2 with h1 | h2
          · rcases listFVars_cons_elim h1 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact ha2
              · exact Or.inl (mem_listFVars_of_mem hL2 hfφ)
            · exact Or.inl hm
          · exact Or.inr h2 }
    else
      have hnaΓ₂ : a ∉ listFVars Γ₂ := fun h => ha2 (Or.inl h)
      have hnaΔ₂ : a ∉ listFVars Δ₂ := fun h => ha2 (Or.inr h)
      have hop : openAt 0 a (closeAt 0 a res.interp) = res.interp := openAt_closeAt res.lc
      { interp := .ex (closeAt 0 a res.interp)
        lc := lcAt_closeAt res.lc
        proofL := .exR a List.mem_cons_self
          (lk_weak (fun _ h => h)
            (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto) res.proofL)
        proofR := .exL a List.mem_cons_self (not_mem_listFVars_close_cons hnaΓ₂).2 hnaΔ₂
          (.allL a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL2))
            (lk_weak (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto)
              (fun _ h => h) res.proofR))
        polar := fun pol r hr => by
          rw [FOLFormula.signedVocab, signedVocab_closeAt] at hr; exact hpol0 pol r hr
        sharedFVars := fun c hc => by
          rcases mem_fvars_closeAt.mp hc with ⟨hc0, hne⟩
          rcases res.sharedFVars c hc0 with ⟨s1, s2⟩
          refine ⟨s1, ?_⟩
          rcases s2 with h1 | h2
          · rcases listFVars_cons_elim h1 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact False.elim (hne rfl)
              · exact Or.inl (mem_listFVars_of_mem hL2 hfφ)
            · exact Or.inl hm
          · exact Or.inr h2 }

private def maeharaStep_allR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula} {a : Nat}
    (hR : FOLFormula.all φ ∈ Δ) (hfreshL : a ∉ listFVars Γ) (hfreshR : a ∉ listFVars Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ openAt 0 a φ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  have ⟨hnaΓ₁, hnaΓ₂⟩ := not_mem_listFVars_of_iff hΓ hfreshL
  have ⟨hnaΔ₁, hnaΔ₂⟩ := not_mem_listFVars_of_iff hΔ hfreshR
  if hR1 : FOLFormula.all φ ∈ Δ₁ then
    let res := ih Γ₁ Γ₂ (openAt 0 a φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons (lcAt_openAt (hLCΔ₁ (.all φ) hR1)) hLCΔ₁) hLCΔ₂
    have hnaI : a ∉ res.interp.fvars := fun ha =>
      (res.sharedFVars a ha).2.elim hnaΓ₂ hnaΔ₂
    have hnaΔ₁' : a ∉ listFVars (res.interp :: Δ₁) := fun h =>
      (listFVars_cons_elim h).elim hnaI hnaΔ₁
    { interp := res.interp
      lc := res.lc
      proofL := .allR a (List.mem_cons_of_mem _ hR1) hnaΓ₁ hnaΔ₁'
        (lk_weak (fun _ h => h)
          (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) res.proofL)
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inr (mem_listSigned_of_mem hR1 h1)
        · exact Or.inr h2)
      sharedFVars := fun c hc => by
        have hne : c ≠ a := fun heq => hnaI (heq ▸ hc)
        rcases res.sharedFVars c hc with ⟨s1, s2⟩
        refine ⟨?_, s2⟩
        rcases s1 with h1 | h2
        · exact Or.inl h1
        · rcases listFVars_cons_elim h2 with hopen | hm
          · rcases mem_fvars_openAt hopen with rfl | hfφ
            · exact False.elim (hne rfl)
            · exact Or.inr (mem_listFVars_of_mem hR1 hfφ)
          · exact Or.inr hm }
  else
    have hR2 : FOLFormula.all φ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    let res := ih Γ₁ Γ₂ Δ₁ (openAt 0 a φ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons (lcAt_openAt (hLCΔ₂ (.all φ) hR2)) hLCΔ₂)
    have hnaI : a ∉ res.interp.fvars := fun ha =>
      (res.sharedFVars a ha).1.elim hnaΓ₁ hnaΔ₁
    have hnaΓ₂' : a ∉ listFVars (res.interp :: Γ₂) := fun h =>
      (listFVars_cons_elim h).elim hnaI hnaΓ₂
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .allR a hR2 hnaΓ₂' hnaΔ₂ res.proofR
      polar := lyndon_lift_side2 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inr (mem_listSigned_of_mem hR2 h1)
        · exact Or.inr h2)
      sharedFVars := fun c hc => by
        have hne : c ≠ a := fun heq => hnaI (heq ▸ hc)
        rcases res.sharedFVars c hc with ⟨s1, s2⟩
        refine ⟨s1, ?_⟩
        rcases s2 with h1 | h2
        · exact Or.inl h1
        · rcases listFVars_cons_elim h2 with hopen | hm
          · rcases mem_fvars_openAt hopen with rfl | hfφ
            · exact False.elim (hne rfl)
            · exact Or.inr (mem_listFVars_of_mem hR2 hfφ)
          · exact Or.inr hm }

private def maeharaStep_exL {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula} {a : Nat}
    (hL : FOLFormula.ex φ ∈ Γ) (hfreshL : a ∉ listFVars Γ) (hfreshR : a ∉ listFVars Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ openAt 0 a φ :: Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  have ⟨hnaΓ₁, hnaΓ₂⟩ := not_mem_listFVars_of_iff hΓ hfreshL
  have ⟨hnaΔ₁, hnaΔ₂⟩ := not_mem_listFVars_of_iff hΔ hfreshR
  if hL1 : FOLFormula.ex φ ∈ Γ₁ then
    let res := ih (openAt 0 a φ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      (lc_cons (lcAt_openAt (hLCΓ₁ (.ex φ) hL1)) hLCΓ₁) hLCΓ₂ hLCΔ₁ hLCΔ₂
    have hnaI : a ∉ res.interp.fvars := fun ha =>
      (res.sharedFVars a ha).2.elim hnaΓ₂ hnaΔ₂
    have hnaΔ₁' : a ∉ listFVars (res.interp :: Δ₁) := fun h =>
      (listFVars_cons_elim h).elim hnaI hnaΔ₁
    { interp := res.interp
      lc := res.lc
      proofL := .exL a hL1 hnaΓ₁ hnaΔ₁' res.proofL
      proofR := res.proofR
      polar := lyndon_lift_side1 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inl (mem_listSigned_of_mem hL1 h1)
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
      sharedFVars := fun c hc => by
        have hne : c ≠ a := fun heq => hnaI (heq ▸ hc)
        rcases res.sharedFVars c hc with ⟨s1, s2⟩
        refine ⟨?_, s2⟩
        rcases s1 with h1 | h2
        · rcases listFVars_cons_elim h1 with hopen | hm
          · rcases mem_fvars_openAt hopen with rfl | hfφ
            · exact False.elim (hne rfl)
            · exact Or.inl (mem_listFVars_of_mem hL1 hfφ)
          · exact Or.inl hm
        · exact Or.inr h2 }
  else
    have hL2 : FOLFormula.ex φ ∈ Γ₂ := ((hΓ _).mp hL).resolve_left hL1
    let res := ih Γ₁ (openAt 0 a φ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      hLCΓ₁ (lc_cons (lcAt_openAt (hLCΓ₂ (.ex φ) hL2)) hLCΓ₂) hLCΔ₁ hLCΔ₂
    have hnaI : a ∉ res.interp.fvars := fun ha =>
      (res.sharedFVars a ha).1.elim hnaΓ₁ hnaΔ₁
    have hnaΓ₂' : a ∉ listFVars (res.interp :: Γ₂) := fun h =>
      (listFVars_cons_elim h).elim hnaI hnaΓ₂
    { interp := res.interp
      lc := res.lc
      proofL := res.proofL
      proofR := .exL a (List.mem_cons_of_mem _ hL2) hnaΓ₂' hnaΔ₂
        (lk_weak (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto)
          (fun _ h => h) res.proofR)
      polar := lyndon_lift_side2 res.polar (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inl (mem_listSigned_of_mem hL2 h1)
        · exact Or.inl h2) (fun _ _ h => Or.inr h)
      sharedFVars := fun c hc => by
        have hne : c ≠ a := fun heq => hnaI (heq ▸ hc)
        rcases res.sharedFVars c hc with ⟨s1, s2⟩
        refine ⟨s1, ?_⟩
        rcases s2 with h1 | h2
        · rcases listFVars_cons_elim h1 with hopen | hm
          · rcases mem_fvars_openAt hopen with rfl | hfφ
            · exact False.elim (hne rfl)
            · exact Or.inl (mem_listFVars_of_mem hL2 hfφ)
          · exact Or.inl hm
        · exact Or.inr h2 }

private def maeharaStep_exR {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula} {φ : FOLFormula} {a : Nat}
    (hR : FOLFormula.ex φ ∈ Δ)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ χ ∈ Γ₁, χ.LC) (hLCΓ₂ : ∀ χ ∈ Γ₂, χ.LC)
    (hLCΔ₁ : ∀ χ ∈ Δ₁, χ.LC) (hLCΔ₂ : ∀ χ ∈ Δ₂, χ.LC)
    (ih : ∀ (A₁ A₂ B₁ B₂ : List FOLFormula),
      (∀ χ, χ ∈ Γ ↔ χ ∈ A₁ ∨ χ ∈ A₂) → (∀ χ, χ ∈ openAt 0 a φ :: Δ ↔ χ ∈ B₁ ∨ χ ∈ B₂) →
      (∀ χ ∈ A₁, χ.LC) → (∀ χ ∈ A₂, χ.LC) →
      (∀ χ ∈ B₁, χ.LC) → (∀ χ ∈ B₂, χ.LC) → MaeharaResult A₁ A₂ B₁ B₂) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  if hR1 : FOLFormula.ex φ ∈ Δ₁ then
    let res := ih Γ₁ Γ₂ (openAt 0 a φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      hLCΓ₁ hLCΓ₂ (lc_cons (lcAt_openAt (hLCΔ₁ (.ex φ) hR1)) hLCΔ₁) hLCΔ₂
    have hpol0 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ res.interp :=
      lyndon_lift_side1 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inr (mem_listSigned_of_mem hR1 h1)
        · exact Or.inr h2)
    if ha1 : a ∈ listFVars Γ₁ ∨ a ∈ listFVars Δ₁ then
      { interp := res.interp
        lc := res.lc
        proofL := .exR a (List.mem_cons_of_mem _ hR1)
          (lk_weak (fun _ h => h)
            (fun χ hχ => by simp only [List.mem_cons] at hχ ⊢; tauto) res.proofL)
        proofR := res.proofR
        polar := hpol0
        sharedFVars := fun c hc => by
          rcases res.sharedFVars c hc with ⟨s1, s2⟩
          refine ⟨?_, s2⟩
          rcases s1 with h1 | h2
          · exact Or.inl h1
          · rcases listFVars_cons_elim h2 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact ha1
              · exact Or.inr (mem_listFVars_of_mem hR1 hfφ)
            · exact Or.inr hm }
    else
      have hnaΓ₁ : a ∉ listFVars Γ₁ := fun h => ha1 (Or.inl h)
      have hnaΔ₁ : a ∉ listFVars Δ₁ := fun h => ha1 (Or.inr h)
      have hop : openAt 0 a (closeAt 0 a res.interp) = res.interp := openAt_closeAt res.lc
      { interp := .all (closeAt 0 a res.interp)
        lc := lcAt_closeAt res.lc
        proofL := .allR a List.mem_cons_self hnaΓ₁ (not_mem_listFVars_close_cons hnaΔ₁).1
          (.exR a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR1))
            (lk_weak (fun _ h => h)
              (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto) res.proofL))
        proofR := .allL a List.mem_cons_self
          (lk_weak (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto)
            (fun _ h => h) res.proofR)
        polar := fun pol r hr => by
          rw [FOLFormula.signedVocab, signedVocab_closeAt] at hr; exact hpol0 pol r hr
        sharedFVars := fun c hc => by
          rcases mem_fvars_closeAt.mp hc with ⟨hc0, hne⟩
          rcases res.sharedFVars c hc0 with ⟨s1, s2⟩
          refine ⟨?_, s2⟩
          rcases s1 with h1 | h2
          · exact Or.inl h1
          · rcases listFVars_cons_elim h2 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact False.elim (hne rfl)
              · exact Or.inr (mem_listFVars_of_mem hR1 hfφ)
            · exact Or.inr hm }
  else
    have hR2 : FOLFormula.ex φ ∈ Δ₂ := ((hΔ _).mp hR).resolve_left hR1
    let res := ih Γ₁ Γ₂ Δ₁ (openAt 0 a φ :: Δ₂) hΓ (part_cons_right hΔ)
      hLCΓ₁ hLCΓ₂ hLCΔ₁ (lc_cons (lcAt_openAt (hLCΔ₂ (.ex φ) hR2)) hLCΔ₂)
    have hpol0 : LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ res.interp :=
      lyndon_lift_side2 res.polar (fun _ _ h => Or.inl h) (fun pol r hr => by
        rcases listSigned_cons_elim hr with h1 | h2
        · rw [signedVocab_openAt] at h1; exact Or.inr (mem_listSigned_of_mem hR2 h1)
        · exact Or.inr h2)
    if ha2 : a ∈ listFVars Γ₂ ∨ a ∈ listFVars Δ₂ then
      { interp := res.interp
        lc := res.lc
        proofL := res.proofL
        proofR := .exR a hR2 res.proofR
        polar := hpol0
        sharedFVars := fun c hc => by
          rcases res.sharedFVars c hc with ⟨s1, s2⟩
          refine ⟨s1, ?_⟩
          rcases s2 with h1 | h2
          · exact Or.inl h1
          · rcases listFVars_cons_elim h2 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact ha2
              · exact Or.inr (mem_listFVars_of_mem hR2 hfφ)
            · exact Or.inr hm }
    else
      have hnaΓ₂ : a ∉ listFVars Γ₂ := fun h => ha2 (Or.inl h)
      have hnaΔ₂ : a ∉ listFVars Δ₂ := fun h => ha2 (Or.inr h)
      have hop : openAt 0 a (closeAt 0 a res.interp) = res.interp := openAt_closeAt res.lc
      { interp := .ex (closeAt 0 a res.interp)
        lc := lcAt_closeAt res.lc
        proofL := .exR a List.mem_cons_self
          (lk_weak (fun _ h => h)
            (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto) res.proofL)
        proofR := .exL a List.mem_cons_self (not_mem_listFVars_close_cons hnaΓ₂).2 hnaΔ₂
          (.exR a hR2 (lk_weak
            (fun χ hχ => by simp only [List.mem_cons, hop] at hχ ⊢; tauto)
            (fun _ h => h) res.proofR))
        polar := fun pol r hr => by
          rw [FOLFormula.signedVocab, signedVocab_closeAt] at hr; exact hpol0 pol r hr
        sharedFVars := fun c hc => by
          rcases mem_fvars_closeAt.mp hc with ⟨hc0, hne⟩
          rcases res.sharedFVars c hc0 with ⟨s1, s2⟩
          refine ⟨s1, ?_⟩
          rcases s2 with h1 | h2
          · exact Or.inl h1
          · rcases listFVars_cons_elim h2 with hopen | hm
            · rcases mem_fvars_openAt hopen with rfl | hfφ
              · exact False.elim (hne rfl)
              · exact Or.inr (mem_listFVars_of_mem hR2 hfφ)
            · exact Or.inr hm }

/-! ## Section 3: Main Constructive Maehara Extraction & Lyndon Polarity -/

/-- **Flagship Construction (`maeharaExtract`):**
Given any cut-free first-order derivation `π : LKCutFree Γ Δ` and any exact partition
`(Γ₁, Γ₂, Δ₁, Δ₂)` of `(Γ, Δ)` into locally closed formulas, computably constructs a
`MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂` containing the Craig–Lyndon interpolant `I`, both cut-free half-proofs,
Lyndon polarity bounds, and shared free-parameter bounds. -/
def maeharaExtract {Γ Δ : List FOLFormula} (π : LKCutFree Γ Δ)
    (Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula)
    (hΓ : ∀ χ, χ ∈ Γ ↔ χ ∈ Γ₁ ∨ χ ∈ Γ₂)
    (hΔ : ∀ χ, χ ∈ Δ ↔ χ ∈ Δ₁ ∨ χ ∈ Δ₂)
    (hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC) (hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC)
    (hLCΔ₁ : ∀ ψ ∈ Δ₁, ψ.LC) (hLCΔ₂ : ∀ ψ ∈ Δ₂, ψ.LC) :
    MaeharaResult Γ₁ Γ₂ Δ₁ Δ₂ :=
  match π with
  | .ax _ _ hL hR => maeharaStep_ax hL hR hΓ hΔ hLCΓ₁ hLCΓ₂
  | .botL hL => maeharaStep_botL hL hΓ
  | .negL hL π' =>
      maeharaStep_negL hL hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .negR hR π' =>
      maeharaStep_negR hR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .andL hL π' =>
      maeharaStep_andL hL hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .andR hR π₁ π₂ =>
      maeharaStep_andR hR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
        (fun _ _ _ _ => maeharaExtract π₁ _ _ _ _) (fun _ _ _ _ => maeharaExtract π₂ _ _ _ _)
  | .orL hL π₁ π₂ =>
      maeharaStep_orL hL hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
        (fun _ _ _ _ => maeharaExtract π₁ _ _ _ _) (fun _ _ _ _ => maeharaExtract π₂ _ _ _ _)
  | .orR hR π' =>
      maeharaStep_orR hR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .impL hL π₁ π₂ =>
      maeharaStep_impL hL hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
        (fun _ _ _ _ => maeharaExtract π₁ _ _ _ _) (fun _ _ _ _ => maeharaExtract π₂ _ _ _ _)
  | .impR hR π' =>
      maeharaStep_impR hR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .allL _ hL π' =>
      maeharaStep_allL hL hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .allR _ hR hfL hfR π' =>
      maeharaStep_allR hR hfL hfR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
        (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .exL _ hL hfL hfR π' =>
      maeharaStep_exL hL hfL hfR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
        (fun _ _ _ _ => maeharaExtract π' _ _ _ _)
  | .exR _ hR π' =>
      maeharaStep_exR hR hΓ hΔ hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂ (fun _ _ _ _ => maeharaExtract π' _ _ _ _)

/-- Computably extracted first-order Maehara interpolant for a partitioned cut-free derivation
`π : LKCutFree (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)`. -/
def maeharaInterp {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula}
    (π : LKCutFree (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂))
    (hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC) (hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC)
    (hLCΔ₁ : ∀ ψ ∈ Δ₁, ψ.LC) (hLCΔ₂ : ∀ ψ ∈ Δ₂, ψ.LC) : FOLFormula :=
  (maeharaExtract π Γ₁ Γ₂ Δ₁ Δ₂ (fun _ => List.mem_append) (fun _ => List.mem_append)
    hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂).interp

/-- **Lyndon Polarity Refinement (`lyndon_polarity_refinement`):**
Every predicate symbol occurring positively in `maeharaInterp π` occurs positively in `(Γ₁, Δ₁)`
(`listPosVocab Γ₁ ∪ listNegVocab Δ₁`) and positively in `(Γ₂, Δ₂)`
(`listNegVocab Γ₂ ∪ listPosVocab Δ₂`), and symmetrically for negative occurrences. -/
theorem lyndon_polarity_refinement {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula}
    (π : LKCutFree (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂))
    (hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC) (hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC)
    (hLCΔ₁ : ∀ ψ ∈ Δ₁, ψ.LC) (hLCΔ₂ : ∀ ψ ∈ Δ₂, ψ.LC) :
    let I := maeharaInterp π hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
    (∀ r ∈ I.posVocab,
      (r ∈ listPosVocab Γ₁ ∨ r ∈ listNegVocab Δ₁) ∧
      (r ∈ listNegVocab Γ₂ ∨ r ∈ listPosVocab Δ₂)) ∧
    (∀ r ∈ I.negVocab,
      (r ∈ listNegVocab Γ₁ ∨ r ∈ listPosVocab Δ₁) ∧
      (r ∈ listPosVocab Γ₂ ∨ r ∈ listNegVocab Δ₂)) := by
  let res := maeharaExtract π Γ₁ Γ₂ Δ₁ Δ₂ (fun _ => List.mem_append) (fun _ => List.mem_append)
    hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
  exact ⟨fun r hr => res.polar true r hr, fun r hr => res.polar false r hr⟩

/-- **Flagship Theorem 1 (Maehara–Craig Constructive Split-Sequent Interpolation Lemma):**
For every cut-free `LK⁻` derivation `π : LKCutFree (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)` of locally closed
formulas, `I := maeharaInterp π` satisfies:
1. `Γ₁ ⊢ Δ₁, I` is cut-free provable and semantically valid,
2. `I, Γ₂ ⊢ Δ₂` is cut-free provable and semantically valid,
3. Pure shared vocabulary: `vocab(I) ⊆ (vocab(Γ₁) ∪ vocab(Δ₁)) ∩ (vocab(Γ₂) ∪ vocab(Δ₂))`,
4. Shared free parameters: `fvars(I) ⊆ (fvars(Γ₁) ∪ fvars(Δ₁)) ∩ (fvars(Γ₂) ∪ fvars(Δ₂))`,
5. Lyndon polarity refinement (`lyndon_polarity_refinement`). -/
theorem maehara_split_interpolation {Γ₁ Γ₂ Δ₁ Δ₂ : List FOLFormula}
    (π : LKCutFree (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂))
    (hLCΓ₁ : ∀ φ ∈ Γ₁, φ.LC) (hLCΓ₂ : ∀ φ ∈ Γ₂, φ.LC)
    (hLCΔ₁ : ∀ ψ ∈ Δ₁, ψ.LC) (hLCΔ₂ : ∀ ψ ∈ Δ₂, ψ.LC) :
    let I := maeharaInterp π hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
    I.LC ∧
    Nonempty (LKCutFree Γ₁ (I :: Δ₁)) ∧
    Nonempty (LKCutFree (I :: Γ₂) Δ₂) ∧
    ValidSeq Γ₁ (I :: Δ₁) ∧
    ValidSeq (I :: Γ₂) Δ₂ ∧
    (∀ r ∈ I.vocab,
      (r ∈ listVocab Γ₁ ∨ r ∈ listVocab Δ₁) ∧
      (r ∈ listVocab Γ₂ ∨ r ∈ listVocab Δ₂)) ∧
    SharedFVars Γ₁ Γ₂ Δ₁ Δ₂ I ∧
    LyndonPolar Γ₁ Γ₂ Δ₁ Δ₂ I := by
  let res := maeharaExtract π Γ₁ Γ₂ Δ₁ Δ₂ (fun _ => List.mem_append) (fun _ => List.mem_append)
    hLCΓ₁ hLCΓ₂ hLCΔ₁ hLCΔ₂
  have hvL : ValidSeq Γ₁ (res.interp :: Δ₁) :=
    lkCutFree_sound res.proofL hLCΓ₁ (lc_cons res.lc hLCΔ₁)
  have hvR : ValidSeq (res.interp :: Γ₂) Δ₂ :=
    lkCutFree_sound res.proofR (lc_cons res.lc hLCΓ₂) hLCΔ₂
  have hvoc : ∀ r ∈ res.interp.vocab,
      (r ∈ listVocab Γ₁ ∨ r ∈ listVocab Δ₁) ∧ (r ∈ listVocab Γ₂ ∨ r ∈ listVocab Δ₂) := by
    intro r hr
    have liftVoc : ∀ {pol : Bool} {L : List FOLFormula},
        r ∈ listSignedVocab pol L → r ∈ listVocab L := by
      intro pol L h
      rcases List.mem_flatMap.mp h with ⟨χ, hχ, hrc⟩
      refine List.mem_flatMap.mpr ⟨χ, hχ, (χ.mem_vocab_iff r).mpr ?_⟩
      cases pol
      · exact Or.inr hrc
      · exact Or.inl hrc
    rcases (res.interp.mem_vocab_iff r).mp hr with hp | hn
    · rcases res.polar true r hp with ⟨s1, s2⟩
      exact ⟨s1.imp liftVoc liftVoc, s2.imp liftVoc liftVoc⟩
    · rcases res.polar false r hn with ⟨s1, s2⟩
      exact ⟨s1.imp liftVoc liftVoc, s2.imp liftVoc liftVoc⟩
  exact ⟨res.lc, ⟨res.proofL⟩, ⟨res.proofR⟩, hvL, hvR, hvoc, res.sharedFVars, res.polar⟩

/-! ## Section 4: Semantic Monotonicity & Craig–Lyndon Interpolation Theorems -/

/-- Mutual syntactic-to-semantic monotonicity for first-order formulas under relation enlargement
`I₁ r xs → I₂ r xs`: positive formulas (`negVocab = []`) are preserved upward, while negative
formulas (`posVocab = []`) are preserved downward. -/
theorem eval_signed_monotone {D : Type} {ne : Nonempty D} {I₁ I₂ : Nat → List D → Prop}
    (hsub : ∀ r xs, I₁ r xs → I₂ r xs) (env : Nat → D) (benv : List D) (φ : FOLFormula) :
    (φ.negVocab = [] → eval ⟨D, ne, I₁⟩ env benv φ → eval ⟨D, ne, I₂⟩ env benv φ) ∧
    (φ.posVocab = [] → eval ⟨D, ne, I₂⟩ env benv φ → eval ⟨D, ne, I₁⟩ env benv φ) := by
  induction φ generalizing benv with
  | atom r ts =>
      exact ⟨fun _ h => hsub r _ h,
        fun hp => by simp [FOLFormula.posVocab, FOLFormula.signedVocab] at hp⟩
  | bot => exact ⟨fun _ h => h, fun _ h => h⟩
  | neg φ ih =>
      rcases ih benv with ⟨h1, h2⟩
      exact ⟨fun hn hnot h => hnot (h2 hn h), fun hp hnot h => hnot (h1 hp h)⟩
  | and φ ψ ih1 ih2 =>
      rcases ih1 benv with ⟨a1, a2⟩; rcases ih2 benv with ⟨b1, b2⟩
      refine ⟨fun hn ⟨hφ, hψ⟩ => ?_, fun hp ⟨hφ, hψ⟩ => ?_⟩
      · simp only [FOLFormula.negVocab, FOLFormula.signedVocab, List.append_eq_nil_iff] at hn
        exact ⟨a1 hn.1 hφ, b1 hn.2 hψ⟩
      · simp only [FOLFormula.posVocab, FOLFormula.signedVocab, List.append_eq_nil_iff] at hp
        exact ⟨a2 hp.1 hφ, b2 hp.2 hψ⟩
  | or φ ψ ih1 ih2 =>
      rcases ih1 benv with ⟨a1, a2⟩; rcases ih2 benv with ⟨b1, b2⟩
      refine ⟨fun hn h => ?_, fun hp h => ?_⟩
      · simp only [FOLFormula.negVocab, FOLFormula.signedVocab, List.append_eq_nil_iff] at hn
        rcases h with hφ | hψ; exact Or.inl (a1 hn.1 hφ); exact Or.inr (b1 hn.2 hψ)
      · simp only [FOLFormula.posVocab, FOLFormula.signedVocab, List.append_eq_nil_iff] at hp
        rcases h with hφ | hψ; exact Or.inl (a2 hp.1 hφ); exact Or.inr (b2 hp.2 hψ)
  | imp φ ψ ih1 ih2 =>
      rcases ih1 benv with ⟨a1, a2⟩; rcases ih2 benv with ⟨b1, b2⟩
      refine ⟨fun hn himp hφ => ?_, fun hp himp hφ => ?_⟩
      · simp only [FOLFormula.negVocab, FOLFormula.signedVocab, Bool.not_false,
          List.append_eq_nil_iff] at hn
        exact b1 hn.2 (himp (a2 hn.1 hφ))
      · simp only [FOLFormula.posVocab, FOLFormula.signedVocab, Bool.not_true,
          List.append_eq_nil_iff] at hp
        exact b2 hp.2 (himp (a1 hp.1 hφ))
  | all φ ih =>
      exact ⟨fun hn h d => (ih (d :: benv)).1 hn (h d),
        fun hp h d => (ih (d :: benv)).2 hp (h d)⟩
  | ex φ ih =>
      exact ⟨fun hn ⟨d, hd⟩ => ⟨d, (ih (d :: benv)).1 hn hd⟩,
        fun hp ⟨d, hd⟩ => ⟨d, (ih (d :: benv)).2 hp hd⟩⟩

/-- Every syntactically positive first-order formula (`negVocab = []`) is semantically monotone
under point-wise predicate enlargement. -/
theorem eval_monotone_of_negVocab_nil {D : Type} {ne : Nonempty D} {I₁ I₂ : Nat → List D → Prop}
    (hsub : ∀ r xs, I₁ r xs → I₂ r xs) (env : Nat → D) (benv : List D) {φ : FOLFormula}
    (hpos : φ.negVocab = []) :
    eval ⟨D, ne, I₁⟩ env benv φ → eval ⟨D, ne, I₂⟩ env benv φ :=
  (eval_signed_monotone hsub env benv φ).1 hpos

/-- Mutual syntactic-to-semantic monotonicity for propositional formulas. -/
theorem propEval_signed_monotone {ρ₁ ρ₂ : Nat → Bool}
    (hle : ∀ v, ρ₁ v = true → ρ₂ v = true) (φ : PropFormula) :
    (φ.negVocab = [] → propEval ρ₁ φ = true → propEval ρ₂ φ = true) ∧
    (φ.posVocab = [] → propEval ρ₂ φ = true → propEval ρ₁ φ = true) := by
  induction φ with
  | var v =>
      exact ⟨fun _ h => hle v h,
        fun hp => by simp [PropFormula.posVocab, PropFormula.signedVocab] at hp⟩
  | bot => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | neg φ ih =>
      refine ⟨fun hn h => ?_, fun hp h => ?_⟩
      · simp only [propEval, Bool.not_eq_true'] at h ⊢
        by_contra hne
        have ht : propEval ρ₂ φ = true := Bool.eq_true_of_not_eq_false hne
        have h1 := ih.2 hn ht
        rw [h] at h1; cases h1
      · simp only [propEval, Bool.not_eq_true'] at h ⊢
        by_contra hne
        have ht : propEval ρ₁ φ = true := Bool.eq_true_of_not_eq_false hne
        have h2 := ih.1 hp ht
        rw [h] at h2; cases h2
  | and φ ψ ih1 ih2 =>
      refine ⟨fun hn h => ?_, fun hp h => ?_⟩
      · simp only [PropFormula.negVocab, PropFormula.signedVocab, List.append_eq_nil_iff] at hn
        simp only [propEval, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 hn.1 h.1, ih2.1 hn.2 h.2⟩
      · simp only [PropFormula.posVocab, PropFormula.signedVocab, List.append_eq_nil_iff] at hp
        simp only [propEval, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 hp.1 h.1, ih2.2 hp.2 h.2⟩
  | or φ ψ ih1 ih2 =>
      refine ⟨fun hn h => ?_, fun hp h => ?_⟩
      · simp only [PropFormula.negVocab, PropFormula.signedVocab, List.append_eq_nil_iff] at hn
        simp only [propEval, Bool.or_eq_true] at h ⊢
        rcases h with h1 | h2; exact Or.inl (ih1.1 hn.1 h1); exact Or.inr (ih2.1 hn.2 h2)
      · simp only [PropFormula.posVocab, PropFormula.signedVocab, List.append_eq_nil_iff] at hp
        simp only [propEval, Bool.or_eq_true] at h ⊢
        rcases h with h1 | h2; exact Or.inl (ih1.2 hp.1 h1); exact Or.inr (ih2.2 hp.2 h2)
  | imp φ ψ ih1 ih2 =>
      refine ⟨fun hn h => ?_, fun hp h => ?_⟩
      · simp only [PropFormula.negVocab, PropFormula.signedVocab, Bool.not_false,
          List.append_eq_nil_iff] at hn
        simp only [propEval, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
        by_cases hφ : propEval ρ₂ φ = true
        · rcases h with hf | ht
          · have h1 := ih1.2 hn.1 hφ; rw [hf] at h1; cases h1
          · exact Or.inr (ih2.1 hn.2 ht)
        · exact Or.inl (Bool.eq_false_iff.mpr hφ)
      · simp only [PropFormula.posVocab, PropFormula.signedVocab, Bool.not_true,
          List.append_eq_nil_iff] at hp
        simp only [propEval, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
        by_cases hφ : propEval ρ₁ φ = true
        · rcases h with hf | ht
          · have h2 := ih1.1 hp.1 hφ; rw [hf] at h2; cases h2
          · exact Or.inr (ih2.2 hp.2 ht)
        · exact Or.inl (Bool.eq_false_iff.mpr hφ)

/-- Every syntactically positive propositional formula (`negVocab = []`) is semantically monotone
under point-wise truth-assignment ordering. -/
theorem propEval_monotone_of_negVocab_nil {ρ₁ ρ₂ : Nat → Bool}
    (hle : ∀ v, ρ₁ v = true → ρ₂ v = true) {φ : PropFormula} (hpos : φ.negVocab = []) :
    propEval ρ₁ φ = true → propEval ρ₂ φ = true :=
  (propEval_signed_monotone hle φ).1 hpos

/-- **Flagship Theorem 2A — Craig's First-Order Interpolation Theorem with Lyndon Polarity
(`craig57_fol_interpolation_theorem`):**
Whenever `⊨ φ → ψ` in first-order relational logic (for locally closed formulas `φ, ψ`), there
exists a locally closed first-order interpolant `I` such that:
1. `⊨ φ → I` and `⊨ I → ψ` (both cut-free provable and semantically valid),
2. `I.vocab ⊆ φ.vocab ∩ ψ.vocab` (purely shared predicate symbols),
3. `I.posVocab ⊆ φ.posVocab ∩ ψ.posVocab` and `I.negVocab ⊆ φ.negVocab ∩ ψ.negVocab`,
4. `I.fvars ⊆ φ.fvars ∩ ψ.fvars` (purely shared free parameters). -/
theorem craig57_fol_interpolation_theorem {φ ψ : FOLFormula}
    (hLCφ : φ.LC) (hLCψ : ψ.LC)
    (hvalid : ∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] ψ) :
    ∃ I : FOLFormula,
      I.LC ∧
      Nonempty (LKCutFree [φ] [I]) ∧
      Nonempty (LKCutFree [I] [ψ]) ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] I) ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] I → eval M env [] ψ) ∧
      (∀ r ∈ I.vocab, r ∈ φ.vocab ∧ r ∈ ψ.vocab) ∧
      (∀ r ∈ I.posVocab, r ∈ φ.posVocab ∧ r ∈ ψ.posVocab) ∧
      (∀ r ∈ I.negVocab, r ∈ φ.negVocab ∧ r ∈ ψ.negVocab) ∧
      (∀ a ∈ I.fvars, a ∈ φ.fvars ∧ a ∈ ψ.fvars) := by
  have hvseq : ValidSeq ([φ] ++ []) ([] ++ [ψ]) := fun M env h =>
    ⟨ψ, List.mem_cons_self, hvalid M env (h φ List.mem_cons_self)⟩
  have hLCΓ : ∀ χ ∈ ([φ] ++ [] : List FOLFormula), χ.LC := fun χ hχ => by
    simp only [List.append_nil, List.mem_singleton] at hχ; subst hχ; exact hLCφ
  have hLCΔ : ∀ χ ∈ ([] ++ [ψ] : List FOLFormula), χ.LC := fun χ hχ => by
    simp only [List.nil_append, List.mem_singleton] at hχ; subst hχ; exact hLCψ
  rcases lkCutFree_complete hLCΓ hLCΔ hvseq with ⟨π⟩
  have hspec := maehara_split_interpolation π
    (fun χ hχ => by simp only [List.mem_singleton] at hχ; subst hχ; exact hLCφ)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun χ hχ => by simp only [List.mem_singleton] at hχ; subst hχ; exact hLCψ)
  rcases hspec with ⟨hLCI, hprL, hprR, hvL, hvR, hvoc, hfvar, hpol⟩
  refine ⟨maeharaInterp π _ _ _ _, hLCI, hprL, hprR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M env hφ
    rcases hvL M env (fun χ hχ => by
      simp only [List.mem_singleton] at hχ; subst hχ; exact hφ) with ⟨θ, hθ, hs⟩
    simp only [List.mem_singleton] at hθ; subst hθ; exact hs
  · intro M env hI
    rcases hvR M env (fun χ hχ => by
      simp only [List.mem_singleton] at hχ; subst hχ; exact hI) with ⟨θ, hθ, hs⟩
    simp only [List.mem_singleton] at hθ; subst hθ; exact hs
  · intro r hr
    rcases hvoc r hr with ⟨h1, h2⟩
    simp only [listVocab, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.not_mem_nil, or_false, false_or] at h1 h2
    exact ⟨h1, h2⟩
  · intro r hr
    rcases hpol true r hr with ⟨h1, h2⟩
    simp only [listSignedVocab, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.not_mem_nil, or_false, false_or] at h1 h2
    exact ⟨h1, h2⟩
  · intro r hr
    rcases hpol false r hr with ⟨h1, h2⟩
    simp only [listSignedVocab, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.not_mem_nil, or_false, false_or] at h1 h2
    exact ⟨h1, h2⟩
  · intro a ha
    rcases hfvar a ha with ⟨h1, h2⟩
    simp only [listFVars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.not_mem_nil, or_false, false_or] at h1 h2
    exact ⟨h1, h2⟩

/-- **First-Order Sentence Craig Interpolation:** If `φ` and `ψ` are first-order sentences with
`⊨ φ → ψ`, the Craig–Lyndon interpolant `I` is itself a first-order sentence (`I.IsSentence`). -/
theorem craig57_fol_sentence_interpolation {φ ψ : FOLFormula}
    (hSφ : φ.IsSentence) (hSψ : ψ.IsSentence)
    (hvalid : ∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] ψ) :
    ∃ I : FOLFormula,
      I.IsSentence ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] I) ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] I → eval M env [] ψ) ∧
      (∀ r ∈ I.vocab, r ∈ φ.vocab ∧ r ∈ ψ.vocab) := by
  rcases craig57_fol_interpolation_theorem hSφ.1 hSψ.1 hvalid with
    ⟨I, hLCI, _, _, h1, h2, hvoc, _, _, hfvar⟩
  have hnil : I.fvars = [] := by
    cases h : I.fvars with
    | nil => rfl
    | cons a _ =>
        have ha := (hfvar a (by rw [h]; exact List.mem_cons_self)).1
        rw [hSφ.2] at ha; cases ha
  exact ⟨I, ⟨hLCI, hnil⟩, h1, h2, hvoc⟩

/-- **Flagship Theorem 2B — Lyndon Monotone First-Order Interpolation
(`craig57_lyndon_monotone_interpolation`):**
If `⊨ φ → ψ` and no shared predicate occurs negatively in `φ` (or no shared predicate occurs
negatively in `ψ`), then there exists a **syntactically positive** (`I.negVocab = []`) and
**semantically monotone** first-order interpolant `I` over `vocab(φ) ∩ vocab(ψ)`. -/
theorem craig57_lyndon_monotone_interpolation {φ ψ : FOLFormula}
    (hLCφ : φ.LC) (hLCψ : ψ.LC)
    (hpos_shared : ∀ r, r ∈ φ.negVocab → r ∉ ψ.negVocab)
    (hvalid : ∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] ψ) :
    ∃ I : FOLFormula,
      I.LC ∧
      I.negVocab = [] ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] I) ∧
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] I → eval M env [] ψ) ∧
      (∀ r ∈ I.vocab, r ∈ φ.vocab ∧ r ∈ ψ.vocab) ∧
      (∀ {D : Type} {ne : Nonempty D} {I₁ I₂ : Nat → List D → Prop},
        (∀ r xs, I₁ r xs → I₂ r xs) → ∀ (env : Nat → D),
          eval ⟨D, ne, I₁⟩ env [] I → eval ⟨D, ne, I₂⟩ env [] I) := by
  rcases craig57_fol_interpolation_theorem hLCφ hLCψ hvalid with
    ⟨I, hLCI, _, _, h1, h2, hvoc, _, hneg, _⟩
  have hneg_nil : I.negVocab = [] := by
    cases h : I.negVocab with
    | nil => rfl
    | cons r _ =>
        have hr := hneg r (by rw [h]; exact List.mem_cons_self)
        exact False.elim (hpos_shared r hr.1 hr.2)
  exact ⟨I, hLCI, hneg_nil, h1, h2, hvoc,
    fun hsub env => eval_monotone_of_negVocab_nil hsub env [] hneg_nil⟩

/-- **Propositional Lyndon Monotone Interpolation (`craig57_prop_lyndon_monotone_interpolation`):**
Whenever `⊨ φ → ψ` propositionally and no shared variable occurs negatively in both `φ` and `ψ`,
`propCraigInterp φ ψ` yields a syntactically positive (`I.negVocab = []`) and semantically monotone
propositional interpolant over `vocab(φ) ∩ vocab(ψ)`. -/
theorem craig57_prop_lyndon_monotone_interpolation {φ ψ : PropFormula}
    (hpos_shared : ∀ v, v ∈ φ.negVocab → v ∉ ψ.negVocab)
    (himp : ∀ ρ : Nat → Bool, propEval ρ φ = true → propEval ρ ψ = true) :
    ∃ I : PropFormula,
      propCraigInterp φ ψ = some I ∧
      I.negVocab = [] ∧
      (∀ ρ, propEval ρ φ = true → propEval ρ I = true) ∧
      (∀ ρ, propEval ρ I = true → propEval ρ ψ = true) ∧
      (∀ v ∈ I.vocab, v ∈ φ.vocab ∧ v ∈ ψ.vocab) ∧
      (∀ ρ₁ ρ₂ : Nat → Bool, (∀ v, ρ₁ v = true → ρ₂ v = true) →
        propEval ρ₁ I = true → propEval ρ₂ I = true) := by
  rcases propCraigInterp_spec himp with ⟨I, hEq, h1, h2, _, hneg, hvoc⟩
  have hneg_nil : I.negVocab = [] := by
    cases h : I.negVocab with
    | nil => rfl
    | cons v _ =>
        have hv := hneg v (by rw [h]; exact List.mem_cons_self)
        exact False.elim (hpos_shared v hv.1 hv.2)
  exact ⟨I, hEq, hneg_nil, h1, h2, hvoc,
    fun ρ₁ ρ₂ hle => propEval_monotone_of_negVocab_nil hle hneg_nil⟩

end PNP.Craig57MaeharaInterpolationCore
