/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice.Order

/-!
# Propositional Modal μ-Calculus: Positive Normal Form Syntax, Knaster–Tarski Semantics, and Finite Decider

This module formalizes the foundational syntax, denotational semantics, and finite-state Kleene
model checker for the propositional modal `μ`-calculus (`L_μ`), introduced by Dexter Kozen,
*"Results on the propositional μ-calculus"*, *Theoretical Computer Science* 27(3):333–354
(December 1983, `doi:10.1016/0304-3975(82)90125-6`).

## Context and Prior Art

The propositional modal `μ`-calculus unifies Hennessy–Milner logic, `CTL`, and `PDL` by extending
multi-modal logic with least (`μX. φ`) and greatest (`νX. φ`) fixed-point operators. Subsequent
landmarks include Emerson and Jutla's (1991) parity-game characterization, Walukiewicz's
(1995/2000) completeness proof for Kozen's axiom system, and Bradfield and Stirling's (2007)
handbook survey (*Modal Mu-Calculi*). Modal `μ`-calculus semantics and model checking have also
been formalized in Coq, Isabelle/HOL, and Lean; this development provides a self-contained Lean 4
library integrated with the repository's logic and complexity modules.

## Main Definitions and Results

1. **Positive Normal Form Syntax (`MuForm AP Act`)**: constants `tt`/`ff`, atomic literals
   `atom`/`negAtom`, fixpoint variables `fvar`, conjunction/disjunction, multi-modal `dia`/`box`,
   and fixpoints `mu`/`nu`, together with De Morgan negation duality (`MuForm.dual`,
   `dual_dual`), free variables (`freeVars`), capture-avoiding substitution (`CaptureAvoiding`,
   `subst`), and fresh-variable generation (`freshVar`).
2. **Multi-Modal Kripke / LTS Semantics (`MuLTS S AP Act`, `muDenote`)**: monotone semantic
   functional `muDenoteHom` interpreting `μ` as `OrderHom.lfp` and `ν` as `OrderHom.gfp`,
   yielding `muDenote_monotone`, free-variable coincidence (`muDenote_congr_freeVars`), exact
   De Morgan complementation (`kozen83_dual_complement`), substitution (`muDenote_subst`),
   fixpoint unfolding (`kozen83_mu_unfold`, `kozen83_nu_unfold`), and Kozen's Park induction and
   coinduction rules (`kozen83_mu_park_induction`, `kozen83_nu_park_coinduction`).
3. **Executable Finite-State Kleene Model Checker (`FinMuLTS`, `muEvalFin`, `decideMuSat`)**:
   proves that on any `Fin n` transition system, every monotone set transformer stabilizes in at
   most `n` Kleene iterations (`lfp_eq_iterate_empty_fin`, `gfp_eq_iterate_univ_fin`), giving a
   computable, sound, and complete finite-state decider (`decideMuSat_iff`).
-/

namespace PNP.Kozen83MuCalcSyntaxKripkeCore

/-! ## Section 1: Positive Normal Form Modal μ-Calculus Syntax -/

/-- Formulas of the propositional modal `μ`-calculus (`L_μ`) in Positive Normal Form (PNF),
parameterized by atomic propositions `AP` and transition actions `Act`. Fixpoint variables are
represented by natural numbers `X : Nat` and occur only positively, guaranteeing monotonicity. -/
inductive MuForm (AP Act : Type) : Type where
  -- Logical truth `⊤`.
  | tt : MuForm AP Act
  -- Logical falsehood `⊥`.
  | ff : MuForm AP Act
  -- Positive atomic proposition `p`.
  | atom : AP → MuForm AP Act
  -- Negated atomic proposition `¬p`.
  | negAtom : AP → MuForm AP Act
  -- Fixpoint variable `X` (always positive).
  | fvar : Nat → MuForm AP Act
  -- Conjunction `φ ∧ ψ`.
  | and : MuForm AP Act → MuForm AP Act → MuForm AP Act
  -- Disjunction `φ ∨ ψ`.
  | or : MuForm AP Act → MuForm AP Act → MuForm AP Act
  -- Existential modality `⟨a⟩φ`.
  | dia : Act → MuForm AP Act → MuForm AP Act
  -- Universal modality `[a]φ`.
  | box : Act → MuForm AP Act → MuForm AP Act
  -- Least fixed point `μX. φ`.
  | mu : Nat → MuForm AP Act → MuForm AP Act
  -- Greatest fixed point `νX. φ`.
  | nu : Nat → MuForm AP Act → MuForm AP Act
  deriving DecidableEq, Repr

namespace MuForm

variable {AP Act : Type}

/-- Syntactic De Morgan negation dual in Positive Normal Form, flipping `⊤ ↔ ⊥`, `p ↔ ¬p`,
`∧ ↔ ∨`, `⟨a⟩ ↔ [a]`, and `μX ↔ νX` while leaving fixpoint variable names invariant. -/
def dual : MuForm AP Act → MuForm AP Act
  | tt => ff
  | ff => tt
  | atom p => negAtom p
  | negAtom p => atom p
  | fvar X => fvar X
  | and φ ψ => or φ.dual ψ.dual
  | or φ ψ => and φ.dual ψ.dual
  | dia a φ => box a φ.dual
  | box a φ => dia a φ.dual
  | mu X φ => nu X φ.dual
  | nu X φ => mu X φ.dual

/-- De Morgan negation dual is an involution: `φ.dual.dual = φ`. -/
@[simp] theorem dual_dual : ∀ (φ : MuForm AP Act), φ.dual.dual = φ
  | tt => rfl
  | ff => rfl
  | atom _ => rfl
  | negAtom _ => rfl
  | fvar _ => rfl
  | and φ ψ => by simp [dual, dual_dual φ, dual_dual ψ]
  | or φ ψ => by simp [dual, dual_dual φ, dual_dual ψ]
  | dia _ φ => by simp [dual, dual_dual φ]
  | box _ φ => by simp [dual, dual_dual φ]
  | mu _ φ => by simp [dual, dual_dual φ]
  | nu _ φ => by simp [dual, dual_dual φ]

/-- Material implication `φ → ψ` encoded in PNF as `φ.dual ∨ ψ`. -/
def imp (φ ψ : MuForm AP Act) : MuForm AP Act := or φ.dual ψ

/-- Syntactic AST node count of a modal `μ`-calculus formula. -/
def size : MuForm AP Act → Nat
  | tt => 1
  | ff => 1
  | atom _ => 1
  | negAtom _ => 1
  | fvar _ => 1
  | and φ ψ => 1 + φ.size + ψ.size
  | or φ ψ => 1 + φ.size + ψ.size
  | dia _ φ => 1 + φ.size
  | box _ φ => 1 + φ.size
  | mu _ φ => 1 + φ.size
  | nu _ φ => 1 + φ.size

/-- Every formula has strictly positive syntactic size. -/
theorem size_pos : ∀ (φ : MuForm AP Act), 0 < φ.size
  | tt | ff | atom _ | negAtom _ | fvar _ => Nat.zero_lt_one
  | and _ _ | or _ _ | dia _ _ | box _ _ | mu _ _ | nu _ _ => by simp [size]; omega

/-- De Morgan dualization preserves syntactic size. -/
@[simp] theorem size_dual : ∀ (φ : MuForm AP Act), φ.dual.size = φ.size
  | tt | ff | atom _ | negAtom _ | fvar _ => rfl
  | and φ ψ => by simp [dual, size, size_dual φ, size_dual ψ]
  | or φ ψ => by simp [dual, size, size_dual φ, size_dual ψ]
  | dia _ φ => by simp [dual, size, size_dual φ]
  | box _ φ => by simp [dual, size, size_dual φ]
  | mu _ φ => by simp [dual, size, size_dual φ]
  | nu _ φ => by simp [dual, size, size_dual φ]

/-- Finite set of free fixpoint variables occurring in a formula. -/
def freeVars : MuForm AP Act → Finset Nat
  | tt => ∅
  | ff => ∅
  | atom _ => ∅
  | negAtom _ => ∅
  | fvar X => {X}
  | and φ ψ => φ.freeVars ∪ ψ.freeVars
  | or φ ψ => φ.freeVars ∪ ψ.freeVars
  | dia _ φ => φ.freeVars
  | box _ φ => φ.freeVars
  | mu X φ => φ.freeVars.erase X
  | nu X φ => φ.freeVars.erase X

/-- A formula is closed if it has no free fixpoint variables. -/
def IsClosed (φ : MuForm AP Act) : Prop := φ.freeVars = ∅

/-- Dualization preserves the set of free fixpoint variables. -/
@[simp] theorem freeVars_dual : ∀ (φ : MuForm AP Act), φ.dual.freeVars = φ.freeVars
  | tt | ff | atom _ | negAtom _ | fvar _ => rfl
  | and φ ψ => by simp [dual, freeVars, freeVars_dual φ, freeVars_dual ψ]
  | or φ ψ => by simp [dual, freeVars, freeVars_dual φ, freeVars_dual ψ]
  | dia _ φ => by simp [dual, freeVars, freeVars_dual φ]
  | box _ φ => by simp [dual, freeVars, freeVars_dual φ]
  | mu _ φ => by simp [dual, freeVars, freeVars_dual φ]
  | nu _ φ => by simp [dual, freeVars, freeVars_dual φ]

/-- Closedness is preserved under De Morgan dualization. -/
theorem isClosed_dual {φ : MuForm AP Act} : φ.dual.IsClosed ↔ φ.IsClosed := by
  simp [IsClosed]

/-- Strict upper bound strictly larger than every free or bound variable occurring in `φ`. -/
def freshVar : MuForm AP Act → Nat
  | tt => 0
  | ff => 0
  | atom _ => 0
  | negAtom _ => 0
  | fvar X => X + 1
  | and φ ψ => max φ.freshVar ψ.freshVar
  | or φ ψ => max φ.freshVar ψ.freshVar
  | dia _ φ => φ.freshVar
  | box _ φ => φ.freshVar
  | mu X φ => max (X + 1) φ.freshVar
  | nu X φ => max (X + 1) φ.freshVar

/-- Every free variable of `φ` is strictly smaller than `φ.freshVar`. -/
theorem lt_freshVar_of_mem_freeVars (φ : MuForm AP Act) :
    ∀ {X : Nat}, X ∈ φ.freeVars → X < φ.freshVar := by
  induction φ with
  | tt | ff | atom _ | negAtom _ =>
      intro X h; simp [freeVars] at h
  | fvar Y =>
      intro X h
      simp only [freeVars, Finset.mem_singleton] at h
      subst h; exact Nat.lt_succ_self X
  | and φ ψ ih₁ ih₂ =>
      intro X h
      simp only [freeVars, Finset.mem_union] at h
      rcases h with h | h
      · exact lt_of_lt_of_le (ih₁ h) (Nat.le_max_left _ _)
      · exact lt_of_lt_of_le (ih₂ h) (Nat.le_max_right _ _)
  | or φ ψ ih₁ ih₂ =>
      intro X h
      simp only [freeVars, Finset.mem_union] at h
      rcases h with h | h
      · exact lt_of_lt_of_le (ih₁ h) (Nat.le_max_left _ _)
      · exact lt_of_lt_of_le (ih₂ h) (Nat.le_max_right _ _)
  | dia _ φ ih =>
      intro X h; exact ih h
  | box _ φ ih =>
      intro X h; exact ih h
  | mu Y φ ih =>
      intro X h
      simp only [freeVars, Finset.mem_erase] at h
      exact lt_of_lt_of_le (ih h.2) (Nat.le_max_right _ _)
  | nu Y φ ih =>
      intro X h
      simp only [freeVars, Finset.mem_erase] at h
      exact lt_of_lt_of_le (ih h.2) (Nat.le_max_right _ _)

/-- `φ.freshVar` (and any variable `Y ≥ φ.freshVar`) is not free in `φ`. -/
theorem not_mem_freeVars_of_freshVar_le {φ : MuForm AP Act} {Y : Nat}
    (h : φ.freshVar ≤ Y) : Y ∉ φ.freeVars :=
  fun hmem => Nat.not_lt.mpr h (lt_freshVar_of_mem_freeVars φ hmem)

/-- Substitution `subst φ X ψ` replaces every free occurrence of `fvar X` in `φ` by `ψ`. -/
def subst (φ : MuForm AP Act) (X : Nat) (ψ : MuForm AP Act) : MuForm AP Act :=
  match φ with
  | tt => tt
  | ff => ff
  | atom p => atom p
  | negAtom p => negAtom p
  | fvar Y => if Y = X then ψ else fvar Y
  | and φ₁ φ₂ => and (φ₁.subst X ψ) (φ₂.subst X ψ)
  | or φ₁ φ₂ => or (φ₁.subst X ψ) (φ₂.subst X ψ)
  | dia a φ₁ => dia a (φ₁.subst X ψ)
  | box a φ₁ => box a (φ₁.subst X ψ)
  | mu Y φ₁ => if Y = X then mu Y φ₁ else mu Y (φ₁.subst X ψ)
  | nu Y φ₁ => if Y = X then nu Y φ₁ else nu Y (φ₁.subst X ψ)

/-- Substituting for a variable not free in `φ` leaves `φ` unchanged. -/
theorem subst_of_not_mem_freeVars (φ : MuForm AP Act) {X : Nat} {ψ : MuForm AP Act} :
    X ∉ φ.freeVars → φ.subst X ψ = φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ => intro _; rfl
  | fvar Y =>
      intro h
      simp only [freeVars, Finset.mem_singleton] at h
      simp [subst, Ne.symm h]
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro h
      simp only [freeVars, Finset.mem_union, not_or] at h
      simp [subst, ih₁ h.1, ih₂ h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro h
      simp only [freeVars, Finset.mem_union, not_or] at h
      simp [subst, ih₁ h.1, ih₂ h.2]
  | dia _ φ₁ ih =>
      intro h; simp only [subst]; rw [ih h]
  | box _ φ₁ ih =>
      intro h; simp only [subst]; rw [ih h]
  | mu Y φ₁ ih =>
      intro h
      simp only [subst]
      by_cases hYX : Y = X
      · simp [hYX]
      · simp only [hYX, ↓reduceIte]
        have hnot : X ∉ φ₁.freeVars := by
          intro hm; exact h (Finset.mem_erase.mpr ⟨Ne.symm hYX, hm⟩)
        rw [ih hnot]
  | nu Y φ₁ ih =>
      intro h
      simp only [subst]
      by_cases hYX : Y = X
      · simp [hYX]
      · simp only [hYX, ↓reduceIte]
        have hnot : X ∉ φ₁.freeVars := by
          intro hm; exact h (Finset.mem_erase.mpr ⟨Ne.symm hYX, hm⟩)
        rw [ih hnot]

/-- Dualization commutes with substitution: `(φ.subst X ψ).dual = φ.dual.subst X ψ.dual`. -/
theorem dual_subst : ∀ (φ : MuForm AP Act) (X : Nat) (ψ : MuForm AP Act),
    (φ.subst X ψ).dual = φ.dual.subst X ψ.dual
  | tt, _, _ | ff, _, _ | atom _, _, _ | negAtom _, _, _ => rfl
  | fvar Y, X, ψ => by
      simp only [subst, dual]
      split_ifs <;> rfl
  | and φ₁ φ₂, X, ψ => by simp [subst, dual, dual_subst φ₁, dual_subst φ₂]
  | or φ₁ φ₂, X, ψ => by simp [subst, dual, dual_subst φ₁, dual_subst φ₂]
  | dia _ φ₁, X, ψ => by simp [subst, dual, dual_subst φ₁]
  | box _ φ₁, X, ψ => by simp [subst, dual, dual_subst φ₁]
  | mu Y φ₁, X, ψ => by
      simp only [subst, dual]
      split_ifs <;> simp [dual, dual_subst φ₁]
  | nu Y φ₁, X, ψ => by
      simp only [subst, dual]
      split_ifs <;> simp [dual, dual_subst φ₁]

/-- `CaptureAvoiding φ X ψ` asserts that no binder `μY` or `νY` enclosing a free occurrence of `X`
in `φ` captures a free variable of `ψ`. Always holds automatically when `ψ` is closed. -/
def CaptureAvoiding : MuForm AP Act → Nat → MuForm AP Act → Prop
  | tt, _, _ => True
  | ff, _, _ => True
  | atom _, _, _ => True
  | negAtom _, _, _ => True
  | fvar _, _, _ => True
  | and φ₁ φ₂, X, ψ => CaptureAvoiding φ₁ X ψ ∧ CaptureAvoiding φ₂ X ψ
  | or φ₁ φ₂, X, ψ => CaptureAvoiding φ₁ X ψ ∧ CaptureAvoiding φ₂ X ψ
  | dia _ φ₁, X, ψ => CaptureAvoiding φ₁ X ψ
  | box _ φ₁, X, ψ => CaptureAvoiding φ₁ X ψ
  | mu Y φ₁, X, ψ => Y = X ∨ X ∉ φ₁.freeVars ∨ (Y ∉ ψ.freeVars ∧ CaptureAvoiding φ₁ X ψ)
  | nu Y φ₁, X, ψ => Y = X ∨ X ∉ φ₁.freeVars ∨ (Y ∉ ψ.freeVars ∧ CaptureAvoiding φ₁ X ψ)

/-- Substituting any closed formula `ψ` into any formula `φ` is always capture-avoiding. -/
theorem captureAvoiding_of_closed (φ : MuForm AP Act) (X : Nat) {ψ : MuForm AP Act}
    (h : ψ.IsClosed) : CaptureAvoiding φ X ψ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | dia _ _ ih => exact ih
  | box _ _ ih => exact ih
  | mu Y _ ih => exact Or.inr (Or.inr ⟨by rw [h]; exact Finset.notMem_empty Y, ih⟩)
  | nu Y _ ih => exact Or.inr (Or.inr ⟨by rw [h]; exact Finset.notMem_empty Y, ih⟩)

/-- Dualization preserves capture-avoidance. -/
theorem captureAvoiding_dual (φ : MuForm AP Act) (X : Nat) (ψ : MuForm AP Act) :
    CaptureAvoiding φ X ψ ↔ CaptureAvoiding φ.dual X ψ.dual := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | fvar _ => exact Iff.rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | dia _ _ ih => exact ih
  | box _ _ ih => exact ih
  | mu _ _ ih =>
      simp only [dual, CaptureAvoiding, freeVars_dual]
      exact or_congr_right (or_congr_right (and_congr_right fun _ => ih))
  | nu _ _ ih =>
      simp only [dual, CaptureAvoiding, freeVars_dual]
      exact or_congr_right (or_congr_right (and_congr_right fun _ => ih))

end MuForm

/-! ## Section 2: Multi-Modal Kripke / LTS Semantics and Knaster–Tarski Fixed Points -/

/-- A multi-modal Labeled Transition System (Kripke structure) with state space `S`, atomic
propositions `AP`, and action labels `Act`. -/
structure MuLTS (S AP Act : Type) where
  -- Valuation assigning to each atomic proposition the set of states where it holds.
  val : AP → Set S
  -- Action-labeled transition relation `t ∈ M.step a s` representing `s —a→ t`.
  step : Act → S → Set S

/-- Update a fixpoint variable environment `ρ : Nat → Set S` at variable `X` with set `A`. -/
def updateEnv {S : Type} (ρ : Nat → Set S) (X : Nat) (A : Set S) : Nat → Set S :=
  fun Y => if Y = X then A else ρ Y

/-- Pointwise complement of a fixpoint variable environment: `(complEnv ρ) X = (ρ X)ᶜ`. -/
def complEnv {S : Type} (ρ : Nat → Set S) : Nat → Set S :=
  fun X => (ρ X)ᶜ

/-- `updateEnv` is monotone in both the environment `ρ` and the substituted set `A`. -/
theorem updateEnv_mono {S : Type} {ρ₁ ρ₂ : Nat → Set S} {X : Nat} {A₁ A₂ : Set S}
    (hρ : ρ₁ ≤ ρ₂) (hA : A₁ ⊆ A₂) : updateEnv ρ₁ X A₁ ≤ updateEnv ρ₂ X A₂ := by
  intro Y
  unfold updateEnv
  split_ifs
  · exact hA
  · exact hρ Y

/-- Updating `complEnv ρ` at `X` with `Aᶜ` equals `complEnv (updateEnv ρ X A)`. -/
theorem updateEnv_complEnv {S : Type} (ρ : Nat → Set S) (X : Nat) (A : Set S) :
    updateEnv (complEnv ρ) X Aᶜ = complEnv (updateEnv ρ X A) := by
  funext Y
  by_cases h : Y = X <;> simp [updateEnv, complEnv, h]

/-- Complementing an environment twice restores it. -/
@[simp] theorem complEnv_complEnv {S : Type} (ρ : Nat → Set S) : complEnv (complEnv ρ) = ρ := by
  funext X
  simp [complEnv]

/-- Updating the same variable twice keeps the latest binding. -/
theorem updateEnv_same {S : Type} (ρ : Nat → Set S) (X : Nat) (A B : Set S) :
    updateEnv (updateEnv ρ X A) X B = updateEnv ρ X B := by
  funext Y
  unfold updateEnv
  split_ifs <;> rfl

/-- Updating two distinct variables commutes. -/
theorem updateEnv_comm {S : Type} (ρ : Nat → Set S) {X Y : Nat} (hXY : X ≠ Y) (A B : Set S) :
    updateEnv (updateEnv ρ X A) Y B = updateEnv (updateEnv ρ Y B) X A := by
  funext Z
  unfold updateEnv
  by_cases hZY : Z = Y
  · subst hZY; simp [Ne.symm hXY]
  · by_cases hZX : Z = X
    · subst hZX; simp [hXY]
    · simp [hZY, hZX]

/-- Pre-image existential modality operator `⟨a⟩A = {s | ∃ t ∈ M.step a s, t ∈ A}`. -/
def diaOp {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) (A : Set S) : Set S :=
  {s | ∃ t ∈ M.step a s, t ∈ A}

/-- Pre-image universal modality operator `[a]A = {s | ∀ t ∈ M.step a s, t ∈ A}`. -/
def boxOp {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) (A : Set S) : Set S :=
  {s | ∀ t ∈ M.step a s, t ∈ A}

/-- Monotonicity of `diaOp`. -/
theorem diaOp_mono {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) {A B : Set S}
    (h : A ⊆ B) : diaOp M a A ⊆ diaOp M a B :=
  fun _ ⟨t, ht, hA⟩ => ⟨t, ht, h hA⟩

/-- Monotonicity of `boxOp`. -/
theorem boxOp_mono {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) {A B : Set S}
    (h : A ⊆ B) : boxOp M a A ⊆ boxOp M a B :=
  fun _ hall t ht => h (hall t ht)

/-- Complementation duality between `[a]` and `⟨a⟩`. -/
theorem boxOp_compl {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) (A : Set S) :
    boxOp M a Aᶜ = (diaOp M a A)ᶜ := by
  ext s
  simp [boxOp, diaOp]

/-- Complementation duality between `⟨a⟩` and `[a]`. -/
theorem diaOp_compl {S AP Act : Type} (M : MuLTS S AP Act) (a : Act) (A : Set S) :
    diaOp M a Aᶜ = (boxOp M a A)ᶜ := by
  ext s
  simp [boxOp, diaOp]

/-- The bundled monotone denotation function `muDenoteHom M φ : (Nat → Set S) →o Set S`,
interpreting `μ` via `OrderHom.lfp` and `ν` via `OrderHom.gfp` on the complete lattice `Set S`. -/
def muDenoteHom {S AP Act : Type} (M : MuLTS S AP Act) :
    MuForm AP Act → ((Nat → Set S) →o Set S)
  | .tt => OrderHom.const _ Set.univ
  | .ff => OrderHom.const _ ∅
  | .atom p => OrderHom.const _ (M.val p)
  | .negAtom p => OrderHom.const _ (M.val p)ᶜ
  | .fvar X => ⟨fun ρ => ρ X, fun _ _ h => h X⟩
  | .and φ ψ =>
      let f := muDenoteHom M φ
      let g := muDenoteHom M ψ
      ⟨fun ρ => f ρ ∩ g ρ, fun _ _ h => Set.inter_subset_inter (f.monotone h) (g.monotone h)⟩
  | .or φ ψ =>
      let f := muDenoteHom M φ
      let g := muDenoteHom M ψ
      ⟨fun ρ => f ρ ∪ g ρ, fun _ _ h => Set.union_subset_union (f.monotone h) (g.monotone h)⟩
  | .dia a φ =>
      let f := muDenoteHom M φ
      ⟨fun ρ => diaOp M a (f ρ), fun _ _ h => diaOp_mono M a (f.monotone h)⟩
  | .box a φ =>
      let f := muDenoteHom M φ
      ⟨fun ρ => boxOp M a (f ρ), fun _ _ h => boxOp_mono M a (f.monotone h)⟩
  | .mu X φ =>
      let f := muDenoteHom M φ
      let stepHom (ρ : Nat → Set S) : Set S →o Set S :=
        ⟨fun A => f (updateEnv ρ X A),
          fun _ _ hA => f.monotone (updateEnv_mono le_rfl hA)⟩
      ⟨fun ρ => (stepHom ρ).lfp,
        fun _ _ hρ => OrderHom.lfp.monotone fun _ => f.monotone (updateEnv_mono hρ le_rfl)⟩
  | .nu X φ =>
      let f := muDenoteHom M φ
      let stepHom (ρ : Nat → Set S) : Set S →o Set S :=
        ⟨fun A => f (updateEnv ρ X A),
          fun _ _ hA => f.monotone (updateEnv_mono le_rfl hA)⟩
      ⟨fun ρ => (stepHom ρ).gfp,
        fun _ _ hρ => OrderHom.gfp.monotone fun _ => f.monotone (updateEnv_mono hρ le_rfl)⟩

/-- Denotational Knaster–Tarski semantics `⟦φ⟧^M_ρ : Set S` of a modal `μ`-calculus formula. -/
def muDenote {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (φ : MuForm AP Act) :
    Set S :=
  muDenoteHom M φ ρ

/-- Single-variable monotone set transformer `A ↦ ⟦φ⟧^M_{ρ[X ↦ A]}` used by `μX. φ` and `νX. φ`. -/
def muStepHom {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (X : Nat)
    (φ : MuForm AP Act) : Set S →o Set S :=
  ⟨fun A => muDenote M (updateEnv ρ X A) φ,
    fun _ _ hA => (muDenoteHom M φ).monotone (updateEnv_mono le_rfl hA)⟩

/-- `muDenote` is monotone in the fixpoint variable environment `ρ`. -/
theorem muDenote_monotone {S AP Act : Type} (M : MuLTS S AP Act) (φ : MuForm AP Act) :
    Monotone (fun ρ => muDenote M ρ φ) :=
  (muDenoteHom M φ).monotone

/-- `muDenote` is monotone in any single fixpoint variable `X`. -/
theorem muDenote_monotone_var {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) :
    Monotone (fun A => muDenote M (updateEnv ρ X A) φ) :=
  (muStepHom M ρ X φ).monotone

/-- Unfolding simp equations for `muDenote`: logical truth `⊤`. -/
@[simp] theorem muDenote_tt {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) :
    muDenote M ρ .tt = Set.univ := rfl

/-- Denotation of `⊥`. -/
@[simp] theorem muDenote_ff {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) :
    muDenote M ρ .ff = ∅ := rfl

/-- Denotation of a positive atomic proposition `atom p`. -/
@[simp] theorem muDenote_atom {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (p : AP) :
    muDenote M ρ (.atom p) = M.val p := rfl

/-- Denotation of a negated atomic proposition `negAtom p`. -/
@[simp] theorem muDenote_negAtom {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (p : AP) : muDenote M ρ (.negAtom p) = (M.val p)ᶜ := rfl

/-- Denotation of a fixpoint variable `fvar X`. -/
@[simp] theorem muDenote_fvar {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (X : Nat) :
    muDenote M ρ (.fvar X) = ρ X := rfl

/-- Denotation of conjunction `φ ∧ ψ`. -/
@[simp] theorem muDenote_and {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (φ ψ : MuForm AP Act) : muDenote M ρ (.and φ ψ) = muDenote M ρ φ ∩ muDenote M ρ ψ := rfl

/-- Denotation of disjunction `φ ∨ ψ`. -/
@[simp] theorem muDenote_or {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (φ ψ : MuForm AP Act) : muDenote M ρ (.or φ ψ) = muDenote M ρ φ ∪ muDenote M ρ ψ := rfl

/-- Denotation of existential modality `⟨a⟩φ`. -/
@[simp] theorem muDenote_dia {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (a : Act) (φ : MuForm AP Act) :
    muDenote M ρ (.dia a φ) = diaOp M a (muDenote M ρ φ) := rfl

/-- Denotation of universal modality `[a]φ`. -/
@[simp] theorem muDenote_box {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (a : Act) (φ : MuForm AP Act) :
    muDenote M ρ (.box a φ) = boxOp M a (muDenote M ρ φ) := rfl

/-- Denotation of least fixed point `μX. φ` as `OrderHom.lfp`. -/
@[simp] theorem muDenote_mu {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) :
    muDenote M ρ (.mu X φ) = (muStepHom M ρ X φ).lfp := rfl

/-- Denotation of greatest fixed point `νX. φ` as `OrderHom.gfp`. -/
@[simp] theorem muDenote_nu {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) :
    muDenote M ρ (.nu X φ) = (muStepHom M ρ X φ).gfp := rfl

/-! ## Section 3: Coincidence, Dual-Negation Complementation, Substitution, and Park Rules -/

/-- Free-variable coincidence: `muDenote M ρ φ` depends only on the values of `ρ` on
`φ.freeVars`. -/
theorem muDenote_congr_freeVars {S AP Act : Type} (M : MuLTS S AP Act) (φ : MuForm AP Act) :
    ∀ {ρ₁ ρ₂ : Nat → Set S},
      (∀ X ∈ φ.freeVars, ρ₁ X = ρ₂ X) → muDenote M ρ₁ φ = muDenote M ρ₂ φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ => intro _ _ _; rfl
  | fvar X => intro _ _ h; exact h X (Finset.mem_singleton_self X)
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_and]
      rw [ih₁ (fun X hX => h X (Finset.mem_union_left _ hX)),
          ih₂ (fun X hX => h X (Finset.mem_union_right _ hX))]
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_or]
      rw [ih₁ (fun X hX => h X (Finset.mem_union_left _ hX)),
          ih₂ (fun X hX => h X (Finset.mem_union_right _ hX))]
  | dia _ φ₁ ih =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_dia]
      rw [ih h]
  | box _ φ₁ ih =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_box]
      rw [ih h]
  | mu Y φ₁ ih =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_mu]
      have hstep : muStepHom M ρ₁ Y φ₁ = muStepHom M ρ₂ Y φ₁ := by
        ext A s
        have heq : muDenote M (updateEnv ρ₁ Y A) φ₁ = muDenote M (updateEnv ρ₂ Y A) φ₁ := by
          apply ih
          intro X hX
          by_cases hXY : X = Y
          · subst hXY; simp [updateEnv]
          · simp only [updateEnv, hXY, ↓reduceIte]
            exact h X (Finset.mem_erase.mpr ⟨hXY, hX⟩)
        exact iff_of_eq (congrArg (s ∈ ·) heq)
      rw [hstep]
  | nu Y φ₁ ih =>
      intro ρ₁ ρ₂ h
      simp only [muDenote_nu]
      have hstep : muStepHom M ρ₁ Y φ₁ = muStepHom M ρ₂ Y φ₁ := by
        ext A s
        have heq : muDenote M (updateEnv ρ₁ Y A) φ₁ = muDenote M (updateEnv ρ₂ Y A) φ₁ := by
          apply ih
          intro X hX
          by_cases hXY : X = Y
          · subst hXY; simp [updateEnv]
          · simp only [updateEnv, hXY, ↓reduceIte]
            exact h X (Finset.mem_erase.mpr ⟨hXY, hX⟩)
        exact iff_of_eq (congrArg (s ∈ ·) heq)
      rw [hstep]

/-- Closed formulas have environment-independent denotations. -/
theorem muDenote_closed {S AP Act : Type} (M : MuLTS S AP Act) {φ : MuForm AP Act}
    (hclosed : φ.IsClosed) (ρ₁ ρ₂ : Nat → Set S) :
    muDenote M ρ₁ φ = muDenote M ρ₂ φ :=
  muDenote_congr_freeVars M φ (fun X hX => by rw [hclosed] at hX; simp at hX)

/-- Updating a variable not free in `φ` does not change `muDenote M ρ φ`. -/
theorem muDenote_updateEnv_of_not_mem {S AP Act : Type} (M : MuLTS S AP Act)
    (ρ : Nat → Set S) {X : Nat} {φ : MuForm AP Act} (hX : X ∉ φ.freeVars) (A : Set S) :
    muDenote M (updateEnv ρ X A) φ = muDenote M ρ φ := by
  apply muDenote_congr_freeVars M φ
  intro Y hY
  have hYX : Y ≠ X := fun h => hX (h ▸ hY)
  simp [updateEnv, hYX]

/-- De Morgan fixed-point duality on `Set S`: if `g A = (f Aᶜ)ᶜ`, then `g.gfp = f.lfpᶜ`. -/
theorem gfp_eq_compl_lfp {S : Type} (f g : Set S →o Set S)
    (hfg : ∀ A : Set S, g A = (f Aᶜ)ᶜ) : g.gfp = f.lfpᶜ := by
  apply le_antisymm
  · refine g.gfp_le fun B hB => ?_
    rw [hfg B] at hB
    have hpre : f Bᶜ ≤ Bᶜ := by
      intro s hs hmem
      exact hB hmem hs
    have hlfp : f.lfp ≤ Bᶜ := f.lfp_le hpre
    intro s hs hmem
    exact hlfp hmem hs
  · refine g.le_gfp ?_
    rw [hfg, compl_compl, f.map_lfp]

/-- De Morgan fixed-point duality on `Set S`: if `g A = (f Aᶜ)ᶜ`, then `g.lfp = f.gfpᶜ`. -/
theorem lfp_eq_compl_gfp {S : Type} (f g : Set S →o Set S)
    (hfg : ∀ A : Set S, g A = (f Aᶜ)ᶜ) : g.lfp = f.gfpᶜ := by
  have hgf : ∀ A : Set S, f A = (g Aᶜ)ᶜ := fun A => by
    have := hfg Aᶜ
    rw [compl_compl] at this
    rw [this, compl_compl]
  have := gfp_eq_compl_lfp g f hgf
  rw [this, compl_compl]

/-- **Kozen (1983) Exact Dual-Negation Complementation Theorem:**
evaluating the syntactic De Morgan dual `φ.dual` in the complemented environment `complEnv ρ`
yields the exact set complement of `muDenote M ρ φ`. -/
theorem kozen83_dual_complement {S AP Act : Type} (M : MuLTS S AP Act) :
    ∀ (φ : MuForm AP Act) (ρ : Nat → Set S),
      muDenote M (complEnv ρ) φ.dual = (muDenote M ρ φ)ᶜ
  | .tt, _ => by simp [MuForm.dual]
  | .ff, _ => by simp [MuForm.dual]
  | .atom _, _ => by simp [MuForm.dual]
  | .negAtom _, _ => by simp [MuForm.dual]
  | .fvar _, _ => by simp [MuForm.dual, complEnv]
  | .and φ ψ, ρ => by
      simp [MuForm.dual, kozen83_dual_complement M φ ρ, kozen83_dual_complement M ψ ρ,
        Set.compl_inter]
  | .or φ ψ, ρ => by
      simp [MuForm.dual, kozen83_dual_complement M φ ρ, kozen83_dual_complement M ψ ρ,
        Set.compl_union]
  | .dia a φ, ρ => by
      simp [MuForm.dual, kozen83_dual_complement M φ ρ, boxOp_compl]
  | .box a φ, ρ => by
      simp [MuForm.dual, kozen83_dual_complement M φ ρ, diaOp_compl]
  | .mu X φ, ρ => by
      simp only [MuForm.dual, muDenote_nu, muDenote_mu]
      refine gfp_eq_compl_lfp (muStepHom M ρ X φ) (muStepHom M (complEnv ρ) X φ.dual) fun A => ?_
      change muDenote M (updateEnv (complEnv ρ) X A) φ.dual =
        (muDenote M (updateEnv ρ X Aᶜ) φ)ᶜ
      have hupd : updateEnv (complEnv ρ) X A = complEnv (updateEnv ρ X Aᶜ) := by
        rw [← updateEnv_complEnv, compl_compl]
      rw [hupd, kozen83_dual_complement M φ]
  | .nu X φ, ρ => by
      simp only [MuForm.dual, muDenote_mu, muDenote_nu]
      refine lfp_eq_compl_gfp (muStepHom M ρ X φ) (muStepHom M (complEnv ρ) X φ.dual) fun A => ?_
      change muDenote M (updateEnv (complEnv ρ) X A) φ.dual =
        (muDenote M (updateEnv ρ X Aᶜ) φ)ᶜ
      have hupd : updateEnv (complEnv ρ) X A = complEnv (updateEnv ρ X Aᶜ) := by
        rw [← updateEnv_complEnv, compl_compl]
      rw [hupd, kozen83_dual_complement M φ]

/-- For any closed formula `φ`, `φ.dual` denotes the exact complement of `φ` in every environment. -/
theorem kozen83_dual_complement_closed {S AP Act : Type} (M : MuLTS S AP Act)
    {φ : MuForm AP Act} (hclosed : φ.IsClosed) (ρ : Nat → Set S) :
    muDenote M ρ φ.dual = (muDenote M ρ φ)ᶜ := by
  rw [muDenote_closed M (MuForm.isClosed_dual.mpr hclosed) ρ (complEnv ρ),
      kozen83_dual_complement]

/-- Semantics of PNF material implication `φ.imp ψ` for closed antecedent `φ`:
`s ∈ ⟦φ → ψ⟧` iff `s ∈ ⟦φ⟧ → s ∈ ⟦ψ⟧`. -/
theorem muDenote_imp_closed {S AP Act : Type} (M : MuLTS S AP Act) {φ ψ : MuForm AP Act}
    (hclosed : φ.IsClosed) (ρ : Nat → Set S) (s : S) :
    s ∈ muDenote M ρ (φ.imp ψ) ↔ (s ∈ muDenote M ρ φ → s ∈ muDenote M ρ ψ) := by
  simp only [MuForm.imp, muDenote_or, kozen83_dual_complement_closed M hclosed, Set.mem_union,
    Set.mem_compl_iff]
  tauto

/-- Semantic substitution lemma: if `CaptureAvoiding φ X ψ`, then substituting `ψ` for `X` in `φ`
agrees with updating `ρ` at `X` by `muDenote M ρ ψ`. -/
theorem muDenote_subst {S AP Act : Type} (M : MuLTS S AP Act) (φ : MuForm AP Act) :
    ∀ {X : Nat} {ψ : MuForm AP Act} (ρ : Nat → Set S),
      MuForm.CaptureAvoiding φ X ψ →
      muDenote M ρ (φ.subst X ψ) = muDenote M (updateEnv ρ X (muDenote M ρ ψ)) φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ => intro _ _ _ _; rfl
  | fvar Y =>
      intro X ψ ρ _
      simp only [MuForm.subst, muDenote_fvar, updateEnv]
      split_ifs <;> rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro X ψ ρ ⟨h₁, h₂⟩
      simp only [MuForm.subst, muDenote_and]
      rw [ih₁ ρ h₁, ih₂ ρ h₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro X ψ ρ ⟨h₁, h₂⟩
      simp only [MuForm.subst, muDenote_or]
      rw [ih₁ ρ h₁, ih₂ ρ h₂]
  | dia a φ₁ ih =>
      intro X ψ ρ h
      simp only [MuForm.subst, muDenote_dia]
      rw [ih ρ h]
  | box a φ₁ ih =>
      intro X ψ ρ h
      simp only [MuForm.subst, muDenote_box]
      rw [ih ρ h]
  | mu Y φ₁ ih =>
      intro X ψ ρ h
      by_cases hYX : Y = X
      · subst hYX
        simp only [MuForm.subst, ↓reduceIte, muDenote_mu]
        have hstep : muStepHom M ρ Y φ₁ =
            muStepHom M (updateEnv ρ Y (muDenote M ρ ψ)) Y φ₁ := by
          ext A s
          show s ∈ muDenote M (updateEnv ρ Y A) φ₁ ↔
            s ∈ muDenote M (updateEnv (updateEnv ρ Y (muDenote M ρ ψ)) Y A) φ₁
          rw [updateEnv_same]
        rw [hstep]
      · simp only [MuForm.subst, hYX, ↓reduceIte]
        rcases h with hEq | hNotFree | ⟨hYNotFree, hCA⟩
        · exact absurd hEq hYX
        · have hnot : X ∉ (MuForm.mu Y φ₁).freeVars := by
            simp [MuForm.freeVars, hNotFree]
          rw [MuForm.subst_of_not_mem_freeVars φ₁ hNotFree,
              muDenote_updateEnv_of_not_mem M ρ hnot]
        · simp only [muDenote_mu]
          have hstep : muStepHom M ρ Y (φ₁.subst X ψ) =
              muStepHom M (updateEnv ρ X (muDenote M ρ ψ)) Y φ₁ := by
            ext A s
            show s ∈ muDenote M (updateEnv ρ Y A) (φ₁.subst X ψ) ↔
              s ∈ muDenote M (updateEnv (updateEnv ρ X (muDenote M ρ ψ)) Y A) φ₁
            rw [ih (updateEnv ρ Y A) hCA,
                muDenote_updateEnv_of_not_mem M ρ hYNotFree A,
                updateEnv_comm ρ (Ne.symm hYX)]
          rw [hstep]
  | nu Y φ₁ ih =>
      intro X ψ ρ h
      by_cases hYX : Y = X
      · subst hYX
        simp only [MuForm.subst, ↓reduceIte, muDenote_nu]
        have hstep : muStepHom M ρ Y φ₁ =
            muStepHom M (updateEnv ρ Y (muDenote M ρ ψ)) Y φ₁ := by
          ext A s
          show s ∈ muDenote M (updateEnv ρ Y A) φ₁ ↔
            s ∈ muDenote M (updateEnv (updateEnv ρ Y (muDenote M ρ ψ)) Y A) φ₁
          rw [updateEnv_same]
        rw [hstep]
      · simp only [MuForm.subst, hYX, ↓reduceIte]
        rcases h with hEq | hNotFree | ⟨hYNotFree, hCA⟩
        · exact absurd hEq hYX
        · have hnot : X ∉ (MuForm.nu Y φ₁).freeVars := by
            simp [MuForm.freeVars, hNotFree]
          rw [MuForm.subst_of_not_mem_freeVars φ₁ hNotFree,
              muDenote_updateEnv_of_not_mem M ρ hnot]
        · simp only [muDenote_nu]
          have hstep : muStepHom M ρ Y (φ₁.subst X ψ) =
              muStepHom M (updateEnv ρ X (muDenote M ρ ψ)) Y φ₁ := by
            ext A s
            show s ∈ muDenote M (updateEnv ρ Y A) (φ₁.subst X ψ) ↔
              s ∈ muDenote M (updateEnv (updateEnv ρ X (muDenote M ρ ψ)) Y A) φ₁
            rw [ih (updateEnv ρ Y A) hCA,
                muDenote_updateEnv_of_not_mem M ρ hYNotFree A,
                updateEnv_comm ρ (Ne.symm hYX)]
          rw [hstep]

/-- **Kozen (1983) Least-Fixed-Point Unfolding Law (Semantic Form):**
`⟦μX. φ⟧_ρ = ⟦φ⟧_{ρ[X ↦ ⟦μX. φ⟧_ρ]}`. -/
theorem kozen83_mu_unfold {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) :
    muDenote M ρ (.mu X φ) = muDenote M (updateEnv ρ X (muDenote M ρ (.mu X φ))) φ :=
  ((muStepHom M ρ X φ).map_lfp).symm

/-- **Kozen (1983) Least-Fixed-Point Unfolding Law (Syntactic Form):**
`⟦μX. φ⟧_ρ = ⟦φ[μX. φ / X]⟧_ρ` whenever the substitution is capture-avoiding. -/
theorem kozen83_mu_unfold_subst {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) (hCA : MuForm.CaptureAvoiding φ X (.mu X φ)) :
    muDenote M ρ (.mu X φ) = muDenote M ρ (φ.subst X (.mu X φ)) := by
  rw [muDenote_subst M φ ρ hCA, ← kozen83_mu_unfold]

/-- **Kozen (1983) Greatest-Fixed-Point Unfolding Law (Semantic Form):**
`⟦νX. φ⟧_ρ = ⟦φ⟧_{ρ[X ↦ ⟦νX. φ⟧_ρ]}`. -/
theorem kozen83_nu_unfold {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) :
    muDenote M ρ (.nu X φ) = muDenote M (updateEnv ρ X (muDenote M ρ (.nu X φ))) φ :=
  ((muStepHom M ρ X φ).map_gfp).symm

/-- **Kozen (1983) Greatest-Fixed-Point Unfolding Law (Syntactic Form):**
`⟦νX. φ⟧_ρ = ⟦φ[νX. φ / X]⟧_ρ` whenever the substitution is capture-avoiding. -/
theorem kozen83_nu_unfold_subst {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) (hCA : MuForm.CaptureAvoiding φ X (.nu X φ)) :
    muDenote M ρ (.nu X φ) = muDenote M ρ (φ.subst X (.nu X φ)) := by
  rw [muDenote_subst M φ ρ hCA, ← kozen83_nu_unfold]

/-- **Kozen (1983) Park Induction Rule for Least Fixed Points (Semantic Form):**
any pre-fixed point `A` of `X ↦ φ` contains `μX. φ`. -/
theorem kozen83_mu_park_induction {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) (A : Set S)
    (hpre : muDenote M (updateEnv ρ X A) φ ⊆ A) :
    muDenote M ρ (.mu X φ) ⊆ A :=
  (muStepHom M ρ X φ).lfp_le hpre

/-- **Kozen (1983) Park Induction Rule for Least Fixed Points (Syntactic Form):**
if `⟦φ[ψ/X]⟧_ρ ⊆ ⟦ψ⟧_ρ`, then `⟦μX. φ⟧_ρ ⊆ ⟦ψ⟧_ρ`. -/
theorem kozen83_mu_park_induction_subst {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ ψ : MuForm AP Act) (hCA : MuForm.CaptureAvoiding φ X ψ)
    (hpre : muDenote M ρ (φ.subst X ψ) ⊆ muDenote M ρ ψ) :
    muDenote M ρ (.mu X φ) ⊆ muDenote M ρ ψ := by
  rw [muDenote_subst M φ ρ hCA] at hpre
  exact kozen83_mu_park_induction M ρ X φ (muDenote M ρ ψ) hpre

/-- **Kozen (1983) Park Coinduction Rule for Greatest Fixed Points (Semantic Form):**
any post-fixed point `A` of `X ↦ φ` is contained in `νX. φ`. -/
theorem kozen83_nu_park_coinduction {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ : MuForm AP Act) (A : Set S)
    (hpost : A ⊆ muDenote M (updateEnv ρ X A) φ) :
    A ⊆ muDenote M ρ (.nu X φ) :=
  (muStepHom M ρ X φ).le_gfp hpost

/-- **Kozen (1983) Park Coinduction Rule for Greatest Fixed Points (Syntactic Form):**
if `⟦ψ⟧_ρ ⊆ ⟦φ[ψ/X]⟧_ρ`, then `⟦ψ⟧_ρ ⊆ ⟦νX. φ⟧_ρ`. -/
theorem kozen83_nu_park_coinduction_subst {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S)
    (X : Nat) (φ ψ : MuForm AP Act) (hCA : MuForm.CaptureAvoiding φ X ψ)
    (hpost : muDenote M ρ ψ ⊆ muDenote M ρ (φ.subst X ψ)) :
    muDenote M ρ ψ ⊆ muDenote M ρ (.nu X φ) := by
  rw [muDenote_subst M φ ρ hCA] at hpost
  exact kozen83_nu_park_coinduction M ρ X φ (muDenote M ρ ψ) hpost

/-! ## Section 4: Finite-State Kleene Stabilization and Executable Model Checker -/

/-- Monotone chain property for Kleene approximants from `∅`: `f^[k] ∅ ⊆ f^[k + 1] ∅`. -/
theorem iterate_empty_mono_step {S : Type} (f : Set S →o Set S) :
    ∀ k : Nat, (f^[k] ∅) ⊆ (f^[k + 1] ∅)
  | 0 => Set.empty_subset _
  | k + 1 => by
      rw [Function.iterate_succ_apply' (⇑f) k ∅, Function.iterate_succ_apply' (⇑f) (k + 1) ∅]
      exact f.monotone (iterate_empty_mono_step f k)

/-- Kleene approximants from `∅` are monotone in the iteration index `k ≤ m`. -/
theorem iterate_empty_mono {S : Type} (f : Set S →o Set S) {k m : Nat} (h : k ≤ m) :
    (f^[k] ∅) ⊆ (f^[m] ∅) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iterate_empty_mono_step f _)

/-- Every Kleene approximant from `∅` lies below the least fixed point `f.lfp`. -/
theorem iterate_empty_le_lfp {S : Type} (f : Set S →o Set S) :
    ∀ k : Nat, (f^[k] ∅) ⊆ f.lfp
  | 0 => Set.empty_subset _
  | k + 1 => by
      rw [Function.iterate_succ_apply' (⇑f) k ∅]
      exact f.map_le_lfp (iterate_empty_le_lfp f k)

/-- Once a Kleene chain stabilizes at step `k`, it remains constant for all `m ≥ k`. -/
theorem iterate_eq_of_step_eq {α : Type} (f : α → α) {x : α} {k : Nat}
    (h : f^[k + 1] x = f^[k] x) : ∀ m, k ≤ m → f^[m] x = f^[k] x := by
  intro m hm
  induction hm with
  | refl => rfl
  | step _ ih =>
      rw [Function.iterate_succ_apply' f, ih, ← Function.iterate_succ_apply' f, h]

/-- On any finite state space `S` (`Fintype S`), the Kleene chain `f^[k] ∅` stabilizes within at
most `Fintype.card S` iterations: `f^[Fintype.card S] ∅ = f.lfp`. -/
theorem lfp_eq_iterate_empty_fintype {S : Type} [Fintype S] (f : Set S →o Set S) :
    f^[Fintype.card S] ∅ = f.lfp := by
  classical
  have hfix : f (f^[Fintype.card S] ∅) = f^[Fintype.card S] ∅ := by
    by_contra hne
    have hstrict : ∀ k ≤ Fintype.card S, (f^[k] ∅) ⊂ (f^[k + 1] ∅) := by
      intro k hk
      refine ssubset_iff_subset_ne.mpr ⟨iterate_empty_mono_step f k, fun heq => hne ?_⟩
      have hconst := iterate_eq_of_step_eq f heq.symm (Fintype.card S) hk
      have hconst1 := iterate_eq_of_step_eq f heq.symm (Fintype.card S + 1) (Nat.le_succ_of_le hk)
      rw [← Function.iterate_succ_apply' (⇑f) (Fintype.card S) ∅, hconst1, hconst]
    have hcard : ∀ k ≤ Fintype.card S + 1, k ≤ (f^[k] ∅).toFinset.card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
          have hk' : k ≤ Fintype.card S := Nat.le_of_succ_le_succ hk
          have hss : (f^[k] ∅).toFinset ⊂ (f^[k + 1] ∅).toFinset := by
            rw [Set.toFinset_ssubset_toFinset]
            exact hstrict k hk'
          have hlt := Finset.card_lt_card hss
          have ihk := ih (Nat.le_succ_of_le hk')
          omega
    have hbig := hcard (Fintype.card S + 1) le_rfl
    have hle := Finset.card_le_univ (f^[Fintype.card S + 1] ∅).toFinset
    omega
  exact le_antisymm (iterate_empty_le_lfp f (Fintype.card S)) (f.lfp_le hfix.le)

/-- Specialization of `lfp_eq_iterate_empty_fintype` to `Fin n`: `n` Kleene steps reach `lfp`. -/
theorem lfp_eq_iterate_empty_fin {n : Nat} (f : Set (Fin n) →o Set (Fin n)) :
    f^[n] ∅ = f.lfp := by
  simpa [Fintype.card_fin] using lfp_eq_iterate_empty_fintype f

/-- On any finite state space `S` (`Fintype S`), the dual Kleene chain `f^[k] Set.univ` stabilizes
within at most `Fintype.card S` iterations: `f^[Fintype.card S] Set.univ = f.gfp`. -/
theorem gfp_eq_iterate_univ_fintype {S : Type} [Fintype S] (f : Set S →o Set S) :
    f^[Fintype.card S] Set.univ = f.gfp := by
  let g : Set S →o Set S :=
    ⟨fun A => (f Aᶜ)ᶜ, fun _ _ h => Set.compl_subset_compl.mpr (f.monotone (Set.compl_subset_compl.mpr h))⟩
  have hiter : ∀ k : Nat, g^[k] ∅ = (f^[k] Set.univ)ᶜ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply' (⇑g), Function.iterate_succ_apply' (⇑f), ih]
        show (f (f^[k] Set.univ)ᶜᶜ)ᶜ = (f (f^[k] Set.univ))ᶜ
        rw [compl_compl]
  have hlfp := lfp_eq_iterate_empty_fintype g
  have hdual := lfp_eq_compl_gfp f g (fun _ => rfl)
  rw [hiter, hdual] at hlfp
  exact compl_injective hlfp

/-- Specialization of `gfp_eq_iterate_univ_fintype` to `Fin n`: `n` dual Kleene steps reach `gfp`. -/
theorem gfp_eq_iterate_univ_fin {n : Nat} (f : Set (Fin n) →o Set (Fin n)) :
    f^[n] Set.univ = f.gfp := by
  simpa [Fintype.card_fin] using gfp_eq_iterate_univ_fintype f

/-- A concrete executable finite-state Labeled Transition System on `Fin n`. -/
structure FinMuLTS (n : Nat) (AP Act : Type) where
  -- Executable atomic valuation predicate.
  val : AP → Fin n → Bool
  -- Executable outgoing transition list for each action and state.
  succs : Act → Fin n → List (Fin n)

namespace FinMuLTS

/-- Lift a finite executable `FinMuLTS n AP Act` to its set-theoretic `MuLTS (Fin n) AP Act`. -/
def toMuLTS {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act) : MuLTS (Fin n) AP Act where
  val p := {s | M.val p s = true}
  step a s := {t | t ∈ M.succs a s}

end FinMuLTS

/-- Convert a computable Boolean state predicate `Fin n → Bool` to a `Set (Fin n)`. -/
def boolToSet {n : Nat} (b : Fin n → Bool) : Set (Fin n) := {s | b s = true}

/-- Convert a computable Boolean environment `Nat → Fin n → Bool` to a set environment. -/
def boolEnvToSetEnv {n : Nat} (ρ : Nat → Fin n → Bool) : Nat → Set (Fin n) :=
  fun X => boolToSet (ρ X)

/-- Update a Boolean environment `ρ : Nat → Fin n → Bool` at variable `X`. -/
def updateBoolEnv {n : Nat} (ρ : Nat → Fin n → Bool) (X : Nat) (A : Fin n → Bool) :
    Nat → Fin n → Bool :=
  fun Y => if Y = X then A else ρ Y

/-- Executable Kleene iteration from `⊥` (`false`) for `n` steps on `Fin n → Bool`. -/
def iterLfp (n : Nat) (F : (Fin n → Bool) → (Fin n → Bool)) : Fin n → Bool :=
  F^[n] (fun _ => false)

/-- Executable dual Kleene iteration from `⊤` (`true`) for `n` steps on `Fin n → Bool`. -/
def iterGfp (n : Nat) (F : (Fin n → Bool) → (Fin n → Bool)) : Fin n → Bool :=
  F^[n] (fun _ => true)

/-- Executable finite-state modal `μ`-calculus evaluator computing `⟦φ⟧^M_ρ : Fin n → Bool`
via `n`-step Kleene iteration on `FinMuLTS n AP Act`. -/
def muEvalFin {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (ρ : Nat → Fin n → Bool) : MuForm AP Act → (Fin n → Bool)
  | .tt => fun _ => true
  | .ff => fun _ => false
  | .atom p => M.val p
  | .negAtom p => fun s => !(M.val p s)
  | .fvar X => ρ X
  | .and φ ψ =>
      let a := muEvalFin M ρ φ
      let b := muEvalFin M ρ ψ
      fun s => a s && b s
  | .or φ ψ =>
      let a := muEvalFin M ρ φ
      let b := muEvalFin M ρ ψ
      fun s => a s || b s
  | .dia a φ =>
      let v := muEvalFin M ρ φ
      fun s => (M.succs a s).any v
  | .box a φ =>
      let v := muEvalFin M ρ φ
      fun s => (M.succs a s).all v
  | .mu X φ =>
      iterLfp n (fun A => muEvalFin M (updateBoolEnv ρ X A) φ)
  | .nu X φ =>
      iterGfp n (fun A => muEvalFin M (updateBoolEnv ρ X A) φ)

/-- Executable finite-state `L_μ` model-checking decider for closed formulas (evaluating in the
empty environment `fun _ _ => false`). -/
def decideMuSat {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (s : Fin n) : Bool :=
  muEvalFin M (fun _ _ => false) φ s

private theorem boolEnvToSetEnv_update {n : Nat} (ρ : Nat → Fin n → Bool) (X : Nat)
    (A : Fin n → Bool) :
    boolEnvToSetEnv (updateBoolEnv ρ X A) = updateEnv (boolEnvToSetEnv ρ) X (boolToSet A) := by
  funext Y
  unfold boolEnvToSetEnv updateBoolEnv updateEnv
  split_ifs <;> rfl

private theorem boolToSet_iterate {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (f : Set (Fin n) → Set (Fin n)) (hcomm : ∀ A, boolToSet (F A) = f (boolToSet A))
    (A₀ : Fin n → Bool) :
    ∀ k : Nat, boolToSet (F^[k] A₀) = f^[k] (boolToSet A₀)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply' F, Function.iterate_succ_apply' f, hcomm,
          boolToSet_iterate F f hcomm A₀ k]

/-- Exact soundness and completeness of `muEvalFin`: for every formula `φ` (open or closed) and
every Boolean environment `ρ`, `boolToSet (muEvalFin M ρ φ) = muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ`. -/
theorem muEvalFin_correct {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act) :
    ∀ (φ : MuForm AP Act) (ρ : Nat → Fin n → Bool),
      boolToSet (muEvalFin M ρ φ) = muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ
  | .tt, _ => by ext s; simp [boolToSet, muEvalFin]
  | .ff, _ => by ext s; simp [boolToSet, muEvalFin]
  | .atom _, _ => by ext s; simp [boolToSet, muEvalFin, FinMuLTS.toMuLTS]
  | .negAtom _, _ => by ext s; simp [boolToSet, muEvalFin, FinMuLTS.toMuLTS]
  | .fvar _, _ => rfl
  | .and φ ψ, ρ => by
      ext s
      have h₁ := iff_of_eq (congrArg (s ∈ ·) (muEvalFin_correct M φ ρ))
      have h₂ := iff_of_eq (congrArg (s ∈ ·) (muEvalFin_correct M ψ ρ))
      change (muEvalFin M ρ φ s && muEvalFin M ρ ψ s) = true ↔
        s ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ ∧
          s ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) ψ
      rw [Bool.and_eq_true]
      exact and_congr h₁ h₂
  | .or φ ψ, ρ => by
      ext s
      have h₁ := iff_of_eq (congrArg (s ∈ ·) (muEvalFin_correct M φ ρ))
      have h₂ := iff_of_eq (congrArg (s ∈ ·) (muEvalFin_correct M ψ ρ))
      change (muEvalFin M ρ φ s || muEvalFin M ρ ψ s) = true ↔
        s ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ ∨
          s ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) ψ
      rw [Bool.or_eq_true]
      exact or_congr h₁ h₂
  | .dia a φ, ρ => by
      ext s
      have hφ := muEvalFin_correct M φ ρ
      change (M.succs a s).any (muEvalFin M ρ φ) = true ↔
        ∃ t ∈ M.succs a s, t ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ
      rw [List.any_eq_true]
      constructor
      · rintro ⟨t, ht, hvt⟩
        refine ⟨t, ht, ?_⟩
        rw [← hφ]; exact hvt
      · rintro ⟨t, ht, hvt⟩
        refine ⟨t, ht, ?_⟩
        rw [← hφ] at hvt; exact hvt
  | .box a φ, ρ => by
      ext s
      have hφ := muEvalFin_correct M φ ρ
      change (M.succs a s).all (muEvalFin M ρ φ) = true ↔
        ∀ t ∈ M.succs a s, t ∈ muDenote M.toMuLTS (boolEnvToSetEnv ρ) φ
      rw [List.all_eq_true]
      constructor
      · intro hall t ht
        rw [← hφ]; exact hall t ht
      · intro hall t ht
        have hv := hall t ht
        rw [← hφ] at hv; exact hv
  | .mu X φ, ρ => by
      simp only [muEvalFin, iterLfp, muDenote_mu]
      rw [← lfp_eq_iterate_empty_fin (muStepHom M.toMuLTS (boolEnvToSetEnv ρ) X φ)]
      have hcomm : ∀ A : Fin n → Bool,
          boolToSet (muEvalFin M (updateBoolEnv ρ X A) φ) =
            (muStepHom M.toMuLTS (boolEnvToSetEnv ρ) X φ) (boolToSet A) := by
        intro A
        rw [muEvalFin_correct M φ, boolEnvToSetEnv_update]
        rfl
      have hbot : boolToSet (fun _ : Fin n => false) = ∅ := by
        ext s; simp [boolToSet]
      rw [boolToSet_iterate _ _ hcomm _ n, hbot]
  | .nu X φ, ρ => by
      simp only [muEvalFin, iterGfp, muDenote_nu]
      rw [← gfp_eq_iterate_univ_fin (muStepHom M.toMuLTS (boolEnvToSetEnv ρ) X φ)]
      have hcomm : ∀ A : Fin n → Bool,
          boolToSet (muEvalFin M (updateBoolEnv ρ X A) φ) =
            (muStepHom M.toMuLTS (boolEnvToSetEnv ρ) X φ) (boolToSet A) := by
        intro A
        rw [muEvalFin_correct M φ, boolEnvToSetEnv_update]
        rfl
      have htop : boolToSet (fun _ : Fin n => true) = Set.univ := by
        ext s; simp [boolToSet]
      rw [boolToSet_iterate _ _ hcomm _ n, htop]

/-- **Soundness and Completeness of `decideMuSat`:**
on any finite `FinMuLTS n AP Act`, `decideMuSat M φ s = true` iff `s` satisfies `φ` in the
Knaster–Tarski semantics `muDenote M.toMuLTS (fun _ => ∅) φ`. -/
theorem decideMuSat_iff {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (s : Fin n) :
    decideMuSat M φ s = true ↔ s ∈ muDenote M.toMuLTS (fun _ => ∅) φ := by
  have h := iff_of_eq (congrArg (s ∈ ·) (muEvalFin_correct M φ (fun _ _ => false)))
  have henv : boolEnvToSetEnv (fun _ (_ : Fin n) => false) = fun _ => ∅ := by
    funext X; ext t; simp [boolEnvToSetEnv, boolToSet]
  rw [henv] at h
  exact h

/-- For closed formulas, `decideMuSat M φ s = true` agrees with `muDenote` in ANY environment `ρ`. -/
theorem decideMuSat_iff_closed {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    {φ : MuForm AP Act} (hclosed : φ.IsClosed) (ρ : Nat → Set (Fin n)) (s : Fin n) :
    decideMuSat M φ s = true ↔ s ∈ muDenote M.toMuLTS ρ φ := by
  rw [decideMuSat_iff, muDenote_closed M.toMuLTS hclosed (fun _ => ∅) ρ]

end PNP.Kozen83MuCalcSyntaxKripkeCore
