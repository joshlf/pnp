/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Kernel `F_<:` Subtyping, Structural Records, and Existential Types (Cardelli & Wegner 1985)

This module formalizes the type syntax, term syntax, parallel renaming and substitution algebra,
declarative and algorithmic subtyping relations, transitivity elimination, narrowing, and
computable subtyping decision procedure for **Kernel `F_<:`** extended with **structural records**
and **bounded existential types**, following Luca Cardelli and Peter Wegner, *"On understanding
types, data abstraction, and polymorphism"*, *ACM Computing Surveys* **17**(4):471–523 (December
1985), `doi:10.1145/6041.6042`.

## Contents

1. **Syntax (`Label`, `Ty`, `Term`)**: De Bruijn representation of Kernel `F_<:` types (`top`,
   `nat`, `bool`, `tvar`, `arr`, `record`, `allBound`, `existsBound`) and explicitly typed terms
   (`var`, `natLit`, `boolLit`, `succ`, `isZero`, `ifThen`, `lam`, `app`, `tlam`, `tapp`,
   `recTerm`, `proj`, `pack`, `unpack`), together with first-match field lookup `lookupTy` and
   `lookupTerm`.
2. **Parallel Renaming & Substitution Algebra**: Autosubst-style parallel renaming (`renameTy`,
   `shiftTy`) and substitution (`substTy`, `substTy0`) on types with full composition,
   commutation, and cancellation laws.
3. **Declarative & Algorithmic Subtyping (`Sub`, `AlgSub`)**:
   - Declarative subtyping `Sub Δ S T` with `S-Top`, `S-Refl`, `S-Trans`, `S-TVar`,
     **contravariant-domain / covariant-codomain** `S-Arrow`, **width + depth + permutation**
     structural `S-Record`, and **Kernel `F_<:`** identical-bound `S-All` and `S-Exists`.
   - Syntax-directed algorithmic subtyping `AlgSub Δ S T` eliminating explicit `S-Refl` (on
     compound types) and `S-Trans`.
4. **Context-Relative Type Weight & Transitivity Elimination**:
   - Structurally recursive weight `tyWeightW` / `ctxWeights` / `tyWeight` that decreases strictly
     across every algorithmic subtyping rule, including bounded type-variable promotion
     `AS-TVarTrans` (`tyWeight_lookupBound_lt`).
   - Admissibility of reflexivity (`algSub_refl`) and transitivity (`algSub_trans`), full
     equivalence **`algSub_iff_sub`**, and complete subtyping inversion and disjointness lemmas.
5. **Renaming, Weakening, Substitution, and Narrowing for Subtyping**:
   - `sub_rename`, `sub_shift1`, `sub_subst`, `sub_substTy0`, and **`sub_narrow`** (strengthening
     any context bound `α <: Q` to `α <: P` when `P <: Q`).
6. **Computable Kernel `F_<:` Subtyping Decider (`decideSub`)**:
   - Fuel-bounded structural decider `decideSub Δ S T : Bool` proved sound and complete
     (**`decideSub_iff_sub`**), yielding a computable `Decidable (Sub Δ S T)` instance.

## Prior Art Credit & Scope Disclosure

- **Historical Lineage:** Bounded quantification (`F_<:`), structural record subtyping, and
  existential data abstraction were unified by Cardelli & Wegner (1985, `doi:10.1145/6041.6042`);
  existential types for abstract data types were developed concurrently by Mitchell & Plotkin
  (1988, *Abstract Types Have Existential Type*). Subtyping metatheory for `F_<:` was studied by
  Curien & Ghelli (1992), and Pierce (1994) proved subtyping undecidable for full `F_<:` (with
  contravariant bounds in `S-All`) in contrast to the decidable Kernel `F_<:` fragment formalized
  here; see also Pierce (*Types and Programming Languages*, Chapters 26 & 28).
- **Mechanized Prior Art:** `F_<:` subtyping transitivity elimination, narrowing, and type
  soundness are the canonical benchmark of the POPLmark Challenge (Aydemir et al., 2005), with
  extensive prior mechanizations in Coq/Rocq, Isabelle/HOL, Twelf, Agda, and Lean — including
  `leanprover/cslib`'s `Fsub/*` formalizations of bounded quantification in Lean 4.
- **Scope Note:** This formalization targets **Kernel `F_<:`** (identical-bound `S-All` and
  `S-Exists`), where subtyping is decidable (`decideSub_iff_sub`), rather than full `F_<:` whose
  contravariant-bound `S-All` rule makes subtyping undecidable (Pierce 1994).
-/

namespace PNP.CW85SubtypingAndRecordsCore

/-! ## Section 1: Syntax of Kernel `F_<:` Types, Records, Existentials, and Terms -/

/-- Record field labels represented as natural numbers for fast decidable equality and
kernel-checked witnesses. -/
abbrev Label := Nat

/-- Types of Kernel `F_<:` with structural records and bounded existential types in de Bruijn
representation:
- `top` (`⊤`), `nat` (`Nat`), `bool` (`Bool`);
- `tvar n` (type variable at de Bruijn index `n`);
- `arr S T` (function type `S → T`, contravariant in `S` and covariant in `T`);
- `record fs` (structural record type `{ l₁ : T₁, ... }`);
- `allBound U T` (bounded universal type `∀α <: U. T`, binding `tvar 0` in `T`, not in `U`);
- `existsBound U T` (bounded existential type `∃α <: U. T`, binding `tvar 0` in `T`, not in `U`). -/
inductive Ty where
  | top         : Ty
  | nat         : Ty
  | bool        : Ty
  | tvar        : Nat → Ty
  | arr         : Ty → Ty → Ty
  | record      : List (Label × Ty) → Ty
  | allBound    : Ty → Ty → Ty
  | existsBound : Ty → Ty → Ty
  deriving Repr

/-- Explicitly typed terms of Kernel `F_<:` with structural records, arithmetic/Boolean
primitives, and bounded existential packing/unpacking in de Bruijn representation. -/
inductive Term where
  | var     : Nat → Term
  | natLit  : Nat → Term
  | boolLit : Bool → Term
  | succ    : Term → Term
  | isZero  : Term → Term
  | ifThen  : Term → Term → Term → Term
  | lam     : Ty → Term → Term
  | app     : Term → Term → Term
  | tlam    : Ty → Term → Term
  | tapp    : Term → Ty → Term
  | recTerm : List (Label × Term) → Term
  | proj    : Term → Label → Term
  | pack    : Ty → Term → Ty → Term
  | unpack  : Term → Term → Term
  deriving Repr

/-- Decidable equality for `Ty`, handling nested structural record field lists. -/
def decEqTy (S T : Ty) : Decidable (S = T) :=
  if htag : S.ctorIdx = T.ctorIdx then
    match S, T, htag with
    | .top, .top, _ => isTrue rfl
    | .nat, .nat, _ => isTrue rfl
    | .bool, .bool, _ => isTrue rfl
    | .tvar x, .tvar y, _ =>
        match decEq x y with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .arr S₁ S₂, .arr T₁ T₂, _ =>
        match decEqTy S₁ T₁, decEqTy S₂ T₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .record fs₁, .record fs₂, _ =>
        let rec go : (as bs : List (Label × Ty)) → Decidable (as = bs)
          | [], [] => isTrue rfl
          | (l₁, S₁) :: as', (l₂, S₂) :: bs' =>
              match decEq l₁ l₂, decEqTy S₁ S₂, go as' bs' with
              | isTrue hl, isTrue hS, isTrue hr =>
                  isTrue (by subst hl; subst hS; subst hr; rfl)
              | isFalse hl, _, _ => isFalse (by intro heq; cases heq; exact hl rfl)
              | _, isFalse hS, _ => isFalse (by intro heq; cases heq; exact hS rfl)
              | _, _, isFalse hr => isFalse (by intro heq; cases heq; exact hr rfl)
          | [], _ :: _ => isFalse (by intro heq; cases heq)
          | _ :: _, [] => isFalse (by intro heq; cases heq)
        match go fs₁ fs₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .allBound U₁ B₁, .allBound U₂ B₂, _ =>
        match decEqTy U₁ U₂, decEqTy B₁ B₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .existsBound U₁ B₁, .existsBound U₂ B₂, _ =>
        match decEqTy U₁ U₂, decEqTy B₁ B₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
  else
    isFalse (fun h => htag (congrArg Ty.ctorIdx h))

/-- `DecidableEq` instance for `Ty`. -/
instance instDecidableEqTy : DecidableEq Ty := decEqTy

/-- Decidable equality for `Term`, handling nested structural record field lists. -/
def decEqTerm (t₁ t₂ : Term) : Decidable (t₁ = t₂) :=
  if htag : t₁.ctorIdx = t₂.ctorIdx then
    match t₁, t₂, htag with
    | .var x, .var y, _ =>
        match decEq x y with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .natLit m, .natLit n, _ =>
        match decEq m n with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .boolLit b₁, .boolLit b₂, _ =>
        match decEq b₁ b₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .succ a, .succ b, _ =>
        match decEqTerm a b with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .isZero a, .isZero b, _ =>
        match decEqTerm a b with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .ifThen c₁ a₁ e₁, .ifThen c₂ a₂ e₂, _ =>
        match decEqTerm c₁ c₂, decEqTerm a₁ a₂, decEqTerm e₁ e₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h₁, _, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂, _ => isFalse (by intro heq; cases heq; exact h₂ rfl)
        | _, _, isFalse h₃ => isFalse (by intro heq; cases heq; exact h₃ rfl)
    | .lam S₁ a₁, .lam S₂ a₂, _ =>
        match decEq S₁ S₂, decEqTerm a₁ a₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .app a₁ b₁, .app a₂ b₂, _ =>
        match decEqTerm a₁ a₂, decEqTerm b₁ b₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .tlam U₁ a₁, .tlam U₂ a₂, _ =>
        match decEq U₁ U₂, decEqTerm a₁ a₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .tapp a₁ S₁, .tapp a₂ S₂, _ =>
        match decEqTerm a₁ a₂, decEq S₁ S₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .recTerm es₁, .recTerm es₂, _ =>
        let rec go : (as bs : List (Label × Term)) → Decidable (as = bs)
          | [], [] => isTrue rfl
          | (l₁, e₁) :: as', (l₂, e₂) :: bs' =>
              match decEq l₁ l₂, decEqTerm e₁ e₂, go as' bs' with
              | isTrue hl, isTrue he, isTrue hr =>
                  isTrue (by subst hl; subst he; subst hr; rfl)
              | isFalse hl, _, _ => isFalse (by intro heq; cases heq; exact hl rfl)
              | _, isFalse he, _ => isFalse (by intro heq; cases heq; exact he rfl)
              | _, _, isFalse hr => isFalse (by intro heq; cases heq; exact hr rfl)
          | [], _ :: _ => isFalse (by intro heq; cases heq)
          | _ :: _, [] => isFalse (by intro heq; cases heq)
        match go es₁ es₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .proj a₁ l₁, .proj a₂ l₂, _ =>
        match decEqTerm a₁ a₂, decEq l₁ l₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
    | .pack S₁ a₁ E₁, .pack S₂ a₂ E₂, _ =>
        match decEq S₁ S₂, decEqTerm a₁ a₂, decEq E₁ E₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h₁, _, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂, _ => isFalse (by intro heq; cases heq; exact h₂ rfl)
        | _, _, isFalse h₃ => isFalse (by intro heq; cases heq; exact h₃ rfl)
    | .unpack a₁ b₁, .unpack a₂ b₂, _ =>
        match decEqTerm a₁ a₂, decEqTerm b₁ b₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h₁, _ => isFalse (by intro heq; cases heq; exact h₁ rfl)
        | _, isFalse h₂ => isFalse (by intro heq; cases heq; exact h₂ rfl)
  else
    isFalse (fun h => htag (congrArg Term.ctorIdx h))

/-- `DecidableEq` instance for `Term`. -/
instance instDecidableEqTerm : DecidableEq Term := decEqTerm

/-- Look up the first type associated with field label `l` in a record field list `fs`.
Using first-match lookup guarantees deterministic semantics even if a label repeats. -/
def lookupTy : List (Label × Ty) → Label → Option Ty
  | [], _ => none
  | (k, T) :: rest, l => if k == l then some T else lookupTy rest l

/-- Look up the first term associated with field label `l` in a record term field list `es`. -/
def lookupTerm : List (Label × Term) → Label → Option Term
  | [], _ => none
  | (k, e) :: rest, l => if k == l then some e else lookupTerm rest l

/-- Apply a function `f` to the payload of every labeled field, preserving label order. -/
def mapFields {α β : Type} (f : α → β) : List (Label × α) → List (Label × β)
  | [] => []
  | (l, x) :: rest => (l, f x) :: mapFields f rest

/-- Mapping field types commutes with `lookupTy`. -/
theorem lookupTy_mapFields (f : Ty → Ty) (fs : List (Label × Ty)) (l : Label) :
    lookupTy (mapFields f fs) l = (lookupTy fs l).map f := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, T⟩
      simp only [mapFields, lookupTy]
      by_cases h : (k == l) = true
      · simp [h]
      · simp [h, ih]

/-- Mapping field terms commutes with `lookupTerm`. -/
theorem lookupTerm_mapFields (f : Term → Term) (es : List (Label × Term)) (l : Label) :
    lookupTerm (mapFields f es) l = (lookupTerm es l).map f := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      simp only [mapFields, lookupTerm]
      by_cases h : (k == l) = true
      · simp [h]
      · simp [h, ih]

/-- If `lookupTy fs l = some T`, then the pair `(l, T)` belongs to `fs`. -/
theorem lookupTy_mem {fs : List (Label × Ty)} {l : Label} {T : Ty}
    (h : lookupTy fs l = some T) : (l, T) ∈ fs := by
  induction fs with
  | nil => simp [lookupTy] at h
  | cons p rest ih =>
      rcases p with ⟨k, S⟩
      simp only [lookupTy] at h
      by_cases hk : (k == l) = true
      · simp only [hk, ↓reduceIte, Option.some.injEq] at h
        have hkl : k = l := beq_iff_eq.mp hk
        subst hkl; subst h
        exact List.Mem.head rest
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        exact List.Mem.tail _ (ih h)

/-- If `(l, T) ∈ fs`, then `lookupTy fs l` succeeds with some type (the first binding for `l`). -/
theorem lookupTy_some_of_mem {fs : List (Label × Ty)} {l : Label} {T : Ty}
    (h : (l, T) ∈ fs) : ∃ T', lookupTy fs l = some T' := by
  induction fs with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨k, S⟩
      by_cases hk : (k == l) = true
      · exact ⟨S, by simp [lookupTy, hk]⟩
      · cases h with
        | head =>
            have : (l == l) = true := beq_self_eq_true l
            exact absurd this hk
        | tail _ hmem =>
            obtain ⟨T', hT'⟩ := ih hmem
            exact ⟨T', by simp [lookupTy, hk, hT']⟩

/-- First-match lookup in an appended field list `fs₁ ++ fs₂` agrees with `fs₁` whenever `fs₁`
already binds `l`. -/
theorem lookupTy_append_left {fs₁ fs₂ : List (Label × Ty)} {l : Label} {T : Ty}
    (h : lookupTy fs₁ l = some T) : lookupTy (fs₁ ++ fs₂) l = some T := by
  induction fs₁ with
  | nil => simp [lookupTy] at h
  | cons p rest ih =>
      rcases p with ⟨k, S⟩
      simp only [List.cons_append, lookupTy] at h ⊢
      by_cases hk : (k == l) = true
      · simp only [hk, ↓reduceIte] at h ⊢
        exact h
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h

/-- `mapFields id` is the identity on field lists. -/
theorem mapFields_id {α : Type} (fs : List (Label × α)) : mapFields id fs = fs := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, x⟩
      simp [mapFields, ih]

/-- `mapFields` distributes over function composition. -/
theorem mapFields_comp {α β γ : Type} (f : β → γ) (g : α → β) (fs : List (Label × α)) :
    mapFields f (mapFields g fs) = mapFields (f ∘ g) fs := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, x⟩
      simp [mapFields, ih]

/-- Extensionality for `mapFields`. -/
theorem mapFields_ext {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) (fs : List (Label × α)) :
    mapFields f fs = mapFields g fs := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, x⟩
      simp [mapFields, h x, ih]

/-! ## Section 2: Parallel Renaming and Substitution Algebra on Types -/

/-- Prepend a single entry `x` at de Bruijn index `0`, shifting all indices of `f` up by `1`. -/
def consEnv {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0     => x
  | n + 1 => f n

/-- Lift a variable renaming `r` under one binder (`0 ↦ 0`, `n + 1 ↦ r n + 1`). -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => r n + 1

/-- Shift renaming adding `d` to all indices at or above cutoff `c`. -/
def shiftRen (d c : Nat) (x : Nat) : Nat :=
  if x < c then x else x + d

/-- Lifting the identity renaming yields the identity renaming. -/
theorem upRen_id : upRen id = id := by
  funext n
  cases n <;> rfl

/-- Lifting commutes with renaming composition. -/
theorem upRen_comp (r₁ r₂ : Nat → Nat) : upRen (r₁ ∘ r₂) = upRen r₁ ∘ upRen r₂ := by
  funext n
  cases n <;> rfl

/-- Extensionality for `upRen`. -/
theorem upRen_ext {r₁ r₂ : Nat → Nat} (h : ∀ n, r₁ n = r₂ n) : ∀ n, upRen r₁ n = upRen r₂ n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [upRen, h k]

/-- Lifting `shiftRen d c` under one binder yields `shiftRen d (c + 1)`. -/
theorem upRen_shiftRen (d c : Nat) : upRen (shiftRen d c) = shiftRen d (c + 1) := by
  funext n
  cases n with
  | zero => simp [upRen, shiftRen]
  | succ k =>
      simp only [upRen, shiftRen]
      by_cases hk : k < c
      · have hk1 : k + 1 < c + 1 := Nat.succ_lt_succ hk
        simp [hk, hk1]
      · have hk1 : ¬ (k + 1 < c + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
        simp [hk, hk1, Nat.add_right_comm]

/-- `shiftRen 0 c` is the identity renaming. -/
theorem shiftRen_zero (c : Nat) : shiftRen 0 c = id := by
  funext n
  simp [shiftRen]

/-- `shiftRen 1 0` is `Nat.succ`. -/
theorem shiftRen_one_zero : shiftRen 1 0 = Nat.succ := by
  funext n
  simp [shiftRen]

/-- Composing `shiftRen d₁ c` after `shiftRen d₂ c` yields `shiftRen (d₁ + d₂) c`. -/
theorem shiftRen_add (d₁ d₂ c : Nat) : shiftRen d₁ c ∘ shiftRen d₂ c = shiftRen (d₁ + d₂) c := by
  funext n
  simp only [Function.comp, shiftRen]
  by_cases h : n < c
  · simp [h]
  · have h2 : ¬ (n + d₂ < c) := by omega
    simp [h, h2]
    omega

/-- Parallel type-variable renaming on `Ty`. -/
def renameTy (r : Nat → Nat) : Ty → Ty
  | .top             => .top
  | .nat             => .nat
  | .bool            => .bool
  | .tvar n          => .tvar (r n)
  | .arr S T         => .arr (renameTy r S) (renameTy r T)
  | .record fs       =>
      let rec go : List (Label × Ty) → List (Label × Ty)
        | [] => []
        | (l, T) :: rest => (l, renameTy r T) :: go rest
      .record (go fs)
  | .allBound U T    => .allBound (renameTy r U) (renameTy (upRen r) T)
  | .existsBound U T => .existsBound (renameTy r U) (renameTy (upRen r) T)

/-- Equation lemma rewriting `renameTy r (.record fs)` to `mapFields (renameTy r) fs`. -/
@[simp] theorem renameTy_record (r : Nat → Nat) (fs : List (Label × Ty)) :
    renameTy r (.record fs) = .record (mapFields (renameTy r) fs) := by
  have hgo : ∀ gs, renameTy.go r gs = mapFields (renameTy r) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, T⟩
        simp [renameTy.go, mapFields, ih]
  simp [renameTy, hgo]

/-- Shift all free type variables at or above cutoff `c` upward by `d`. -/
def shiftTy (d c : Nat) (T : Ty) : Ty :=
  renameTy (shiftRen d c) T

/-- Lift a parallel type substitution `ξ` under one type binder (`∀` / `∃` / `Λ`). -/
def upTySubst (ξ : Nat → Ty) : Nat → Ty
  | 0     => .tvar 0
  | n + 1 => shiftTy 1 0 (ξ n)

/-- Parallel type-variable substitution on `Ty`. -/
def substTy (ξ : Nat → Ty) : Ty → Ty
  | .top             => .top
  | .nat             => .nat
  | .bool            => .bool
  | .tvar n          => ξ n
  | .arr S T         => .arr (substTy ξ S) (substTy ξ T)
  | .record fs       =>
      let rec go : List (Label × Ty) → List (Label × Ty)
        | [] => []
        | (l, T) :: rest => (l, substTy ξ T) :: go rest
      .record (go fs)
  | .allBound U T    => .allBound (substTy ξ U) (substTy (upTySubst ξ) T)
  | .existsBound U T => .existsBound (substTy ξ U) (substTy (upTySubst ξ) T)

/-- Equation lemma rewriting `substTy ξ (.record fs)` to `mapFields (substTy ξ) fs`. -/
@[simp] theorem substTy_record (ξ : Nat → Ty) (fs : List (Label × Ty)) :
    substTy ξ (.record fs) = .record (mapFields (substTy ξ) fs) := by
  have hgo : ∀ gs, substTy.go ξ gs = mapFields (substTy ξ) gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, T⟩
        simp [substTy.go, mapFields, ih]
  simp [substTy, hgo]

/-- Single-variable type substitution `T[S/0]` replacing `tvar 0` by `S` and decrementing higher
type variables. -/
def substTy0 (S T : Ty) : Ty :=
  substTy (consEnv S Ty.tvar) T

/-- Helper for structural induction on `mapFields` with nested `Ty` recursion. -/
private theorem mapFields_renameTy_ext {r₁ r₂ : Nat → Nat}
    (fs : List (Label × Ty))
    (ih : ∀ p ∈ fs, renameTy r₁ p.2 = renameTy r₂ p.2) :
    mapFields (renameTy r₁) fs = mapFields (renameTy r₂) fs := by
  induction fs with
  | nil => rfl
  | cons p rest ihr =>
      rcases p with ⟨l, T⟩
      simp only [mapFields, List.cons.injEq, Prod.mk.injEq, true_and]
      exact ⟨ih (l, T) (List.Mem.head rest),
             ihr (fun q hq => ih q (List.Mem.tail _ hq))⟩

/-- Extensionality for `renameTy`. -/
theorem renameTy_ext {r₁ r₂ : Nat → Nat} (h : ∀ n, r₁ n = r₂ n) (T : Ty) :
    renameTy r₁ T = renameTy r₂ T := by
  match T with
  | .top | .nat | .bool => rfl
  | .tvar n => simp [renameTy, h n]
  | .arr S₁ S₂ => simp [renameTy, renameTy_ext h S₁, renameTy_ext h S₂]
  | .record fs =>
      simp only [renameTy_record, Ty.record.injEq]
      exact mapFields_renameTy_ext fs (fun p _ => renameTy_ext h p.2)
  | .allBound U B =>
      simp [renameTy, renameTy_ext h U, renameTy_ext (upRen_ext h) B]
  | .existsBound U B =>
      simp [renameTy, renameTy_ext h U, renameTy_ext (upRen_ext h) B]
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  · omega
  · omega
  · have hmem := List.sizeOf_lt_of_mem ‹_›
    have : sizeOf p.2 < sizeOf p := by cases p; simp; omega
    omega
  · omega
  · omega
  · omega
  · omega

/-- Renaming by `id` leaves any type unchanged. -/
theorem renameTy_id (T : Ty) : renameTy id T = T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ => simp [renameTy, renameTy_id S₁, renameTy_id S₂]
  | .record fs =>
      simp only [renameTy_record, Ty.record.injEq]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, renameTy id p.2 = p.2) → mapFields (renameTy id) gs = gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => renameTy_id p.2)
  | .allBound U B =>
      simp [renameTy, upRen_id, renameTy_id U, renameTy_id B]
  | .existsBound U B =>
      simp [renameTy, upRen_id, renameTy_id U, renameTy_id B]
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Composition of two type renamings. -/
theorem renameTy_comp (r₁ r₂ : Nat → Nat) (T : Ty) :
    renameTy r₁ (renameTy r₂ T) = renameTy (r₁ ∘ r₂) T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ => simp [renameTy, renameTy_comp r₁ r₂ S₁, renameTy_comp r₁ r₂ S₂]
  | .record fs =>
      simp only [renameTy_record, Ty.record.injEq, mapFields_comp]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, renameTy r₁ (renameTy r₂ p.2) = renameTy (r₁ ∘ r₂) p.2) →
          mapFields (renameTy r₁ ∘ renameTy r₂) gs = mapFields (renameTy (r₁ ∘ r₂)) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, Function.comp, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => renameTy_comp r₁ r₂ p.2)
  | .allBound U B =>
      simp [renameTy, upRen_comp, renameTy_comp r₁ r₂ U, renameTy_comp (upRen r₁) (upRen r₂) B]
  | .existsBound U B =>
      simp [renameTy, upRen_comp, renameTy_comp r₁ r₂ U, renameTy_comp (upRen r₁) (upRen r₂) B]
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Shifting by `0` leaves any type unchanged. -/
theorem shiftTy_zero (c : Nat) (T : Ty) : shiftTy 0 c T = T := by
  simp [shiftTy, shiftRen_zero, renameTy_id]

/-- Composing two shifts at the same cutoff adds their shift amounts. -/
theorem shiftTy_add (d₁ d₂ c : Nat) (T : Ty) :
    shiftTy d₁ c (shiftTy d₂ c T) = shiftTy (d₁ + d₂) c T := by
  simp [shiftTy, renameTy_comp, shiftRen_add]

/-- `shiftTy 1 0` equals `renameTy Nat.succ`. -/
theorem shiftTy_one_zero (T : Ty) : shiftTy 1 0 T = renameTy Nat.succ T := by
  simp [shiftTy, shiftRen_one_zero]

/-- Commutation of `renameTy (upRen r)` with `shiftTy 1 0`. -/
theorem renameTy_up_shiftTy1 (r : Nat → Nat) (T : Ty) :
    renameTy (upRen r) (shiftTy 1 0 T) = shiftTy 1 0 (renameTy r T) := by
  simp only [shiftTy_one_zero, renameTy_comp]
  apply renameTy_ext
  intro n
  rfl

/-- Extensionality for `upTySubst`. -/
theorem upTySubst_ext {ξ₁ ξ₂ : Nat → Ty} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ n, upTySubst ξ₁ n = upTySubst ξ₂ n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [upTySubst, h k]

/-- Lifting the identity substitution `Ty.tvar` yields `Ty.tvar`. -/
theorem upTySubst_id : upTySubst Ty.tvar = Ty.tvar := by
  funext n
  cases n with
  | zero => rfl
  | succ k => simp [upTySubst, shiftTy_one_zero, renameTy]

/-- Extensionality for `substTy`. -/
theorem substTy_ext {ξ₁ ξ₂ : Nat → Ty} (h : ∀ n, ξ₁ n = ξ₂ n) (T : Ty) :
    substTy ξ₁ T = substTy ξ₂ T := by
  match T with
  | .top | .nat | .bool => rfl
  | .tvar n => exact h n
  | .arr S₁ S₂ => simp [substTy, substTy_ext h S₁, substTy_ext h S₂]
  | .record fs =>
      simp only [substTy_record, Ty.record.injEq]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, substTy ξ₁ p.2 = substTy ξ₂ p.2) →
          mapFields (substTy ξ₁) gs = mapFields (substTy ξ₂) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => substTy_ext h p.2)
  | .allBound U B =>
      simp [substTy, substTy_ext h U, substTy_ext (upTySubst_ext h) B]
  | .existsBound U B =>
      simp [substTy, substTy_ext h U, substTy_ext (upTySubst_ext h) B]
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Substituting `Ty.tvar` leaves any type unchanged. -/
theorem substTy_id (T : Ty) : substTy Ty.tvar T = T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ => simp [substTy, substTy_id S₁, substTy_id S₂]
  | .record fs =>
      simp only [substTy_record, Ty.record.injEq]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, substTy Ty.tvar p.2 = p.2) → mapFields (substTy Ty.tvar) gs = gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => substTy_id p.2)
  | .allBound U B =>
      simp [substTy, upTySubst_id, substTy_id U, substTy_id B]
  | .existsBound U B =>
      simp [substTy, upTySubst_id, substTy_id U, substTy_id B]
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Renaming after substitution equals substitution with renamed images. -/
theorem renameTy_substTy (r : Nat → Nat) (ξ : Nat → Ty) (T : Ty) :
    renameTy r (substTy ξ T) = substTy (renameTy r ∘ ξ) T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ =>
      simp [renameTy, substTy, renameTy_substTy r ξ S₁, renameTy_substTy r ξ S₂]
  | .record fs =>
      simp only [renameTy_record, substTy_record, Ty.record.injEq, mapFields_comp]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, renameTy r (substTy ξ p.2) = substTy (renameTy r ∘ ξ) p.2) →
          mapFields (renameTy r ∘ substTy ξ) gs = mapFields (substTy (renameTy r ∘ ξ)) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, Function.comp, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => renameTy_substTy r ξ p.2)
  | .allBound U B =>
      have hup : ∀ n, renameTy (upRen r) (upTySubst ξ n) = upTySubst (renameTy r ∘ ξ) n := by
        intro n
        cases n with
        | zero => rfl
        | succ k => simp [upTySubst, renameTy_up_shiftTy1]
      simp only [renameTy, substTy, renameTy_substTy r ξ U,
        renameTy_substTy (upRen r) (upTySubst ξ) B, Ty.allBound.injEq, true_and]
      exact substTy_ext hup B
  | .existsBound U B =>
      have hup : ∀ n, renameTy (upRen r) (upTySubst ξ n) = upTySubst (renameTy r ∘ ξ) n := by
        intro n
        cases n with
        | zero => rfl
        | succ k => simp [upTySubst, renameTy_up_shiftTy1]
      simp only [renameTy, substTy, renameTy_substTy r ξ U,
        renameTy_substTy (upRen r) (upTySubst ξ) B, Ty.existsBound.injEq, true_and]
      exact substTy_ext hup B
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Substitution after renaming equals substitution composed with the renaming. -/
theorem substTy_renameTy (ξ : Nat → Ty) (r : Nat → Nat) (T : Ty) :
    substTy ξ (renameTy r T) = substTy (ξ ∘ r) T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ =>
      simp [renameTy, substTy, substTy_renameTy ξ r S₁, substTy_renameTy ξ r S₂]
  | .record fs =>
      simp only [renameTy_record, substTy_record, Ty.record.injEq, mapFields_comp]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, substTy ξ (renameTy r p.2) = substTy (ξ ∘ r) p.2) →
          mapFields (substTy ξ ∘ renameTy r) gs = mapFields (substTy (ξ ∘ r)) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, Function.comp, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => substTy_renameTy ξ r p.2)
  | .allBound U B =>
      have hup : ∀ n, upTySubst ξ (upRen r n) = upTySubst (ξ ∘ r) n := by
        intro n
        cases n <;> rfl
      simp only [renameTy, substTy, substTy_renameTy ξ r U,
        substTy_renameTy (upTySubst ξ) (upRen r) B, Ty.allBound.injEq, true_and]
      exact substTy_ext hup B
  | .existsBound U B =>
      have hup : ∀ n, upTySubst ξ (upRen r n) = upTySubst (ξ ∘ r) n := by
        intro n
        cases n <;> rfl
      simp only [renameTy, substTy, substTy_renameTy ξ r U,
        substTy_renameTy (upTySubst ξ) (upRen r) B, Ty.existsBound.injEq, true_and]
      exact substTy_ext hup B
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Commutation of `substTy (upTySubst ξ)` with `shiftTy 1 0`. -/
theorem substTy_up_shiftTy1 (ξ : Nat → Ty) (T : Ty) :
    substTy (upTySubst ξ) (shiftTy 1 0 T) = shiftTy 1 0 (substTy ξ T) := by
  rw [shiftTy_one_zero, substTy_renameTy, shiftTy_one_zero, renameTy_substTy]
  apply substTy_ext
  intro n
  simp [upTySubst, shiftTy_one_zero]

/-- Composition of two parallel type substitutions. -/
theorem substTy_comp (ξ₁ ξ₂ : Nat → Ty) (T : Ty) :
    substTy ξ₁ (substTy ξ₂ T) = substTy (substTy ξ₁ ∘ ξ₂) T := by
  match T with
  | .top | .nat | .bool | .tvar _ => rfl
  | .arr S₁ S₂ =>
      simp [substTy, substTy_comp ξ₁ ξ₂ S₁, substTy_comp ξ₁ ξ₂ S₂]
  | .record fs =>
      simp only [substTy_record, Ty.record.injEq, mapFields_comp]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, substTy ξ₁ (substTy ξ₂ p.2) = substTy (substTy ξ₁ ∘ ξ₂) p.2) →
          mapFields (substTy ξ₁ ∘ substTy ξ₂) gs = mapFields (substTy (substTy ξ₁ ∘ ξ₂)) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, Function.comp, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hgs (l, S) (List.Mem.head rest),
                   ih (fun q hq => hgs q (List.Mem.tail _ hq))⟩
      exact hrec fs (fun p _ => substTy_comp ξ₁ ξ₂ p.2)
  | .allBound U B =>
      have hup : ∀ n, substTy (upTySubst ξ₁) (upTySubst ξ₂ n) =
          upTySubst (substTy ξ₁ ∘ ξ₂) n := by
        intro n
        cases n with
        | zero => rfl
        | succ k => simp [upTySubst, substTy_up_shiftTy1]
      simp only [substTy, substTy_comp ξ₁ ξ₂ U,
        substTy_comp (upTySubst ξ₁) (upTySubst ξ₂) B, Ty.allBound.injEq, true_and]
      exact substTy_ext hup B
  | .existsBound U B =>
      have hup : ∀ n, substTy (upTySubst ξ₁) (upTySubst ξ₂ n) =
          upTySubst (substTy ξ₁ ∘ ξ₂) n := by
        intro n
        cases n with
        | zero => rfl
        | succ k => simp [upTySubst, substTy_up_shiftTy1]
      simp only [substTy, substTy_comp ξ₁ ξ₂ U,
        substTy_comp (upTySubst ξ₁) (upTySubst ξ₂) B, Ty.existsBound.injEq, true_and]
      exact substTy_ext hup B
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Substituting for `tvar 0` in a type shifted up by `1` cancels the shift. -/
theorem substTy0_shiftTy1 (S T : Ty) : substTy0 S (shiftTy 1 0 T) = T := by
  rw [substTy0, shiftTy_one_zero, substTy_renameTy]
  have h : consEnv S Ty.tvar ∘ Nat.succ = Ty.tvar := by
    funext n; rfl
  rw [h, substTy_id]

/-- Parallel type substitution distributes over single-variable substitution `substTy0`. -/
theorem substTy_substTy0 (ξ : Nat → Ty) (S T : Ty) :
    substTy ξ (substTy0 S T) = substTy0 (substTy ξ S) (substTy (upTySubst ξ) T) := by
  simp only [substTy0, substTy_comp]
  apply substTy_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [Function.comp, consEnv, upTySubst, substTy]
      exact (substTy0_shiftTy1 (substTy ξ S) (ξ k)).symm

/-- Shifting `substTy0 S T` upward by `1` commutes with single-variable substitution. -/
theorem shiftTy1_substTy0 (S T : Ty) :
    shiftTy 1 0 (substTy0 S T) = substTy0 (shiftTy 1 0 S) (shiftTy 1 1 T) := by
  simp only [substTy0, shiftTy_one_zero, renameTy_substTy]
  rw [shiftTy, substTy_renameTy]
  apply substTy_ext
  intro n
  cases n with
  | zero => simp [Function.comp, consEnv, shiftRen]
  | succ k =>
      have hne : ¬ (k + 1 < 1) := by omega
      simp [Function.comp, consEnv, shiftRen, hne, renameTy]

/-! ## Section 3: Type Contexts, Declarative `Sub`, and Algorithmic `AlgSub` -/

/-- Type-variable bound context `Δ = [B₀, B₁, ...]`, where `B_x` is the upper bound of type
variable `x` expressed in the outer context `Δ.drop (x + 1)`. -/
abbrev TyCtx := List Ty

/-- Look up the upper bound of type variable `x` inside context `Δ`, shifted by `x + 1` so that
every free variable in the returned bound is interpreted directly in `Δ`. Because every index in
`shiftTy (x + 1) 0 B` is strictly greater than `x`, bound lookup chains are strictly acyclic for
every `Δ : TyCtx`. -/
def lookupBound (Δ : TyCtx) (x : Nat) : Option Ty :=
  (Δ[x]?).map (shiftTy (x + 1) 0)

/-- Lookup of the innermost type variable `0` in `B :: Δ` returns `shiftTy 1 0 B`. -/
theorem lookupBound_cons_zero (B : Ty) (Δ : TyCtx) :
    lookupBound (B :: Δ) 0 = some (shiftTy 1 0 B) := rfl

/-- Lookup of `x + 1` in `B :: Δ` equals `lookupBound Δ x` shifted up by `1`. -/
theorem lookupBound_cons_succ (B : Ty) (Δ : TyCtx) (x : Nat) :
    lookupBound (B :: Δ) (x + 1) = (lookupBound Δ x).map (shiftTy 1 0) := by
  simp only [lookupBound, List.getElem?_cons_succ, Option.map_map]
  cases Δ[x]? with
  | none => rfl
  | some U =>
      simp only [Option.map_some, Function.comp, Option.some.injEq]
      rw [shiftTy_add]
      congr 1
      omega

/-- **Declarative Subtyping (`Sub Δ S T`)** for Kernel `F_<:` with structural records and bounded
existential types (Cardelli & Wegner 1985):
- `top`: `⊤` is the top type (`S <: ⊤`);
- `refl` & `trans`: explicit reflexivity and transitivity;
- `tvar`: bounded type variable promotion `x <: U` from `lookupBound Δ x = some U`;
- `arr`: **contravariant** in domain (`T₁ <: S₁`) and **covariant** in codomain (`S₂ <: T₂`);
- `record`: **width + depth + permutation** structural subtyping over first-match field lookup;
- `allBound`: **Kernel `F_<:`** identical-bound universal quantification;
- `existsBound`: **Kernel `F_<:`** identical-bound existential quantification. -/
inductive Sub : TyCtx → Ty → Ty → Prop where
  | top {Δ : TyCtx} {S : Ty} :
      Sub Δ S .top
  | refl {Δ : TyCtx} {S : Ty} :
      Sub Δ S S
  | trans {Δ : TyCtx} {S Q T : Ty} :
      Sub Δ S Q → Sub Δ Q T → Sub Δ S T
  | tvar {Δ : TyCtx} {x : Nat} {U : Ty} :
      lookupBound Δ x = some U → Sub Δ (.tvar x) U
  | arr {Δ : TyCtx} {S₁ S₂ T₁ T₂ : Ty} :
      Sub Δ T₁ S₁ → Sub Δ S₂ T₂ → Sub Δ (.arr S₁ S₂) (.arr T₁ T₂)
  | record {Δ : TyCtx} {fs₁ fs₂ : List (Label × Ty)} :
      (∀ l T, lookupTy fs₂ l = some T → ∃ S, lookupTy fs₁ l = some S) →
      (∀ l S T, lookupTy fs₁ l = some S → lookupTy fs₂ l = some T → Sub Δ S T) →
      Sub Δ (.record fs₁) (.record fs₂)
  | allBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      Sub (U :: Δ) S₂ T₂ → Sub Δ (.allBound U S₂) (.allBound U T₂)
  | existsBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      Sub (U :: Δ) S₂ T₂ → Sub Δ (.existsBound U S₂) (.existsBound U T₂)

/-- Convenience constructor for `Sub.record` from a single existential-and-subtyping witness. -/
theorem sub_record_mk {Δ : TyCtx} {fs₁ fs₂ : List (Label × Ty)}
    (h : ∀ l T, lookupTy fs₂ l = some T → ∃ S, lookupTy fs₁ l = some S ∧ Sub Δ S T) :
    Sub Δ (.record fs₁) (.record fs₂) := by
  apply Sub.record
  · intro l T hlook
    obtain ⟨S, hS, _⟩ := h l T hlook
    exact ⟨S, hS⟩
  · intro l S T hS hT
    obtain ⟨S', hS', hsub⟩ := h l T hT
    rw [hS, Option.some.injEq] at hS'
    subst hS'
    exact hsub

/-- **Record Width Subtyping (`sub_record_width`):** Appending extra fields `fs₂` to a record
produces a subtype of the original record `{fs₁ ++ fs₂} <: {fs₁}`. -/
theorem sub_record_width (Δ : TyCtx) (fs₁ fs₂ : List (Label × Ty)) :
    Sub Δ (.record (fs₁ ++ fs₂)) (.record fs₁) :=
  sub_record_mk (fun _ T hlook => ⟨T, lookupTy_append_left hlook, Sub.refl⟩)

/-- Pointwise relation on record field lists with identical label order. -/
inductive FieldsRel (R : Ty → Ty → Prop) : List (Label × Ty) → List (Label × Ty) → Prop where
  | nil : FieldsRel R [] []
  | cons {l : Label} {S T : Ty} {fs₁ fs₂ : List (Label × Ty)} :
      R S T → FieldsRel R fs₁ fs₂ → FieldsRel R ((l, S) :: fs₁) ((l, T) :: fs₂)

/-- **Record Depth Subtyping (`sub_record_depth`):** Pointwise subtyping on matching-label fields
yields record subtyping. -/
theorem sub_record_depth (Δ : TyCtx) {fs₁ fs₂ : List (Label × Ty)}
    (h : FieldsRel (Sub Δ) fs₁ fs₂) :
    Sub Δ (.record fs₁) (.record fs₂) := by
  apply sub_record_mk
  intro l T hlook
  induction h with
  | nil => simp [lookupTy] at hlook
  | @cons k S₁ T₂ _ _ hsub _ ih =>
      simp only [lookupTy] at hlook ⊢
      by_cases hkl : (k == l) = true
      · simp only [hkl, ↓reduceIte, Option.some.injEq] at hlook ⊢
        subst hlook
        exact ⟨S₁, rfl, hsub⟩
      · simp only [hkl, Bool.false_eq_true, ↓reduceIte] at hlook ⊢
        exact ih hlook

/-- **Record Permutation Subtyping (`sub_record_perm`):** Any two record types whose field lookups
agree on every label (in particular, any permutation of distinct-label fields) are mutual
subtypes. -/
theorem sub_record_perm (Δ : TyCtx) {fs₁ fs₂ : List (Label × Ty)}
    (h : ∀ l, lookupTy fs₁ l = lookupTy fs₂ l) :
    Sub Δ (.record fs₁) (.record fs₂) ∧ Sub Δ (.record fs₂) (.record fs₁) :=
  ⟨sub_record_mk (fun l T hlook => ⟨T, (h l).trans hlook, Sub.refl⟩),
   sub_record_mk (fun l T hlook => ⟨T, (h l).symm.trans hlook, Sub.refl⟩)⟩

/-- **Algorithmic Subtyping (`AlgSub Δ S T`)** for Kernel `F_<:` (syntax-directed, eliminating
explicit `S-Refl` on compound types and eliminating `S-Trans` completely). -/
inductive AlgSub : TyCtx → Ty → Ty → Prop where
  | top {Δ : TyCtx} {S : Ty} :
      AlgSub Δ S .top
  | nat {Δ : TyCtx} :
      AlgSub Δ .nat .nat
  | bool {Δ : TyCtx} :
      AlgSub Δ .bool .bool
  | tvarRefl {Δ : TyCtx} {x : Nat} :
      AlgSub Δ (.tvar x) (.tvar x)
  | tvarTrans {Δ : TyCtx} {x : Nat} {U T : Ty} :
      lookupBound Δ x = some U → AlgSub Δ U T → AlgSub Δ (.tvar x) T
  | arr {Δ : TyCtx} {S₁ S₂ T₁ T₂ : Ty} :
      AlgSub Δ T₁ S₁ → AlgSub Δ S₂ T₂ → AlgSub Δ (.arr S₁ S₂) (.arr T₁ T₂)
  | record {Δ : TyCtx} {fs₁ fs₂ : List (Label × Ty)} :
      (∀ l T, lookupTy fs₂ l = some T → ∃ S, lookupTy fs₁ l = some S) →
      (∀ l S T, lookupTy fs₁ l = some S → lookupTy fs₂ l = some T → AlgSub Δ S T) →
      AlgSub Δ (.record fs₁) (.record fs₂)
  | allBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      AlgSub (U :: Δ) S₂ T₂ → AlgSub Δ (.allBound U S₂) (.allBound U T₂)
  | existsBound {Δ : TyCtx} {U S₂ T₂ : Ty} :
      AlgSub (U :: Δ) S₂ T₂ → AlgSub Δ (.existsBound U S₂) (.existsBound U T₂)

/-! ## Section 4: Context-Relative Type Weight, Transitivity Elimination, and `algSub_iff_sub` -/

/-- Context-relative type weight computed against a weight environment `W : List Nat` assigning
each bound type variable `x` the weight of its upper bound. Because `W` is passed explicitly as a
`List Nat`, `tyWeightW` terminates by pure structural recursion on `T`. -/
def tyWeightW (W : List Nat) : Ty → Nat
  | .top             => 1
  | .nat             => 1
  | .bool            => 1
  | .tvar x          => (W[x]?.getD 0) + 1
  | .arr S T         => tyWeightW W S + tyWeightW W T + 1
  | .record fs       =>
      let rec go : List (Label × Ty) → Nat
        | [] => 0
        | (_, T) :: rest => tyWeightW W T + go rest
      go fs + 1
  | .allBound U T    => tyWeightW (tyWeightW W U :: W) T + 1
  | .existsBound U T => tyWeightW (tyWeightW W U :: W) T + 1

/-- Sum of `tyWeightW W` over a list of record fields. -/
def fieldsWeightW (W : List Nat) : List (Label × Ty) → Nat
  | [] => 0
  | (_, T) :: rest => tyWeightW W T + fieldsWeightW W rest

/-- Auxiliary equality connecting `tyWeightW`'s local record loop with `fieldsWeightW`. -/
theorem tyWeightW_record (W : List Nat) (fs : List (Label × Ty)) :
    tyWeightW W (.record fs) = fieldsWeightW W fs + 1 := by
  have hgo : ∀ gs, tyWeightW.go W gs = fieldsWeightW W gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨l, T⟩
        simp [tyWeightW.go, fieldsWeightW, ih]
  simp [tyWeightW, hgo]

/-- Weight environment for a type context `Δ`: each entry `B :: Δ'` records `tyWeightW (ctxWeights Δ') B`. -/
def ctxWeights : TyCtx → List Nat
  | []     => []
  | B :: Δ =>
      let W := ctxWeights Δ
      tyWeightW W B :: W

/-- Context-relative weight of type `T` in context `Δ`. -/
def tyWeight (Δ : TyCtx) (T : Ty) : Nat :=
  tyWeightW (ctxWeights Δ) T

/-- Every type has strictly positive weight (`≥ 1`). -/
theorem tyWeightW_pos (W : List Nat) (T : Ty) : 1 ≤ tyWeightW W T := by
  cases T <;> simp [tyWeightW]

/-- Every type has weight `≥ 1` in any context `Δ`. -/
theorem tyWeight_pos (Δ : TyCtx) (T : Ty) : 1 ≤ tyWeight Δ T :=
  tyWeightW_pos (ctxWeights Δ) T

/-- Every field type in a record has weight strictly smaller than the record's weight. -/
theorem tyWeightW_mem_lt (W : List Nat) {fs : List (Label × Ty)} {l : Label} {T : Ty}
    (h : (l, T) ∈ fs) : tyWeightW W T < tyWeightW W (.record fs) := by
  rw [tyWeightW_record]
  have hle : tyWeightW W T ≤ fieldsWeightW W fs := by
    induction fs with
    | nil => cases h
    | cons p rest ih =>
        rcases p with ⟨k, S⟩
        cases h with
        | head => simp [fieldsWeightW]
        | tail _ hm =>
            have := ih hm
            simp only [fieldsWeightW]
            omega
  omega

/-- Every looked-up field type has weight strictly smaller than the enclosing record type. -/
theorem tyWeight_lookupTy_lt (Δ : TyCtx) {fs : List (Label × Ty)} {l : Label} {T : Ty}
    (h : lookupTy fs l = some T) : tyWeight Δ T < tyWeight Δ (.record fs) :=
  tyWeightW_mem_lt (ctxWeights Δ) (lookupTy_mem h)

/-- `tyWeight` decreases strictly by `1` when entering a `∀α <: U. T` binder. -/
theorem tyWeight_allBound (Δ : TyCtx) (U T : Ty) :
    tyWeight Δ (.allBound U T) = tyWeight (U :: Δ) T + 1 := by
  simp [tyWeight, ctxWeights, tyWeightW]

/-- `tyWeight` decreases strictly by `1` when entering a `∃α <: U. T` binder. -/
theorem tyWeight_existsBound (Δ : TyCtx) (U T : Ty) :
    tyWeight Δ (.existsBound U T) = tyWeight (U :: Δ) T + 1 := by
  simp [tyWeight, ctxWeights, tyWeightW]

/-- Shifting a type across an inserted middle block of weights `ws` leaves `tyWeightW` invariant. -/
theorem tyWeightW_shift_mid (W₁ ws W₂ : List Nat) (T : Ty) :
    tyWeightW (W₁ ++ ws ++ W₂) (shiftTy ws.length W₁.length T) = tyWeightW (W₁ ++ W₂) T := by
  match T with
  | .top => rfl
  | .nat => rfl
  | .bool => rfl
  | .tvar x =>
      simp only [shiftTy, renameTy, shiftRen, tyWeightW]
      by_cases hx : x < W₁.length
      · simp only [hx, ↓reduceIte, List.append_assoc]
        rw [List.getElem?_append_left hx, List.getElem?_append_left hx]
      · simp only [hx, ↓reduceIte, List.append_assoc]
        have hge : W₁.length ≤ x := Nat.le_of_not_lt hx
        have hge2 : W₁.length ≤ x + ws.length := by omega
        rw [List.getElem?_append_right hge2, List.getElem?_append_right hge]
        have hge3 : ws.length ≤ x + ws.length - W₁.length := by omega
        rw [List.getElem?_append_right hge3]
        have heq : x + ws.length - W₁.length - ws.length = x - W₁.length := by omega
        rw [heq]
  | .arr S₁ S₂ =>
      simp only [shiftTy, renameTy, tyWeightW]
      rw [← shiftTy, ← shiftTy, tyWeightW_shift_mid W₁ ws W₂ S₁, tyWeightW_shift_mid W₁ ws W₂ S₂]
  | .record fs =>
      simp only [shiftTy, renameTy_record]
      rw [tyWeightW_record, tyWeightW_record]
      have hrec : ∀ (gs : List (Label × Ty)),
          (∀ p ∈ gs, tyWeightW (W₁ ++ ws ++ W₂) (shiftTy ws.length W₁.length p.2) =
            tyWeightW (W₁ ++ W₂) p.2) →
          fieldsWeightW (W₁ ++ ws ++ W₂) (mapFields (renameTy (shiftRen ws.length W₁.length)) gs) =
            fieldsWeightW (W₁ ++ W₂) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, S⟩
            simp only [mapFields, fieldsWeightW]
            have h1 := hgs (l, S) (List.Mem.head rest)
            have h2 := ih (fun q hq => hgs q (List.Mem.tail _ hq))
            simp only [shiftTy] at h1
            omega
      rw [hrec fs (fun p _ => tyWeightW_shift_mid W₁ ws W₂ p.2)]
  | .allBound U B =>
      simp only [shiftTy, renameTy, upRen_shiftRen, tyWeightW]
      have hU : tyWeightW (W₁ ++ ws ++ W₂) (renameTy (shiftRen ws.length W₁.length) U) =
          tyWeightW (W₁ ++ W₂) U := tyWeightW_shift_mid W₁ ws W₂ U
      rw [hU]
      have hB := tyWeightW_shift_mid (tyWeightW (W₁ ++ W₂) U :: W₁) ws W₂ B
      simpa [shiftTy, List.cons_append] using hB
  | .existsBound U B =>
      simp only [shiftTy, renameTy, upRen_shiftRen, tyWeightW]
      have hU : tyWeightW (W₁ ++ ws ++ W₂) (renameTy (shiftRen ws.length W₁.length) U) =
          tyWeightW (W₁ ++ W₂) U := tyWeightW_shift_mid W₁ ws W₂ U
      rw [hU]
      have hB := tyWeightW_shift_mid (tyWeightW (W₁ ++ W₂) U :: W₁) ws W₂ B
      simpa [shiftTy, List.cons_append] using hB
termination_by sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals (have hmem := List.sizeOf_lt_of_mem ‹_›; have : sizeOf p.2 < sizeOf p := (by cases p; simp; omega); omega)

/-- Prepending `ws` to `W` while shifting `T` upward by `ws.length` preserves `tyWeightW`. -/
theorem tyWeightW_shift_prefix (ws W : List Nat) (T : Ty) :
    tyWeightW (ws ++ W) (shiftTy ws.length 0 T) = tyWeightW W T := by
  simpa using tyWeightW_shift_mid [] ws W T

/-- Length of `ctxWeights Δ` equals `Δ.length`. -/
theorem ctxWeights_length (Δ : TyCtx) : (ctxWeights Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons B Δ' ih => simp [ctxWeights, ih]

/-- Dropping `k` entries from `ctxWeights Δ` equals `ctxWeights (Δ.drop k)`. -/
theorem ctxWeights_drop (Δ : TyCtx) (k : Nat) :
    (ctxWeights Δ).drop k = ctxWeights (Δ.drop k) := by
  induction Δ generalizing k with
  | nil => simp [ctxWeights]
  | cons B Δ' ih =>
      cases k with
      | zero => rfl
      | succ k' => simp [ctxWeights, ih]

/-- Entry `x` of `ctxWeights Δ` equals `tyWeight (Δ.drop (x + 1)) B` whenever `Δ[x]? = some B`. -/
theorem ctxWeights_getElem? (Δ : TyCtx) (x : Nat) (B : Ty) (h : Δ[x]? = some B) :
    (ctxWeights Δ)[x]? = some (tyWeight (Δ.drop (x + 1)) B) := by
  induction Δ generalizing x with
  | nil => simp at h
  | cons C Δ' ih =>
      cases x with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp [ctxWeights, tyWeight]
      | succ x' =>
          simp only [List.getElem?_cons_succ] at h
          simp only [ctxWeights, List.getElem?_cons_succ, List.drop_succ_cons]
          exact ih x' h

/-- **Key Termination Lemma (`tyWeight_lookupBound_lt`):** Promoting a type variable `tvar x` to
its context bound `U` (`lookupBound Δ x = some U`) strictly decreases `tyWeight Δ` by `1`. -/
theorem tyWeight_lookupBound_lt (Δ : TyCtx) {x : Nat} {U : Ty}
    (h : lookupBound Δ x = some U) : tyWeight Δ U < tyWeight Δ (.tvar x) := by
  simp only [lookupBound] at h
  cases hget : Δ[x]? with
  | none => simp [hget] at h
  | some B =>
      simp only [hget, Option.map_some, Option.some.injEq] at h
      subst h
      have hlen : x < Δ.length :=
        match Nat.lt_or_ge x Δ.length with
        | Or.inl hlt => hlt
        | Or.inr hge' => by
            rw [List.getElem?_eq_none hge'] at hget
            cases hget
      have hwget := ctxWeights_getElem? Δ x B hget
      have hsplit : ctxWeights Δ = (ctxWeights Δ).take (x + 1) ++ ctxWeights (Δ.drop (x + 1)) := by
        rw [← ctxWeights_drop, List.take_append_drop]
      have htake_len : ((ctxWeights Δ).take (x + 1)).length = x + 1 := by
        rw [List.length_take, ctxWeights_length]
        omega
      have hU : tyWeight Δ (shiftTy (x + 1) 0 B) = tyWeight (Δ.drop (x + 1)) B := by
        have hpre := tyWeightW_shift_prefix ((ctxWeights Δ).take (x + 1))
          (ctxWeights (Δ.drop (x + 1))) B
        rw [← hsplit, htake_len] at hpre
        exact hpre
      have hvar : tyWeight Δ (.tvar x) = tyWeight (Δ.drop (x + 1)) B + 1 := by
        simp [tyWeight, tyWeightW, hwget]
      omega

/-- **Admissibility of Reflexivity (`algSub_refl`):** Algorithmic subtyping is reflexive for every
type `S` and context `Δ`. -/
theorem algSub_refl (Δ : TyCtx) (S : Ty) : AlgSub Δ S S := by
  match S with
  | .top => exact AlgSub.top
  | .nat => exact AlgSub.nat
  | .bool => exact AlgSub.bool
  | .tvar _ => exact AlgSub.tvarRefl
  | .arr S₁ S₂ => exact AlgSub.arr (algSub_refl Δ S₁) (algSub_refl Δ S₂)
  | .record fs =>
      apply AlgSub.record
      · intro l T hlook
        exact ⟨T, hlook⟩
      · intro l S T hS hT
        rw [hS, Option.some.injEq] at hT
        subst hT
        exact algSub_refl Δ S
  | .allBound U B => exact AlgSub.allBound (algSub_refl (U :: Δ) B)
  | .existsBound U B => exact AlgSub.existsBound (algSub_refl (U :: Δ) B)
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hmem := List.sizeOf_lt_of_mem (lookupTy_mem hS)
    have hlt : sizeOf S < sizeOf (l, S) := by simp; omega
    omega

/-- Inner induction helper for transitivity elimination: given strong transitivity on all middle
types strictly lighter than `Q`, prove `AlgSub Δ S Q → AlgSub Δ Q T → AlgSub Δ S T`. -/
private theorem algSub_trans_aux (n : Nat)
    (ih : ∀ m, m < n → ∀ Δ S Q T, tyWeight Δ Q = m →
      AlgSub Δ S Q → AlgSub Δ Q T → AlgSub Δ S T) :
    ∀ {Δ S Q T}, tyWeight Δ Q = n → AlgSub Δ S Q → AlgSub Δ Q T → AlgSub Δ S T := by
  intro Δ S Q T hQ h1 h2
  induction h1 with
  | top =>
      cases h2 with
      | top => exact AlgSub.top
  | nat =>
      cases h2 with
      | top => exact AlgSub.top
      | nat => exact AlgSub.nat
  | bool =>
      cases h2 with
      | top => exact AlgSub.top
      | bool => exact AlgSub.bool
  | tvarRefl =>
      exact h2
  | tvarTrans hlook hU ihU =>
      exact AlgSub.tvarTrans hlook (ihU hQ h2)
  | @arr Δ' S₁ S₂ Q₁ Q₂ hTS₁ hST₂ _ _ =>
      cases h2 with
      | top => exact AlgSub.top
      | @arr _ _ _ T₁ T₂ hTQ₁ hQT₂ =>
          have hwQ₁ : tyWeight Δ' Q₁ < n := by
            rw [← hQ]; simp [tyWeight, tyWeightW]; omega
          have hwQ₂ : tyWeight Δ' Q₂ < n := by
            rw [← hQ]; simp [tyWeight, tyWeightW]; omega
          exact AlgSub.arr
            (ih _ hwQ₁ Δ' T₁ Q₁ S₁ rfl hTQ₁ hTS₁)
            (ih _ hwQ₂ Δ' S₂ Q₂ T₂ rfl hST₂ hQT₂)
  | @record Δ' fs₁ fs₂ hdom₁ hsub₁ _ =>
      cases h2 with
      | top => exact AlgSub.top
      | @record _ _ fs₃ hdom₂ hsub₂ =>
          apply AlgSub.record
          · intro l T₃ hlook₃
            obtain ⟨Q₂, hlook₂⟩ := hdom₂ l T₃ hlook₃
            exact hdom₁ l Q₂ hlook₂
          · intro l S₁ T₃ hlook₁ hlook₃
            obtain ⟨Q₂, hlook₂⟩ := hdom₂ l T₃ hlook₃
            have hS₁Q₂ : AlgSub Δ' S₁ Q₂ := hsub₁ l S₁ Q₂ hlook₁ hlook₂
            have hQ₂T₃ : AlgSub Δ' Q₂ T₃ := hsub₂ l Q₂ T₃ hlook₂ hlook₃
            have hwQ₂ : tyWeight Δ' Q₂ < n := by
              rw [← hQ]
              exact tyWeight_lookupTy_lt Δ' hlook₂
            exact ih _ hwQ₂ Δ' S₁ Q₂ T₃ rfl hS₁Q₂ hQ₂T₃
  | @allBound Δ' U S₂ Q₂ hbody₁ _ =>
      cases h2 with
      | top => exact AlgSub.top
      | @allBound _ _ _ T₂ hbody₂ =>
          have hwQ₂ : tyWeight (U :: Δ') Q₂ < n := by
            rw [← hQ, tyWeight_allBound]
            omega
          exact AlgSub.allBound (ih _ hwQ₂ (U :: Δ') S₂ Q₂ T₂ rfl hbody₁ hbody₂)
  | @existsBound Δ' U S₂ Q₂ hbody₁ _ =>
      cases h2 with
      | top => exact AlgSub.top
      | @existsBound _ _ _ T₂ hbody₂ =>
          have hwQ₂ : tyWeight (U :: Δ') Q₂ < n := by
            rw [← hQ, tyWeight_existsBound]
            omega
          exact AlgSub.existsBound (ih _ hwQ₂ (U :: Δ') S₂ Q₂ T₂ rfl hbody₁ hbody₂)

/-- **Admissibility of Transitivity (`algSub_trans`):** Algorithmic subtyping for Kernel `F_<:`
with records and existentials is transitive, proved by strong induction on `tyWeight Δ Q`. -/
theorem algSub_trans {Δ : TyCtx} {S Q T : Ty}
    (h1 : AlgSub Δ S Q) (h2 : AlgSub Δ Q T) : AlgSub Δ S T := by
  have hstrong : ∀ n, ∀ Δ S Q T, tyWeight Δ Q = n → AlgSub Δ S Q → AlgSub Δ Q T → AlgSub Δ S T := by
    intro n
    exact Nat.strongRecOn n (fun k ih => fun Δ S Q T hQ h1 h2 => algSub_trans_aux k ih hQ h1 h2)
  exact hstrong (tyWeight Δ Q) Δ S Q T rfl h1 h2

/-- Soundness of algorithmic subtyping relative to declarative subtyping. -/
theorem algSub_to_sub {Δ : TyCtx} {S T : Ty} (h : AlgSub Δ S T) : Sub Δ S T := by
  induction h with
  | top => exact Sub.top
  | nat => exact Sub.refl
  | bool => exact Sub.refl
  | tvarRefl => exact Sub.refl
  | tvarTrans hlook _ ih => exact Sub.trans (Sub.tvar hlook) ih
  | arr _ _ ih₁ ih₂ => exact Sub.arr ih₁ ih₂
  | record hdom _ ih => exact Sub.record hdom (fun l S T hS hT => ih l S T hS hT)
  | allBound _ ih => exact Sub.allBound ih
  | existsBound _ ih => exact Sub.existsBound ih

/-- Completeness of algorithmic subtyping relative to declarative subtyping (transitivity
elimination). -/
theorem sub_to_algSub {Δ : TyCtx} {S T : Ty} (h : Sub Δ S T) : AlgSub Δ S T := by
  induction h with
  | top => exact AlgSub.top
  | refl => exact algSub_refl _ _
  | trans _ _ ih₁ ih₂ => exact algSub_trans ih₁ ih₂
  | tvar hlook => exact AlgSub.tvarTrans hlook (algSub_refl _ _)
  | arr _ _ ih₁ ih₂ => exact AlgSub.arr ih₁ ih₂
  | record hdom _ ih => exact AlgSub.record hdom (fun l S T hS hT => ih l S T hS hT)
  | allBound _ ih => exact AlgSub.allBound ih
  | existsBound _ ih => exact AlgSub.existsBound ih

/-- **Flagship Theorem 1a (`algSub_iff_sub`):** Syntax-directed algorithmic subtyping `AlgSub`
(with no explicit `S-Refl` on compound types and no `S-Trans`) is equivalent to declarative
subtyping `Sub` for Kernel `F_<:` with records and existential types. -/
theorem algSub_iff_sub (Δ : TyCtx) (S T : Ty) : AlgSub Δ S T ↔ Sub Δ S T :=
  ⟨algSub_to_sub, sub_to_algSub⟩

/-! ### Subtyping Inversion and Disjointness Lemmas -/

/-- Only `⊤` is a supertype of `⊤`. -/
theorem sub_top_inv {Δ : TyCtx} {T : Ty} (h : Sub Δ .top T) : T = .top := by
  cases sub_to_algSub h
  rfl

/-- Inversion of function subtyping: contravariant in domain, covariant in codomain. -/
theorem sub_arr_inv {Δ : TyCtx} {S₁ S₂ T₁ T₂ : Ty}
    (h : Sub Δ (.arr S₁ S₂) (.arr T₁ T₂)) : Sub Δ T₁ S₁ ∧ Sub Δ S₂ T₂ := by
  cases sub_to_algSub h with
  | arr h1 h2 => exact ⟨algSub_to_sub h1, algSub_to_sub h2⟩

/-- Inversion of structural record subtyping. -/
theorem sub_record_inv {Δ : TyCtx} {fs₁ fs₂ : List (Label × Ty)}
    (h : Sub Δ (.record fs₁) (.record fs₂)) :
    ∀ l T, lookupTy fs₂ l = some T → ∃ S, lookupTy fs₁ l = some S ∧ Sub Δ S T := by
  cases sub_to_algSub h with
  | record hdom hsub =>
      intro l T hlook
      obtain ⟨S, hS⟩ := hdom l T hlook
      exact ⟨S, hS, algSub_to_sub (hsub l S T hS hlook)⟩

/-- Inversion of Kernel `F_<:` universal subtyping: bounds are identical and bodies are covariant. -/
theorem sub_all_inv {Δ : TyCtx} {U₁ S₂ U₂ T₂ : Ty}
    (h : Sub Δ (.allBound U₁ S₂) (.allBound U₂ T₂)) : U₁ = U₂ ∧ Sub (U₁ :: Δ) S₂ T₂ := by
  cases sub_to_algSub h with
  | allBound hbody => exact ⟨rfl, algSub_to_sub hbody⟩

/-- Inversion of Kernel `F_<:` existential subtyping: bounds are identical and bodies are
covariant. -/
theorem sub_exists_inv {Δ : TyCtx} {U₁ S₂ U₂ T₂ : Ty}
    (h : Sub Δ (.existsBound U₁ S₂) (.existsBound U₂ T₂)) : U₁ = U₂ ∧ Sub (U₁ :: Δ) S₂ T₂ := by
  cases sub_to_algSub h with
  | existsBound hbody => exact ⟨rfl, algSub_to_sub hbody⟩

/-- No non-`Nat` concrete type is a subtype of `Nat` (nor is `Nat` a subtype of a distinct
non-`Top` head constructor). -/
theorem sub_nat_head_inv {Δ : TyCtx} {S : Ty} (h : Sub Δ S .nat) :
    S = .nat ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | nat => exact Or.inl rfl
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- Every subtype of `Bool` is either `Bool` or a type variable. -/
theorem sub_bool_head_inv {Δ : TyCtx} {S : Ty} (h : Sub Δ S .bool) :
    S = .bool ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | bool => exact Or.inl rfl
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- Every subtype of an arrow `T₁ → T₂` is either an arrow or a type variable. -/
theorem sub_arr_head_inv {Δ : TyCtx} {S T₁ T₂ : Ty} (h : Sub Δ S (.arr T₁ T₂)) :
    (∃ S₁ S₂, S = .arr S₁ S₂) ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | arr _ _ => exact Or.inl ⟨_, _, rfl⟩
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- Every subtype of a record `{fs₂}` is either a record or a type variable. -/
theorem sub_record_head_inv {Δ : TyCtx} {S : Ty} {fs₂ : List (Label × Ty)}
    (h : Sub Δ S (.record fs₂)) :
    (∃ fs₁, S = .record fs₁) ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | record _ _ => exact Or.inl ⟨_, rfl⟩
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- Every subtype of a universal `∀α <: U. T` is either a universal or a type variable. -/
theorem sub_all_head_inv {Δ : TyCtx} {S U T : Ty} (h : Sub Δ S (.allBound U T)) :
    (∃ S₂, S = .allBound U S₂) ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | allBound _ => exact Or.inl ⟨_, rfl⟩
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- Every subtype of an existential `∃α <: U. T` is either an existential or a type variable. -/
theorem sub_exists_head_inv {Δ : TyCtx} {S U T : Ty} (h : Sub Δ S (.existsBound U T)) :
    (∃ S₂, S = .existsBound U S₂) ∨ ∃ x, S = .tvar x := by
  cases sub_to_algSub h with
  | existsBound _ => exact Or.inl ⟨_, rfl⟩
  | tvarTrans _ _ => exact Or.inr ⟨_, rfl⟩

/-- In the empty type context `[]`, a type variable is only a subtype of itself or `⊤`. -/
theorem sub_nil_tvar_inv {x : Nat} {T : Ty} (h : Sub [] (.tvar x) T) :
    T = .top ∨ T = .tvar x := by
  cases sub_to_algSub h with
  | top => exact Or.inl rfl
  | tvarRefl => exact Or.inr rfl
  | tvarTrans hlook _ => simp [lookupBound] at hlook

/-! ## Section 5: Renaming, Weakening, Type Substitution, and Narrowing for `Sub` -/

/-- A type-variable renaming `r` preserves bound lookups strictly from `Δ` to `Δ'`. -/
def RenBoundEq (Δ Δ' : TyCtx) (r : Nat → Nat) : Prop :=
  ∀ x U, lookupBound Δ x = some U → lookupBound Δ' (r x) = some (renameTy r U)

/-- Lifting a bound-preserving renaming under one type binder `B`. -/
theorem renBoundEq_up {Δ Δ' : TyCtx} {r : Nat → Nat} (h : RenBoundEq Δ Δ' r) (B : Ty) :
    RenBoundEq (B :: Δ) (renameTy r B :: Δ') (upRen r) := by
  intro x U hlook
  cases x with
  | zero =>
      simp only [upRen, lookupBound_cons_zero, Option.some.injEq] at hlook ⊢
      subst hlook
      exact (renameTy_up_shiftTy1 r B).symm
  | succ k =>
      simp only [lookupBound_cons_succ] at hlook
      cases hk : lookupBound Δ k with
      | none => simp [hk] at hlook
      | some V =>
          simp only [hk, Option.map_some, Option.some.injEq] at hlook
          subst hlook
          simp only [upRen, lookupBound_cons_succ, h k V hk, Option.map_some, Option.some.injEq]
          exact (renameTy_up_shiftTy1 r V).symm

/-- Subtyping is preserved by any bound-preserving type renaming. -/
theorem sub_rename {Δ Δ' : TyCtx} {r : Nat → Nat} {S T : Ty}
    (hr : RenBoundEq Δ Δ' r) (h : Sub Δ S T) : Sub Δ' (renameTy r S) (renameTy r T) := by
  induction h generalizing Δ' r with
  | top => exact Sub.top
  | refl => exact Sub.refl
  | trans _ _ ih₁ ih₂ => exact Sub.trans (ih₁ hr) (ih₂ hr)
  | tvar hlook => exact Sub.tvar (hr _ _ hlook)
  | arr _ _ ih₁ ih₂ => exact Sub.arr (ih₁ hr) (ih₂ hr)
  | @record _ fs₁ fs₂ hdom _ ih =>
      simp only [renameTy_record]
      apply sub_record_mk
      intro l T' hlook
      rw [lookupTy_mapFields] at hlook
      cases hget : lookupTy fs₂ l with
      | none => rw [hget] at hlook; cases hlook
      | some T₀ =>
          rw [hget] at hlook
          simp only [Option.map_some, Option.some.injEq] at hlook
          subst hlook
          obtain ⟨S₀, hS₀⟩ := hdom l T₀ hget
          exact ⟨renameTy r S₀, by rw [lookupTy_mapFields, hS₀]; rfl, ih l S₀ T₀ hS₀ hget hr⟩
  | allBound _ ih => exact Sub.allBound (ih (renBoundEq_up hr _))
  | existsBound _ ih => exact Sub.existsBound (ih (renBoundEq_up hr _))

/-- One-step context weakening for subtyping (`shiftTy 1 0`). -/
theorem sub_shift1 {Δ : TyCtx} {B S T : Ty} (h : Sub Δ S T) :
    Sub (B :: Δ) (shiftTy 1 0 S) (shiftTy 1 0 T) := by
  rw [shiftTy_one_zero, shiftTy_one_zero]
  apply sub_rename _ h
  intro x U hlook
  rw [lookupBound_cons_succ, hlook]
  simp [shiftTy_one_zero]

/-- Multi-step prefix weakening for subtyping: prepending `Δ₁` to `Δ₂` shifts types by
`Δ₁.length`. -/
theorem sub_weaken_prefix (Δ₁ : TyCtx) {Δ₂ : TyCtx} {S T : Ty} (h : Sub Δ₂ S T) :
    Sub (Δ₁ ++ Δ₂) (shiftTy Δ₁.length 0 S) (shiftTy Δ₁.length 0 T) := by
  induction Δ₁ with
  | nil => simpa [shiftTy_zero] using h
  | cons B rest ih =>
      have h1 : Sub (B :: (rest ++ Δ₂)) (shiftTy 1 0 (shiftTy rest.length 0 S))
          (shiftTy 1 0 (shiftTy rest.length 0 T)) := sub_shift1 ih
      rw [shiftTy_add, shiftTy_add] at h1
      simpa [Nat.add_comm] using h1

/-- A parallel type substitution `ξ` respects upper bounds from `Δ` to `Δ'`. -/
def SubstBound (Δ Δ' : TyCtx) (ξ : Nat → Ty) : Prop :=
  ∀ x U, lookupBound Δ x = some U → Sub Δ' (ξ x) (substTy ξ U)

/-- Lifting a bound-respecting parallel type substitution under one type binder `B`. -/
theorem substBound_up {Δ Δ' : TyCtx} {ξ : Nat → Ty} (h : SubstBound Δ Δ' ξ) (B : Ty) :
    SubstBound (B :: Δ) (substTy ξ B :: Δ') (upTySubst ξ) := by
  intro x U hlook
  cases x with
  | zero =>
      simp only [lookupBound_cons_zero, Option.some.injEq] at hlook
      subst hlook
      rw [substTy_up_shiftTy1]
      exact Sub.tvar (lookupBound_cons_zero (substTy ξ B) Δ')
  | succ k =>
      simp only [lookupBound_cons_succ] at hlook
      cases hk : lookupBound Δ k with
      | none => simp [hk] at hlook
      | some V =>
          simp only [hk, Option.map_some, Option.some.injEq] at hlook
          subst hlook
          rw [substTy_up_shiftTy1]
          exact sub_shift1 (h k V hk)

/-- Subtyping is preserved by any bound-respecting parallel type substitution. -/
theorem sub_subst {Δ Δ' : TyCtx} {ξ : Nat → Ty} {S T : Ty}
    (hξ : SubstBound Δ Δ' ξ) (h : Sub Δ S T) : Sub Δ' (substTy ξ S) (substTy ξ T) := by
  induction h generalizing Δ' ξ with
  | top => exact Sub.top
  | refl => exact Sub.refl
  | trans _ _ ih₁ ih₂ => exact Sub.trans (ih₁ hξ) (ih₂ hξ)
  | tvar hlook => exact hξ _ _ hlook
  | arr _ _ ih₁ ih₂ => exact Sub.arr (ih₁ hξ) (ih₂ hξ)
  | @record _ fs₁ fs₂ hdom _ ih =>
      simp only [substTy_record]
      apply sub_record_mk
      intro l T' hlook
      rw [lookupTy_mapFields] at hlook
      cases hget : lookupTy fs₂ l with
      | none => rw [hget] at hlook; cases hlook
      | some T₀ =>
          rw [hget] at hlook
          simp only [Option.map_some, Option.some.injEq] at hlook
          subst hlook
          obtain ⟨S₀, hS₀⟩ := hdom l T₀ hget
          exact ⟨substTy ξ S₀, by rw [lookupTy_mapFields, hS₀]; rfl, ih l S₀ T₀ hS₀ hget hξ⟩
  | allBound _ ih => exact Sub.allBound (ih (substBound_up hξ _))
  | existsBound _ ih => exact Sub.existsBound (ih (substBound_up hξ _))

/-- Single-type substitution `consEnv P Ty.tvar` respects bounds from `B :: Δ` to `Δ` whenever
`Sub Δ P B`. -/
theorem substBound_cons0 {Δ : TyCtx} {P B : Ty} (hP : Sub Δ P B) :
    SubstBound (B :: Δ) Δ (consEnv P Ty.tvar) := by
  intro x U hlook
  cases x with
  | zero =>
      simp only [lookupBound_cons_zero, Option.some.injEq] at hlook
      subst hlook
      change Sub Δ P (substTy0 P (shiftTy 1 0 B))
      rw [substTy0_shiftTy1]
      exact hP
  | succ k =>
      simp only [lookupBound_cons_succ] at hlook
      cases hk : lookupBound Δ k with
      | none => simp [hk] at hlook
      | some V =>
          simp only [hk, Option.map_some, Option.some.injEq] at hlook
          subst hlook
          change Sub Δ (.tvar k) (substTy0 P (shiftTy 1 0 V))
          rw [substTy0_shiftTy1]
          exact Sub.tvar hk

/-- **Single-Variable Type Substitution for Subtyping (`sub_substTy0`):**
If `Sub Δ P B` and `Sub (B :: Δ) S T`, then `Sub Δ (substTy0 P S) (substTy0 P T)`. -/
theorem sub_substTy0 {Δ : TyCtx} {P B S T : Ty}
    (hP : Sub Δ P B) (h : Sub (B :: Δ) S T) : Sub Δ (substTy0 P S) (substTy0 P T) :=
  sub_subst (substBound_cons0 hP) h

/-- Identity substitution `Ty.tvar` respects bounds under context narrowing `Δ₁ ++ Q :: Δ₂` to
`Δ₁ ++ P :: Δ₂` whenever `Sub Δ₂ P Q`. -/
theorem substBound_narrow (Δ₁ : TyCtx) {Δ₂ : TyCtx} {P Q : Ty} (hPQ : Sub Δ₂ P Q) :
    SubstBound (Δ₁ ++ Q :: Δ₂) (Δ₁ ++ P :: Δ₂) Ty.tvar := by
  intro x U hlook
  rw [substTy_id]
  by_cases hlt : x < Δ₁.length
  · have hget : (Δ₁ ++ P :: Δ₂)[x]? = (Δ₁ ++ Q :: Δ₂)[x]? := by
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    exact Sub.tvar (by simp only [lookupBound, hget]; exact hlook)
  · by_cases heq : x = Δ₁.length
    · subst heq
      have hQ : lookupBound (Δ₁ ++ Q :: Δ₂) Δ₁.length = some (shiftTy (Δ₁.length + 1) 0 Q) := by
        simp [lookupBound]
      have hP : lookupBound (Δ₁ ++ P :: Δ₂) Δ₁.length = some (shiftTy (Δ₁.length + 1) 0 P) := by
        simp [lookupBound]
      rw [hQ, Option.some.injEq] at hlook
      subst hlook
      have hstep1 : Sub (Δ₁ ++ P :: Δ₂) (.tvar Δ₁.length) (shiftTy (Δ₁.length + 1) 0 P) :=
        Sub.tvar hP
      have hstep2 : Sub ((Δ₁ ++ [P]) ++ Δ₂) (shiftTy (Δ₁ ++ [P]).length 0 P)
          (shiftTy (Δ₁ ++ [P]).length 0 Q) := sub_weaken_prefix (Δ₁ ++ [P]) hPQ
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at hstep2
      exact Sub.trans hstep1 hstep2
    · have hgt : Δ₁.length < x := by omega
      have hge : Δ₁.length ≤ x := Nat.le_of_lt hgt
      have hsub : x - Δ₁.length = (x - Δ₁.length - 1) + 1 := by omega
      have hget : (Δ₁ ++ P :: Δ₂)[x]? = (Δ₁ ++ Q :: Δ₂)[x]? := by
        rw [List.getElem?_append_right hge, List.getElem?_append_right hge, hsub]
        simp
      exact Sub.tvar (by simp only [lookupBound, hget]; exact hlook)

/-- **Subtyping Narrowing Lemma (`sub_narrow`):** Strengthening any type-variable upper bound
`α <: Q` in context `Δ₁ ++ Q :: Δ₂` to `α <: P` (where `Sub Δ₂ P Q`) preserves all subtyping
derivations. -/
theorem sub_narrow (Δ₁ : TyCtx) {Δ₂ : TyCtx} {P Q S T : Ty}
    (hPQ : Sub Δ₂ P Q) (h : Sub (Δ₁ ++ Q :: Δ₂) S T) : Sub (Δ₁ ++ P :: Δ₂) S T := by
  have hs := sub_subst (substBound_narrow Δ₁ hPQ) h
  simpa [substTy_id] using hs

/-- Algorithmic subtyping narrowing corollary via `algSub_iff_sub`. -/
theorem algSub_narrow (Δ₁ : TyCtx) {Δ₂ : TyCtx} {P Q S T : Ty}
    (hPQ : AlgSub Δ₂ P Q) (h : AlgSub (Δ₁ ++ Q :: Δ₂) S T) : AlgSub (Δ₁ ++ P :: Δ₂) S T :=
  sub_to_algSub (sub_narrow Δ₁ (algSub_to_sub hPQ) (algSub_to_sub h))

/-! ## Section 6: Computable Kernel `F_<:` Subtyping Decider (`decideSub`) -/

/-- Fuel-bounded computable subtyping decider for Kernel `F_<:` with records and existential types.
When called with `fuel ≥ tyWeight Δ S + tyWeight Δ T`, every recursive call strictly decreases
`tyWeight Δ S + tyWeight Δ T`, guaranteeing exact soundness and completeness. -/
def decideSubFuel : Nat → TyCtx → Ty → Ty → Bool
  | 0, _, _, _ => false
  | fuel + 1, Δ, S, T =>
      match T with
      | .top => true
      | .nat =>
          match S with
          | .nat => true
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U .nat
              | none => false
          | _ => false
      | .bool =>
          match S with
          | .bool => true
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U .bool
              | none => false
          | _ => false
      | .tvar y =>
          match S with
          | .tvar x =>
              if x == y then true
              else
                match lookupBound Δ x with
                | some U => decideSubFuel fuel Δ U (.tvar y)
                | none => false
          | _ => false
      | .arr T₁ T₂ =>
          match S with
          | .arr S₁ S₂ => decideSubFuel fuel Δ T₁ S₁ && decideSubFuel fuel Δ S₂ T₂
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U (.arr T₁ T₂)
              | none => false
          | _ => false
      | .record fs₂ =>
          match S with
          | .record fs₁ =>
              fs₂.all (fun p =>
                match lookupTy fs₂ p.1 with
                | some T' =>
                    match lookupTy fs₁ p.1 with
                    | some S' => decideSubFuel fuel Δ S' T'
                    | none => false
                | none => true)
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U (.record fs₂)
              | none => false
          | _ => false
      | .allBound U₂ T₂ =>
          match S with
          | .allBound U₁ S₂ =>
              decide (U₁ = U₂) && decideSubFuel fuel (U₁ :: Δ) S₂ T₂
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U (.allBound U₂ T₂)
              | none => false
          | _ => false
      | .existsBound U₂ T₂ =>
          match S with
          | .existsBound U₁ S₂ =>
              decide (U₁ = U₂) && decideSubFuel fuel (U₁ :: Δ) S₂ T₂
          | .tvar x =>
              match lookupBound Δ x with
              | some U => decideSubFuel fuel Δ U (.existsBound U₂ T₂)
              | none => false
          | _ => false

/-- **Computable Subtyping Decider (`decideSub`):** Decides Kernel `F_<:` subtyping `Sub Δ S T`
using the proved sufficient fuel budget `tyWeight Δ S + tyWeight Δ T`. -/
def decideSub (Δ : TyCtx) (S T : Ty) : Bool :=
  decideSubFuel (tyWeight Δ S + tyWeight Δ T) Δ S T

/-- Soundness of `decideSubFuel`: every `true` answer corresponds to an `AlgSub` derivation. -/
theorem decideSubFuel_sound (fuel : Nat) :
    ∀ (Δ : TyCtx) (S T : Ty), decideSubFuel fuel Δ S T = true → AlgSub Δ S T := by
  induction fuel with
  | zero =>
      intro Δ S T h
      simp [decideSubFuel] at h
  | succ fuel ih =>
      intro Δ S T h
      cases T with
      | top => exact AlgSub.top
      | nat =>
          cases S with
          | nat => exact AlgSub.nat
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U .nat h)
          | top | bool | arr _ _ | record _ | allBound _ _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | bool =>
          cases S with
          | bool => exact AlgSub.bool
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U .bool h)
          | top | nat | arr _ _ | record _ | allBound _ _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | tvar y =>
          cases S with
          | tvar x =>
              simp only [decideSubFuel] at h
              by_cases hxy : (x == y) = true
              · have heq : x = y := beq_iff_eq.mp hxy
                subst heq
                exact AlgSub.tvarRefl
              · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
                cases hlook : lookupBound Δ x with
                | none => simp [hlook] at h
                | some U =>
                    simp only [hlook] at h
                    exact AlgSub.tvarTrans hlook (ih Δ U (.tvar y) h)
          | top | nat | bool | arr _ _ | record _ | allBound _ _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | arr T₁ T₂ =>
          cases S with
          | arr S₁ S₂ =>
              simp only [decideSubFuel, Bool.and_eq_true] at h
              exact AlgSub.arr (ih Δ T₁ S₁ h.1) (ih Δ S₂ T₂ h.2)
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U (.arr T₁ T₂) h)
          | top | nat | bool | record _ | allBound _ _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | record fs₂ =>
          cases S with
          | record fs₁ =>
              simp only [decideSubFuel, List.all_eq_true] at h
              apply AlgSub.record
              · intro l T' hlook₂
                have hmem : (l, T') ∈ fs₂ := lookupTy_mem hlook₂
                have hp := h (l, T') hmem
                simp only [hlook₂] at hp
                cases hlook₁ : lookupTy fs₁ l with
                | none => simp [hlook₁] at hp
                | some S' => exact ⟨S', rfl⟩
              · intro l S' T' hlook₁ hlook₂
                have hmem : (l, T') ∈ fs₂ := lookupTy_mem hlook₂
                have hp := h (l, T') hmem
                simp only [hlook₂, hlook₁] at hp
                exact ih Δ S' T' hp
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U (.record fs₂) h)
          | top | nat | bool | arr _ _ | allBound _ _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | allBound U₂ T₂ =>
          cases S with
          | allBound U₁ S₂ =>
              simp only [decideSubFuel, Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨hU, hbody⟩
              subst hU
              exact AlgSub.allBound (ih (U₁ :: Δ) S₂ T₂ hbody)
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U (.allBound U₂ T₂) h)
          | top | nat | bool | arr _ _ | record _ | existsBound _ _ =>
              simp [decideSubFuel] at h
      | existsBound U₂ T₂ =>
          cases S with
          | existsBound U₁ S₂ =>
              simp only [decideSubFuel, Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨hU, hbody⟩
              subst hU
              exact AlgSub.existsBound (ih (U₁ :: Δ) S₂ T₂ hbody)
          | tvar x =>
              simp only [decideSubFuel] at h
              cases hlook : lookupBound Δ x with
              | none => simp [hlook] at h
              | some U =>
                  simp only [hlook] at h
                  exact AlgSub.tvarTrans hlook (ih Δ U (.existsBound U₂ T₂) h)
          | top | nat | bool | arr _ _ | record _ | allBound _ _ =>
              simp [decideSubFuel] at h

/-- Completeness of `decideSubFuel` whenever `fuel ≥ tyWeight Δ S + tyWeight Δ T`. -/
theorem decideSubFuel_complete {Δ : TyCtx} {S T : Ty} (h : AlgSub Δ S T) :
    ∀ fuel, tyWeight Δ S + tyWeight Δ T ≤ fuel → decideSubFuel fuel Δ S T = true := by
  induction h with
  | top =>
      rename_i Δ' S'
      intro fuel hfuel
      have hpos : 1 ≤ tyWeight Δ' S' := tyWeight_pos Δ' S'
      cases fuel with
      | zero => simp [tyWeight, tyWeightW] at hfuel
      | succ fuel' => simp [decideSubFuel]
  | nat =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [tyWeight, tyWeightW] at hfuel
      | succ fuel' => simp [decideSubFuel]
  | bool =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [tyWeight, tyWeightW] at hfuel
      | succ fuel' => simp [decideSubFuel]
  | tvarRefl =>
      rename_i Δ' x
      intro fuel hfuel
      have hpos : 1 ≤ tyWeight Δ' (.tvar x) := tyWeight_pos Δ' (.tvar x)
      cases fuel with
      | zero => omega
      | succ fuel' => simp [decideSubFuel]
  | tvarTrans hlook hU ih =>
      rename_i Δ' x U T'
      intro fuel hfuel
      have hlt : tyWeight Δ' U < tyWeight Δ' (.tvar x) := tyWeight_lookupBound_lt Δ' hlook
      cases fuel with
      | zero =>
          have hpos := tyWeight_pos Δ' T'
          omega
      | succ fuel' =>
          have hsub : tyWeight Δ' U + tyWeight Δ' T' ≤ fuel' := by omega
          cases T' with
          | top => simp [decideSubFuel]
          | nat => simp [decideSubFuel, hlook, ih fuel' hsub]
          | bool => simp [decideSubFuel, hlook, ih fuel' hsub]
          | tvar y =>
              simp only [decideSubFuel]
              by_cases hxy : (x == y) = true
              · simp [hxy]
              · simp [hxy, hlook, ih fuel' hsub]
          | arr T₁ T₂ => simp [decideSubFuel, hlook, ih fuel' hsub]
          | record fs₂ => simp [decideSubFuel, hlook, ih fuel' hsub]
          | allBound U₂ T₂ => simp [decideSubFuel, hlook, ih fuel' hsub]
          | existsBound U₂ T₂ => simp [decideSubFuel, hlook, ih fuel' hsub]
  | arr h1 h2 ih₁ ih₂ =>
      rename_i Δ' S₁ S₂ T₁ T₂
      intro fuel hfuel
      cases fuel with
      | zero =>
          have hpos := tyWeight_pos Δ' (.arr S₁ S₂)
          omega
      | succ fuel' =>
          have hw1 : tyWeight Δ' T₁ + tyWeight Δ' S₁ ≤ fuel' := by
            simp only [tyWeight, tyWeightW] at hfuel ⊢; omega
          have hw2 : tyWeight Δ' S₂ + tyWeight Δ' T₂ ≤ fuel' := by
            simp only [tyWeight, tyWeightW] at hfuel ⊢; omega
          simp [decideSubFuel, ih₁ fuel' hw1, ih₂ fuel' hw2]
  | @record Δ' fs₁ fs₂ hdom _ ih =>
      intro fuel hfuel
      cases fuel with
      | zero =>
          have hpos := tyWeight_pos Δ' (.record fs₁)
          omega
      | succ fuel' =>
          simp only [decideSubFuel, List.all_eq_true]
          intro p _
          cases hlook₂ : lookupTy fs₂ p.1 with
          | none => rfl
          | some T' =>
              obtain ⟨S', hlook₁⟩ := hdom p.1 T' hlook₂
              have hwS : tyWeight Δ' S' < tyWeight Δ' (.record fs₁) :=
                tyWeight_lookupTy_lt Δ' hlook₁
              have hwT : tyWeight Δ' T' < tyWeight Δ' (.record fs₂) :=
                tyWeight_lookupTy_lt Δ' hlook₂
              have hsub : tyWeight Δ' S' + tyWeight Δ' T' ≤ fuel' := by omega
              simp only [hlook₁]
              exact ih p.1 S' T' hlook₁ hlook₂ fuel' hsub
  | allBound hbody ih =>
      rename_i Δ' U S₂ T₂
      intro fuel hfuel
      cases fuel with
      | zero =>
          have hpos := tyWeight_pos Δ' (.allBound U S₂)
          omega
      | succ fuel' =>
          have hsub : tyWeight (U :: Δ') S₂ + tyWeight (U :: Δ') T₂ ≤ fuel' := by
            rw [tyWeight_allBound, tyWeight_allBound] at hfuel
            omega
          simp [decideSubFuel, ih fuel' hsub]
  | existsBound hbody ih =>
      rename_i Δ' U S₂ T₂
      intro fuel hfuel
      cases fuel with
      | zero =>
          have hpos := tyWeight_pos Δ' (.existsBound U S₂)
          omega
      | succ fuel' =>
          have hsub : tyWeight (U :: Δ') S₂ + tyWeight (U :: Δ') T₂ ≤ fuel' := by
            rw [tyWeight_existsBound, tyWeight_existsBound] at hfuel
            omega
          simp [decideSubFuel, ih fuel' hsub]

/-- **Flagship Theorem 1b (`decideSub_iff_sub`):** The computable function `decideSub Δ S T`
decides declarative Kernel `F_<:` subtyping `Sub Δ S T` soundly and completely (contrasting with
Pierce 1994's undecidability of full `F_<:`). -/
theorem decideSub_iff_sub (Δ : TyCtx) (S T : Ty) : decideSub Δ S T = true ↔ Sub Δ S T := by
  constructor
  · intro h
    exact algSub_to_sub (decideSubFuel_sound _ Δ S T h)
  · intro h
    exact decideSubFuel_complete (sub_to_algSub h) _ (Nat.le_refl _)

/-- Computable `Decidable` instance for `Sub Δ S T` via `decideSub`. -/
instance instDecidableSub (Δ : TyCtx) (S T : Ty) : Decidable (Sub Δ S T) :=
  if h : decideSub Δ S T = true then
    isTrue ((decideSub_iff_sub Δ S T).mp h)
  else
    isFalse (fun hs => h ((decideSub_iff_sub Δ S T).mpr hs))

/-- Computable `Decidable` instance for `AlgSub Δ S T` via `decideSub` and `algSub_iff_sub`. -/
instance instDecidableAlgSub (Δ : TyCtx) (S T : Ty) : Decidable (AlgSub Δ S T) :=
  if h : decideSub Δ S T = true then
    isTrue (sub_to_algSub ((decideSub_iff_sub Δ S T).mp h))
  else
    isFalse (fun hs => h ((decideSub_iff_sub Δ S T).mpr (algSub_to_sub hs)))

end PNP.CW85SubtypingAndRecordsCore
