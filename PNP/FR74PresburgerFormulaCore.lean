/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Presburger Arithmetic Syntax, Quantifier-Reuse Macros, and Clocked Machine Model

This module establishes the first-order syntax, standard-model semantics over `ℕ`,
bit-length size and quantifier-depth measures, prefix-free binary encoding, universal-quantifier
formula-reuse combinators, and a concrete two-tape clocked nondeterministic/deterministic
Turing machine model (`FR74Machine`) for the super-exponential complexity lower bound of
Michael J. Fischer and Michael O. Rabin, *"Super-Exponential Complexity of Presburger
Arithmetic"*, *Complexity of Computation* (SIAM–AMS Proceedings, Vol. 7, ed. Richard M. Karp),
pp. 27–41 (1974), reprinted in *Quantifier Elimination and Cylindrical Algebraic Decomposition*,
Texts and Monographs in Symbolic Computation, Springer Vienna, pp. 122–135 (1998),
`doi:10.1007/978-3-7091-9459-1_5`.

## Main Components

1. **Presburger Syntax and Semantics (`PreTerm`, `PreForm`, `evalTerm`, `evalForm`):**
   Terms built from `0`, `1`, variables `var v`, and addition `+`; formulas built from `=`, `<`,
   `¬`, `∧`, `∨`, `→`, `∃`, and `∀`, evaluated over `(ℕ, 0, 1, +, =, <)`.
2. **Size, Depth, Free Variables, and Substitution (`termSize`, `formSize`, `quantDepth`):**
   Exact AST/bit-length size counting `Nat.log 2 v + 1` per variable occurrence, free-variable
   congruence (`evalForm_congr`), closed sentences (`IsClosed`), and capture-safe substitution.
3. **Universal-Quantifier Formula-Reuse Macros (`reuseVar2`, `reuseTuple`):**
   The core Fischer–Rabin abbreviation `∀ x, (x = t₁ ∨ x = t₂) → φ` (and its multi-variable
   tuple generalization), which evaluates `φ` at multiple argument tuples while keeping the
   textual occurrence count of `φ` at strictly one.
4. **Prefix-Free Binary Encoding (`encodeTerm`, `encodeForm`) and `eqConstBits`:**
   Injective Polish-notation binary encoding over `List Bool` with linear equivalence to
   `formSize`, together with an `O(log n)`-size binary constant-equality formula using only
   variables `0` and `1` via shadowing.
5. **Clocked Two-Tape Machine Model (`FR74Machine`, `AcceptsInTime`, `InNTIME`, `InDTIME`):**
   Concrete two-tape nondeterministic and deterministic Turing machines over `{blank, bit0, bit1}`
   with semi-infinite tapes, step-bounded acceptance, head-position bounds, prefix-tape agreement,
   and token-stream binary machine encoding (`encodeMachine`, `encodeDiagInput`).
-/

namespace PNP.FR74Presburger

/-! ## Section 1: First-Order Presburger Syntax and Semantics -/

/-- First-order terms in the language of Presburger arithmetic `(ℕ, 0, 1, +)`. -/
inductive PreTerm : Type
  | zero : PreTerm
  | one : PreTerm
  | var : Nat → PreTerm
  | add : PreTerm → PreTerm → PreTerm
  deriving DecidableEq, Repr

/-- First-order formulas in the language of Presburger arithmetic `(ℕ, 0, 1, +, =, <)`. -/
inductive PreForm : Type
  | eq : PreTerm → PreTerm → PreForm
  | lt : PreTerm → PreTerm → PreForm
  | not : PreForm → PreForm
  | and : PreForm → PreForm → PreForm
  | or : PreForm → PreForm → PreForm
  | imp : PreForm → PreForm → PreForm
  | ex : Nat → PreForm → PreForm
  | all : Nat → PreForm → PreForm
  deriving DecidableEq, Repr

/-- Standard-model evaluation of a Presburger term under variable assignment `ρ : Nat → Nat`. -/
def evalTerm (ρ : Nat → Nat) : PreTerm → Nat
  | .zero => 0
  | .one => 1
  | .var v => ρ v
  | .add s t => evalTerm ρ s + evalTerm ρ t

/-- Update a variable assignment `ρ` at variable index `v` with value `a`. -/
def envUpdate (ρ : Nat → Nat) (v a : Nat) : Nat → Nat :=
  fun u => if u = v then a else ρ u

/-- Updating `v` and immediately reading `v` returns the updated value. -/
@[simp] theorem envUpdate_same (ρ : Nat → Nat) (v a : Nat) :
    envUpdate ρ v a v = a := by
  simp [envUpdate]

/-- Updating `v` leaves any distinct variable `u ≠ v` unchanged. -/
@[simp] theorem envUpdate_ne (ρ : Nat → Nat) {v u : Nat} (a : Nat) (h : u ≠ v) :
    envUpdate ρ v a u = ρ u := by
  simp [envUpdate, h]

/-- Standard-model evaluation of a Presburger formula over `(ℕ, +)` under assignment `ρ`. -/
def evalForm : PreForm → (Nat → Nat) → Prop
  | .eq s t, ρ => evalTerm ρ s = evalTerm ρ t
  | .lt s t, ρ => evalTerm ρ s < evalTerm ρ t
  | .not φ, ρ => ¬ evalForm φ ρ
  | .and φ ψ, ρ => evalForm φ ρ ∧ evalForm ψ ρ
  | .or φ ψ, ρ => evalForm φ ρ ∨ evalForm ψ ρ
  | .imp φ ψ, ρ => evalForm φ ρ → evalForm ψ ρ
  | .ex v φ, ρ => ∃ a : Nat, evalForm φ (envUpdate ρ v a)
  | .all v φ, ρ => ∀ a : Nat, evalForm φ (envUpdate ρ v a)

/-- Convenience constructor for the tautology `0 = 0`. -/
def formTrue : PreForm := .eq .zero .zero

/-- Convenience constructor for the contradiction `0 < 0`. -/
def formFalse : PreForm := .lt .zero .zero

/-- Convenience constructor for the numeral `2` as `1 + 1`. -/
def termTwo : PreTerm := .add .one .one

/-- `formTrue` evaluates to `True` under every assignment. -/
@[simp] theorem evalForm_formTrue (ρ : Nat → Nat) : evalForm formTrue ρ ↔ True := by
  simp [formTrue, evalForm, evalTerm]

/-- `formFalse` evaluates to `False` under every assignment. -/
@[simp] theorem evalForm_formFalse (ρ : Nat → Nat) : evalForm formFalse ρ ↔ False := by
  simp [formFalse, evalForm, evalTerm]

/-- Conjunction of a list of formulas, defaulting to `formTrue` on the empty list. -/
def bigAnd : List PreForm → PreForm
  | [] => formTrue
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (bigAnd (ψ :: rest))

/-- Disjunction of a list of formulas, defaulting to `formFalse` on the empty list. -/
def bigOr : List PreForm → PreForm
  | [] => formFalse
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (bigOr (ψ :: rest))

/-- `bigAnd` holds iff every formula in the list holds. -/
theorem evalForm_bigAnd (fs : List PreForm) (ρ : Nat → Nat) :
    evalForm (bigAnd fs) ρ ↔ ∀ φ ∈ fs, evalForm φ ρ := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [bigAnd]
    | cons ψ tail =>
      simp only [bigAnd, evalForm]
      rw [ih]
      constructor
      · intro ⟨h1, h2⟩ χ hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h1
        · exact h2 χ hrest
      · intro h
        exact ⟨h φ (by simp), fun χ hmem => h χ (List.mem_cons_of_mem φ hmem)⟩

/-- `bigOr` holds iff some formula in the list holds. -/
theorem evalForm_bigOr (fs : List PreForm) (ρ : Nat → Nat) :
    evalForm (bigOr fs) ρ ↔ ∃ φ ∈ fs, evalForm φ ρ := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [bigOr]
    | cons ψ tail =>
      simp only [bigOr, evalForm]
      rw [ih]
      constructor
      · rintro (h1 | ⟨χ, hmem, hχ⟩)
        · exact ⟨φ, by simp, h1⟩
        · exact ⟨χ, List.mem_cons_of_mem φ hmem, hχ⟩
      · rintro ⟨χ, hmem, hχ⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact Or.inl hχ
        · exact Or.inr ⟨χ, hrest, hχ⟩

/-- Nested existential quantification over a list of variable indices. -/
def exList : List Nat → PreForm → PreForm
  | [], φ => φ
  | v :: vs, φ => .ex v (exList vs φ)

/-- Nested universal quantification over a list of variable indices. -/
def allList : List Nat → PreForm → PreForm
  | [], φ => φ
  | v :: vs, φ => .all v (allList vs φ)

/-! ## Section 2: Free Variables, Sentences, Size, Quantifier Depth, and Substitution -/

/-- Set of variable indices occurring in a Presburger term. -/
def termVars : PreTerm → Finset Nat
  | .zero => ∅
  | .one => ∅
  | .var v => {v}
  | .add s t => termVars s ∪ termVars t

/-- Set of free variable indices in a Presburger formula. -/
def freeVars : PreForm → Finset Nat
  | .eq s t => termVars s ∪ termVars t
  | .lt s t => termVars s ∪ termVars t
  | .not φ => freeVars φ
  | .and φ ψ => freeVars φ ∪ freeVars ψ
  | .or φ ψ => freeVars φ ∪ freeVars ψ
  | .imp φ ψ => freeVars φ ∪ freeVars ψ
  | .ex v φ => (freeVars φ).erase v
  | .all v φ => (freeVars φ).erase v

/-- A Presburger formula is a closed sentence iff it has no free variables. -/
def IsClosed (φ : PreForm) : Prop := freeVars φ = ∅

/-- Standard-model truth of a Presburger formula in `(ℕ, +)` (evaluated at the zero assignment). -/
def PresburgerTruth (φ : PreForm) : Prop := evalForm φ (fun _ => 0)

/-- Term evaluation depends only on the assignment values at variables occurring in the term. -/
theorem evalTerm_congr {t : PreTerm} {ρ₁ ρ₂ : Nat → Nat}
    (h : ∀ v ∈ termVars t, ρ₁ v = ρ₂ v) :
    evalTerm ρ₁ t = evalTerm ρ₂ t := by
  induction t with
  | zero => rfl
  | one => rfl
  | var v => exact h v (by simp [termVars])
  | add s t ihs iht =>
    simp only [evalTerm]
    rw [ihs (fun v hv => h v (by simp [termVars, hv])),
        iht (fun v hv => h v (by simp [termVars, hv]))]

/-- Formula evaluation depends only on the assignment values at free variables of the formula. -/
theorem evalForm_congr {φ : PreForm} {ρ₁ ρ₂ : Nat → Nat}
    (h : ∀ v ∈ freeVars φ, ρ₁ v = ρ₂ v) :
    evalForm φ ρ₁ ↔ evalForm φ ρ₂ := by
  induction φ generalizing ρ₁ ρ₂ with
  | eq s t =>
    simp only [evalForm]
    rw [evalTerm_congr (fun v hv => h v (by simp [freeVars, hv])),
        evalTerm_congr (fun v hv => h v (by simp [freeVars, hv]))]
  | lt s t =>
    simp only [evalForm]
    rw [evalTerm_congr (fun v hv => h v (by simp [freeVars, hv])),
        evalTerm_congr (fun v hv => h v (by simp [freeVars, hv]))]
  | not φ ih =>
    simp only [evalForm]
    exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    simp only [evalForm]
    exact and_congr (ihφ (fun v hv => h v (by simp [freeVars, hv])))
      (ihψ (fun v hv => h v (by simp [freeVars, hv])))
  | or φ ψ ihφ ihψ =>
    simp only [evalForm]
    exact or_congr (ihφ (fun v hv => h v (by simp [freeVars, hv])))
      (ihψ (fun v hv => h v (by simp [freeVars, hv])))
  | imp φ ψ ihφ ihψ =>
    simp only [evalForm]
    exact imp_congr (ihφ (fun v hv => h v (by simp [freeVars, hv])))
      (ihψ (fun v hv => h v (by simp [freeVars, hv])))
  | ex v φ ih =>
    simp only [evalForm]
    refine exists_congr (fun a => ih (fun u hu => ?_))
    by_cases huv : u = v
    · subst huv; simp
    · simp only [envUpdate_ne _ _ huv]
      exact h u (by simp [freeVars, huv, hu])
  | all v φ ih =>
    simp only [evalForm]
    refine forall_congr' (fun a => ih (fun u hu => ?_))
    by_cases huv : u = v
    · subst huv; simp
    · simp only [envUpdate_ne _ _ huv]
      exact h u (by simp [freeVars, huv, hu])

/-- Every closed Presburger sentence has the same truth value under every assignment. -/
theorem evalForm_closed_iff {φ : PreForm} (hcl : IsClosed φ) (ρ : Nat → Nat) :
    evalForm φ ρ ↔ PresburgerTruth φ :=
  evalForm_congr (fun v hv => by rw [hcl] at hv; exact absurd hv (Finset.notMem_empty v))

/-- Binary bit-length of a natural number (`Nat.log 2 n + 1`, so `natBitLen 0 = 1`). -/
def natBitLen (n : Nat) : Nat := Nat.log 2 n + 1

/-- Exact AST/bit-length size of a Presburger term. -/
def termSize : PreTerm → Nat
  | .zero => 1
  | .one => 1
  | .var v => 1 + natBitLen v
  | .add s t => 1 + termSize s + termSize t

/-- Exact AST/bit-length size of a Presburger formula. -/
def formSize : PreForm → Nat
  | .eq s t => 1 + termSize s + termSize t
  | .lt s t => 1 + termSize s + termSize t
  | .not φ => 1 + formSize φ
  | .and φ ψ => 1 + formSize φ + formSize ψ
  | .or φ ψ => 1 + formSize φ + formSize ψ
  | .imp φ ψ => 1 + formSize φ + formSize ψ
  | .ex v φ => 1 + natBitLen v + formSize φ
  | .all v φ => 1 + natBitLen v + formSize φ

/-- Every Presburger term has positive size. -/
theorem termSize_pos (t : PreTerm) : 0 < termSize t := by
  cases t <;> simp [termSize]

/-- Every Presburger formula has positive size. -/
theorem formSize_pos (φ : PreForm) : 0 < formSize φ := by
  cases φ <;> simp [formSize]

/-- Quantifier nesting depth of a Presburger formula. -/
def quantDepth : PreForm → Nat
  | .eq _ _ => 0
  | .lt _ _ => 0
  | .not φ => quantDepth φ
  | .and φ ψ => max (quantDepth φ) (quantDepth ψ)
  | .or φ ψ => max (quantDepth φ) (quantDepth ψ)
  | .imp φ ψ => max (quantDepth φ) (quantDepth ψ)
  | .ex _ φ => 1 + quantDepth φ
  | .all _ φ => 1 + quantDepth φ

/-- Predicate asserting that a Presburger formula is quantifier-free. -/
def IsQuantifierFree (φ : PreForm) : Prop := quantDepth φ = 0

/-- Substitute term `u` for variable `x` inside a Presburger term. -/
def substTerm (x : Nat) (u : PreTerm) : PreTerm → PreTerm
  | .zero => .zero
  | .one => .one
  | .var v => if v = x then u else .var v
  | .add s t => .add (substTerm x u s) (substTerm x u t)

/-- Semantic lemma for term substitution. -/
theorem evalTerm_substTerm (x : Nat) (u t : PreTerm) (ρ : Nat → Nat) :
    evalTerm ρ (substTerm x u t) = evalTerm (envUpdate ρ x (evalTerm ρ u)) t := by
  induction t with
  | zero => rfl
  | one => rfl
  | var v =>
    by_cases h : v = x
    · subst h; simp [substTerm, evalTerm]
    · simp [substTerm, evalTerm, h]
  | add s t ihs iht =>
    simp [substTerm, evalTerm, ihs, iht]

/-- Substitute term `u` for free occurrences of variable `x` inside a Presburger formula. -/
def substForm (x : Nat) (u : PreTerm) : PreForm → PreForm
  | .eq s t => .eq (substTerm x u s) (substTerm x u t)
  | .lt s t => .lt (substTerm x u s) (substTerm x u t)
  | .not φ => .not (substForm x u φ)
  | .and φ ψ => .and (substForm x u φ) (substForm x u ψ)
  | .or φ ψ => .or (substForm x u φ) (substForm x u ψ)
  | .imp φ ψ => .imp (substForm x u φ) (substForm x u ψ)
  | .ex v φ => if v = x then .ex v φ else .ex v (substForm x u φ)
  | .all v φ => if v = x then .all v φ else .all v (substForm x u φ)

/-- Condition ensuring term `u` is free for `x` in `φ` (no binder in `φ` captures `termVars u`). -/
def FreeFor (x : Nat) (u : PreTerm) : PreForm → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .not φ => FreeFor x u φ
  | .and φ ψ => FreeFor x u φ ∧ FreeFor x u ψ
  | .or φ ψ => FreeFor x u φ ∧ FreeFor x u ψ
  | .imp φ ψ => FreeFor x u φ ∧ FreeFor x u ψ
  | .ex v φ => v = x ∨ (v ∉ termVars u ∧ FreeFor x u φ)
  | .all v φ => v = x ∨ (v ∉ termVars u ∧ FreeFor x u φ)

/-- Capture-avoiding semantic substitution lemma for Presburger formulas. -/
theorem evalForm_substForm {x : Nat} {u : PreTerm} {φ : PreForm}
    (hff : FreeFor x u φ) (ρ : Nat → Nat) :
    evalForm (substForm x u φ) ρ ↔ evalForm φ (envUpdate ρ x (evalTerm ρ u)) := by
  induction φ generalizing ρ with
  | eq s t =>
    simp only [substForm, evalForm, evalTerm_substTerm]
  | lt s t =>
    simp only [substForm, evalForm, evalTerm_substTerm]
  | not φ ih =>
    exact not_congr (ih hff ρ)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ hff.1 ρ) (ihψ hff.2 ρ)
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ hff.1 ρ) (ihψ hff.2 ρ)
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hff.1 ρ) (ihψ hff.2 ρ)
  | ex v φ ih =>
    by_cases hvx : v = x
    · subst hvx
      simp only [substForm, ↓reduceIte, evalForm]
      refine exists_congr (fun a => evalForm_congr (fun w _ => ?_))
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [envUpdate, hwv]
    · rcases hff with rfl | ⟨hvnot, hff'⟩
      · exact absurd rfl hvx
      · simp only [substForm, hvx, ↓reduceIte, evalForm]
        refine exists_congr (fun a => ?_)
        rw [ih hff' (envUpdate ρ v a)]
        refine evalForm_congr (fun w _ => ?_)
        by_cases hwx : w = x
        · subst hwx
          have hwv : w ≠ v := Ne.symm hvx
          simp only [envUpdate_same, envUpdate_ne _ _ hwv]
          exact evalTerm_congr (fun y hy => by
            have hyv : y ≠ v := fun h => hvnot (h ▸ hy)
            exact envUpdate_ne ρ a hyv)
        · by_cases hwv : w = v
          · subst hwv; simp [hvx]
          · simp [envUpdate, hwx, hwv]
  | all v φ ih =>
    by_cases hvx : v = x
    · subst hvx
      simp only [substForm, ↓reduceIte, evalForm]
      refine forall_congr' (fun a => evalForm_congr (fun w _ => ?_))
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [envUpdate, hwv]
    · rcases hff with rfl | ⟨hvnot, hff'⟩
      · exact absurd rfl hvx
      · simp only [substForm, hvx, ↓reduceIte, evalForm]
        refine forall_congr' (fun a => ?_)
        rw [ih hff' (envUpdate ρ v a)]
        refine evalForm_congr (fun w _ => ?_)
        by_cases hwx : w = x
        · subst hwx
          have hwv : w ≠ v := Ne.symm hvx
          simp only [envUpdate_same, envUpdate_ne _ _ hwv]
          exact evalTerm_congr (fun y hy => by
            have hyv : y ≠ v := fun h => hvnot (h ▸ hy)
            exact envUpdate_ne ρ a hyv)
        · by_cases hwv : w = v
          · subst hwv; simp [hvx]
          · simp [envUpdate, hwx, hwv]

/-! ## Section 3: Universal-Quantifier Formula-Reuse Macros -/

/-- Fischer–Rabin single-occurrence reuse macro for two argument terms:
`∀ x, (x = t₁ ∨ x = t₂) → φ`. Textually, `φ` appears strictly once. -/
def reuseVar2 (x : Nat) (t₁ t₂ : PreTerm) (φ : PreForm) : PreForm :=
  .all x (.imp (.or (.eq (.var x) t₁) (.eq (.var x) t₂)) φ)

/-- Exact semantics of `reuseVar2`: when `x` does not occur in `t₁` or `t₂`,
`reuseVar2 x t₁ t₂ φ` holds iff `φ` holds at both `t₁` and `t₂`. -/
theorem evalForm_reuseVar2 {x : Nat} {t₁ t₂ : PreTerm} {φ : PreForm}
    (h₁ : x ∉ termVars t₁) (h₂ : x ∉ termVars t₂) (ρ : Nat → Nat) :
    evalForm (reuseVar2 x t₁ t₂ φ) ρ ↔
      evalForm φ (envUpdate ρ x (evalTerm ρ t₁)) ∧
      evalForm φ (envUpdate ρ x (evalTerm ρ t₂)) := by
  have ht₁ : ∀ a, evalTerm (envUpdate ρ x a) t₁ = evalTerm ρ t₁ := fun a =>
    evalTerm_congr (fun y hy => envUpdate_ne ρ a (fun h => h₁ (h ▸ hy)))
  have ht₂ : ∀ a, evalTerm (envUpdate ρ x a) t₂ = evalTerm ρ t₂ := fun a =>
    evalTerm_congr (fun y hy => envUpdate_ne ρ a (fun h => h₂ (h ▸ hy)))
  simp only [reuseVar2, evalForm, evalTerm, envUpdate_same, ht₁, ht₂]
  constructor
  · intro hall
    exact ⟨hall (evalTerm ρ t₁) (Or.inl rfl), hall (evalTerm ρ t₂) (Or.inr rfl)⟩
  · rintro ⟨hφ₁, hφ₂⟩ a (rfl | rfl)
    · exact hφ₁
    · exact hφ₂

/-- Exact AST size of `reuseVar2`: adds strictly additive overhead with one copy of `φ`. -/
theorem formSize_reuseVar2 (x : Nat) (t₁ t₂ : PreTerm) (φ : PreForm) :
    formSize (reuseVar2 x t₁ t₂ φ) =
      formSize φ + (7 + 3 * natBitLen x + termSize t₁ + termSize t₂) := by
  simp only [reuseVar2, formSize, termSize]
  omega

/-- Generalized single-occurrence formula-reuse macro over a list of universally bound variables
and a guard disjunction: `∀ xs, (⋁ guards) → φ`. -/
def reuseTuple (xs : List Nat) (guards : List PreForm) (φ : PreForm) : PreForm :=
  allList xs (.imp (bigOr guards) φ)

/-- Exact size of `reuseTuple`: `φ` occurs strictly once. -/
theorem formSize_reuseTuple (xs : List Nat) (guards : List PreForm) (φ : PreForm) :
    formSize (reuseTuple xs guards φ) =
      (xs.map (fun v => 1 + natBitLen v)).sum + 1 + formSize (bigOr guards) + formSize φ := by
  induction xs with
  | nil =>
    simp [reuseTuple, allList, formSize]
  | cons v vs ih =>
    simp only [reuseTuple, allList, formSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-! ## Section 4: Prefix-Free Binary Encoding and Binary Constant-Equality Macro -/

/-- Self-delimiting LSB-first binary encoding of a natural number over `List Bool`:
`0 ↦ [false, false]`, `2k + b ↦ [true, b] ++ encodeNatBin k` for `2k + b > 0`. -/
def encodeNatBin (n : Nat) : List Bool :=
  if h : n = 0 then [false, false]
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    [true, decide (n % 2 = 1)] ++ encodeNatBin (n / 2)

/-- Exact length bound on `encodeNatBin`: at least `natBitLen n + 1`. -/
theorem natBitLen_le_encodeNatBin_length (n : Nat) :
    natBitLen n ≤ (encodeNatBin n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold encodeNatBin
    split_ifs with h0
    · subst h0; simp [natBitLen]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have ih' := ih (n / 2) hdiv
      by_cases h1 : n = 1
      · subst h1; simp [natBitLen, encodeNatBin]
      · have hge2 : 2 ≤ n := by omega
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
        simp only [natBitLen, hlog] at ih' ⊢
        omega

/-- Linear upper bound on `(encodeNatBin n).length`: at most `2 * natBitLen n + 2`. -/
theorem encodeNatBin_length_le (n : Nat) :
    (encodeNatBin n).length ≤ 2 * natBitLen n + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold encodeNatBin
    split_ifs with h0
    · subst h0; simp [natBitLen]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have ih' := ih (n / 2) hdiv
      by_cases h1 : n = 1
      · subst h1; simp [natBitLen, encodeNatBin]
      · have hge2 : 2 ≤ n := by omega
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
        simp only [natBitLen, hlog] at ih' ⊢
        omega

/-- `encodeNatBin` is prefix-free. -/
theorem encodeNatBin_prefix_free {n m : Nat} {r₁ r₂ : List Bool}
    (h : encodeNatBin n ++ r₁ = encodeNatBin m ++ r₂) :
    n = m ∧ r₁ = r₂ := by
  induction n using Nat.strong_induction_on generalizing m r₁ r₂ with
  | h n ih =>
    unfold encodeNatBin at h
    split_ifs at h with hn hm hm
    · subst hn hm
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    · simp at h
    · simp at h
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      rcases h with ⟨hbit, hrest⟩
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rcases ih (n / 2) hdiv hrest with ⟨hquot, hr⟩
      have hmod : n % 2 = m % 2 := by
        have hiff : (n % 2 = 1) ↔ (m % 2 = 1) := by
          simpa using congrArg (fun b => b = true) hbit
        omega
      exact ⟨by omega, hr⟩

/-- Prefix-free binary encoding of a Presburger term over `List Bool`. -/
def encodeTerm : PreTerm → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .var v => [true, false] ++ encodeNatBin v
  | .add s t => [true, true] ++ encodeTerm s ++ encodeTerm t

/-- `encodeTerm` is prefix-free. -/
theorem encodeTerm_prefix_free {s t : PreTerm} {r₁ r₂ : List Bool}
    (h : encodeTerm s ++ r₁ = encodeTerm t ++ r₂) :
    s = t ∧ r₁ = r₂ := by
  induction s generalizing t r₁ r₂ with
  | zero =>
    cases t <;> simp [encodeTerm] at h ⊢
    exact h
  | one =>
    cases t <;> simp [encodeTerm] at h ⊢
    exact h
  | var v =>
    cases t <;> simp [encodeTerm] at h ⊢
    rcases encodeNatBin_prefix_free h with ⟨rfl, hr⟩
    exact ⟨rfl, hr⟩
  | add s₁ s₂ ih₁ ih₂ =>
    cases t <;> simp [encodeTerm] at h ⊢
    rcases ih₁ h with ⟨rfl, hrest⟩
    rcases ih₂ hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩

/-- Term encoding length is bounded below by `termSize` and above by `4 * termSize`. -/
theorem encodeTerm_length_bounds (t : PreTerm) :
    termSize t ≤ (encodeTerm t).length ∧ (encodeTerm t).length ≤ 4 * termSize t := by
  induction t with
  | zero => simp [termSize, encodeTerm]
  | one => simp [termSize, encodeTerm]
  | var v =>
    simp only [termSize, encodeTerm, List.length_append, List.length_cons, List.length_nil]
    have hlo := natBitLen_le_encodeNatBin_length v
    have hhi := encodeNatBin_length_le v
    omega
  | add s t ihs iht =>
    simp only [termSize, encodeTerm, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Prefix-free Polish-notation binary encoding of a Presburger formula over `List Bool`. -/
def encodeForm : PreForm → List Bool
  | .eq s t => [false, false, false] ++ encodeTerm s ++ encodeTerm t
  | .lt s t => [false, false, true] ++ encodeTerm s ++ encodeTerm t
  | .not φ => [false, true, false] ++ encodeForm φ
  | .and φ ψ => [false, true, true] ++ encodeForm φ ++ encodeForm ψ
  | .or φ ψ => [true, false, false] ++ encodeForm φ ++ encodeForm ψ
  | .imp φ ψ => [true, false, true] ++ encodeForm φ ++ encodeForm ψ
  | .ex v φ => [true, true, false] ++ encodeNatBin v ++ encodeForm φ
  | .all v φ => [true, true, true] ++ encodeNatBin v ++ encodeForm φ

/-- `encodeForm` is prefix-free. -/
theorem encodeForm_prefix_free {φ ψ : PreForm} {r₁ r₂ : List Bool}
    (h : encodeForm φ ++ r₁ = encodeForm ψ ++ r₂) :
    φ = ψ ∧ r₁ = r₂ := by
  induction φ generalizing ψ r₁ r₂ with
  | eq s₁ t₁ =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases encodeTerm_prefix_free h with ⟨rfl, hrest⟩
    rcases encodeTerm_prefix_free hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | lt s₁ t₁ =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases encodeTerm_prefix_free h with ⟨rfl, hrest⟩
    rcases encodeTerm_prefix_free hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | not φ ih =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases ih h with ⟨rfl, hr⟩
    exact ⟨rfl, hr⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases ih₁ h with ⟨rfl, hrest⟩
    rcases ih₂ hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases ih₁ h with ⟨rfl, hrest⟩
    rcases ih₂ hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases ih₁ h with ⟨rfl, hrest⟩
    rcases ih₂ hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | ex v φ ih =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases encodeNatBin_prefix_free h with ⟨rfl, hrest⟩
    rcases ih hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩
  | all v φ ih =>
    cases ψ <;> simp [encodeForm] at h ⊢
    rcases encodeNatBin_prefix_free h with ⟨rfl, hrest⟩
    rcases ih hrest with ⟨rfl, hr⟩
    exact ⟨⟨rfl, rfl⟩, hr⟩

/-- `encodeForm` is injective on all Presburger formulas. -/
theorem encodeForm_injective : Function.Injective encodeForm := by
  intro φ ψ h
  have h' : encodeForm φ ++ [] = encodeForm ψ ++ [] := by simpa using h
  exact (encodeForm_prefix_free h').1

/-- Formula bit-length is linearly equivalent to `formSize`: `formSize φ ≤ |encodeForm φ| ≤ 5 * formSize φ`. -/
theorem encodeForm_length_bounds (φ : PreForm) :
    formSize φ ≤ (encodeForm φ).length ∧ (encodeForm φ).length ≤ 5 * formSize φ := by
  induction φ with
  | eq s t =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    have hs := encodeTerm_length_bounds s
    have ht := encodeTerm_length_bounds t
    omega
  | lt s t =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    have hs := encodeTerm_length_bounds s
    have ht := encodeTerm_length_bounds t
    omega
  | not φ ih =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    omega
  | and φ ψ ihφ ihψ =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    omega
  | or φ ψ ihφ ihψ =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    omega
  | imp φ ψ ihφ ihψ =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    omega
  | ex v φ ih =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    have hlo := natBitLen_le_encodeNatBin_length v
    have hhi := encodeNatBin_length_le v
    omega
  | all v φ ih =>
    simp only [formSize, encodeForm, List.length_append, List.length_cons, List.length_nil]
    have hlo := natBitLen_le_encodeNatBin_length v
    have hhi := encodeNatBin_length_le v
    omega

/-- The binary language `Th(ℕ, +)` of encoded closed true Presburger sentences. -/
def PresburgerLang (w : List Bool) : Prop :=
  ∃ φ : PreForm, IsClosed φ ∧ encodeForm φ = w ∧ PresburgerTruth φ

/-- For any closed sentence `φ`, `encodeForm φ ∈ PresburgerLang ↔ PresburgerTruth φ`. -/
theorem mem_presburgerLang_iff {φ : PreForm} (hcl : IsClosed φ) :
    PresburgerLang (encodeForm φ) ↔ PresburgerTruth φ := by
  constructor
  · rintro ⟨ψ, _, heq, htruth⟩
    have := encodeForm_injective heq
    subst this
    exact htruth
  · intro htruth
    exact ⟨φ, hcl, rfl, htruth⟩

/-- LSB-first binary bit list of a natural number (`natToBits 0 = []`). -/
def natToBits (n : Nat) : List Bool :=
  if h : n = 0 then []
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    decide (n % 2 = 1) :: natToBits (n / 2)

/-- Value of an LSB-first binary bit list. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 2 * bitsToNat bs + 1

/-- Round-trip identity: `bitsToNat (natToBits n) = n`. -/
theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBits
    split_ifs with h0
    · subst h0; rfl
    · have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have ih' := ih (n / 2) hdiv
      by_cases hmod : n % 2 = 1
      · simp [hmod, bitsToNat, ih']; omega
      · simp [hmod, bitsToNat, ih']; omega

/-- Length bound on `natToBits n`: at most `natBitLen n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ natBitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBits
    split_ifs with h0
    · subst h0; simp [natBitLen]
    · simp only [List.length_cons]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have ih' := ih (n / 2) hdiv
      by_cases h1 : n = 1
      · subst h1; simp [natBitLen, natToBits]
      · have hge2 : 2 ≤ n := by omega
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by decide) hge2
        simp only [natBitLen, hlog] at ih' ⊢
        omega

/-- Every natural number is strictly less than `2 ^ (natToBits n).length`. -/
theorem lt_two_pow_natToBits_length (n : Nat) : n < 2 ^ (natToBits n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBits
    split_ifs with h0
    · subst h0; simp
    · simp only [List.length_cons, pow_succ]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have ih' := ih (n / 2) hdiv
      omega

/-- Shadowing-based binary constant-equality formula for an LSB-first bit list:
free variable is `0`, uses only variables `0` and `1`, and holds iff `ρ 0 = bitsToNat bs`. -/
def eqConstBits : List Bool → PreForm
  | [] => .eq (.var 0) .zero
  | false :: bs =>
    .ex 1 (.and (.eq (.var 0) (.add (.var 1) (.var 1)))
      (.all 0 (.imp (.eq (.var 0) (.var 1)) (eqConstBits bs))))
  | true :: bs =>
    .ex 1 (.and (.eq (.var 0) (.add (.add (.var 1) (.var 1)) .one))
      (.all 0 (.imp (.eq (.var 0) (.var 1)) (eqConstBits bs))))

/-- Exact semantics of `eqConstBits bs`: holds iff `ρ 0 = bitsToNat bs`. -/
theorem evalForm_eqConstBits (bs : List Bool) (ρ : Nat → Nat) :
    evalForm (eqConstBits bs) ρ ↔ ρ 0 = bitsToNat bs := by
  induction bs generalizing ρ with
  | nil => simp [eqConstBits, evalForm, evalTerm, bitsToNat]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [eqConstBits, evalForm, evalTerm, envUpdate_same, bitsToNat]
      constructor
      · rintro ⟨a, h0, hall⟩
        have h0' : ρ 0 = a + a := by simpa [envUpdate] using h0
        have ha : a = bitsToNat bs := by
          have := (ih (envUpdate (envUpdate ρ 1 a) 0 a)).mp (hall a (by simp [envUpdate]))
          simpa [envUpdate] using this
        omega
      · intro h0
        refine ⟨bitsToNat bs, by simp [envUpdate]; omega, fun u hu => ?_⟩
        have hu' : u = bitsToNat bs := by simpa [envUpdate] using hu
        subst hu'
        exact (ih (envUpdate (envUpdate ρ 1 (bitsToNat bs)) 0 (bitsToNat bs))).mpr (by simp)
    | true =>
      simp only [eqConstBits, evalForm, evalTerm, envUpdate_same, bitsToNat]
      constructor
      · rintro ⟨a, h0, hall⟩
        have h0' : ρ 0 = a + a + 1 := by simpa [envUpdate] using h0
        have ha : a = bitsToNat bs := by
          have := (ih (envUpdate (envUpdate ρ 1 a) 0 a)).mp (hall a (by simp [envUpdate]))
          simpa [envUpdate] using this
        omega
      · intro h0
        refine ⟨bitsToNat bs, by simp [envUpdate]; omega, fun u hu => ?_⟩
        have hu' : u = bitsToNat bs := by simpa [envUpdate] using hu
        subst hu'
        exact (ih (envUpdate (envUpdate ρ 1 (bitsToNat bs)) 0 (bitsToNat bs))).mpr (by simp)

/-- Free variables of `eqConstBits bs` are a subset of `{0}`. -/
theorem freeVars_eqConstBits (bs : List Bool) : freeVars (eqConstBits bs) ⊆ {0} := by
  induction bs with
  | nil =>
    intro v hv
    simp [eqConstBits, freeVars, termVars] at hv ⊢
    exact hv
  | cons b bs ih =>
    cases b <;>
    · intro v hv
      simp only [eqConstBits, freeVars, termVars, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hv ⊢
      rcases hv with ⟨hv1, (rfl | rfl | rfl) | ⟨hv0, (rfl | rfl) | hmem⟩⟩
      · exact rfl
      · exact absurd rfl hv1
      · exact absurd rfl hv1
      · exact absurd rfl hv0
      · exact absurd rfl hv1
      · exact absurd (Finset.mem_singleton.mp (ih hmem)) hv0

/-- Exact AST size of `eqConstBits bs`: linear in `bs.length`. -/
theorem formSize_eqConstBits_le (bs : List Bool) :
    formSize (eqConstBits bs) ≤ 25 * bs.length + 4 := by
  have h0 : Nat.log 2 0 = 0 := by decide
  have h1 : Nat.log 2 1 = 0 := by decide
  induction bs with
  | nil => simp [eqConstBits, formSize, termSize, natBitLen, h0]
  | cons b bs ih =>
    cases b <;>
    · simp only [eqConstBits, formSize, termSize, natBitLen, h0, h1, List.length_cons] at ih ⊢
      omega

/-- Prefix bit-string emitted by `encodeForm (eqConstBits (false :: bs))` before `encodeForm (eqConstBits bs)`. -/
def eqConstBit0Prefix : List Bool :=
  [true, true, false] ++ encodeNatBin 1 ++
  [false, true, true] ++
  [false, false, false] ++ encodeTerm (.var 0) ++ encodeTerm (.add (.var 1) (.var 1)) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  [false, false, false] ++ encodeTerm (.var 0) ++ encodeTerm (.var 1)

/-- Prefix bit-string emitted by `encodeForm (eqConstBits (true :: bs))` before `encodeForm (eqConstBits bs)`. -/
def eqConstBit1Prefix : List Bool :=
  [true, true, false] ++ encodeNatBin 1 ++
  [false, true, true] ++
  [false, false, false] ++ encodeTerm (.var 0) ++ encodeTerm (.add (.add (.var 1) (.var 1)) .one) ++
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++
  [false, false, false] ++ encodeTerm (.var 0) ++ encodeTerm (.var 1)

/-- Prefix-homomorphism law for `eqConstBits (false :: bs)`. -/
theorem encodeForm_eqConstBits_false (bs : List Bool) :
    encodeForm (eqConstBits (false :: bs)) = eqConstBit0Prefix ++ encodeForm (eqConstBits bs) := by
  simp [eqConstBits, encodeForm, eqConstBit0Prefix, List.append_assoc]

/-- Prefix-homomorphism law for `eqConstBits (true :: bs)`. -/
theorem encodeForm_eqConstBits_true (bs : List Bool) :
    encodeForm (eqConstBits (true :: bs)) = eqConstBit1Prefix ++ encodeForm (eqConstBits bs) := by
  simp [eqConstBits, encodeForm, eqConstBit1Prefix, List.append_assoc]

/-- `O(log n)`-size Presburger formula asserting `ρ 0 = n`. -/
def eqConst (n : Nat) : PreForm := eqConstBits (natToBits n)

/-- Exact semantics of `eqConst n`: holds iff `ρ 0 = n`. -/
theorem evalForm_eqConst (n : Nat) (ρ : Nat → Nat) :
    evalForm (eqConst n) ρ ↔ ρ 0 = n := by
  rw [eqConst, evalForm_eqConstBits, bitsToNat_natToBits]

/-- `eqConst n` has size `O(log(n + 2))`. -/
theorem formSize_eqConst_le (n : Nat) :
    formSize (eqConst n) ≤ 25 * natBitLen n + 4 := by
  unfold eqConst
  have h1 := formSize_eqConstBits_le (natToBits n)
  have h2 := natToBits_length_le n
  omega

/-- Assert `ρ v = n` using a wrapper binding `var 0 = var v` around `eqConst n`. -/
def eqVarConst (v n : Nat) : PreForm :=
  if v = 0 then eqConst n
  else .all 0 (.imp (.eq (.var 0) (.var v)) (eqConst n))

/-- Exact semantics of `eqVarConst v n`: holds iff `ρ v = n`. -/
theorem evalForm_eqVarConst (v n : Nat) (ρ : Nat → Nat) :
    evalForm (eqVarConst v n) ρ ↔ ρ v = n := by
  by_cases hv : v = 0
  · subst hv; simp [eqVarConst, evalForm_eqConst]
  · simp only [eqVarConst, hv, ↓reduceIte, evalForm, evalTerm, envUpdate_same,
      envUpdate_ne _ _ hv, evalForm_eqConst]
    constructor
    · intro h; exact h (ρ v) rfl
    · intro h a ha; rw [ha, h]

/-! ## Section 5: Concrete Two-Tape Clocked Turing Machine Model (`FR74Machine`) -/

/-- Three-symbol tape alphabet `{blank, bit0, bit1}` for `FR74Machine`. -/
inductive Sym : Type
  | blank : Sym
  | bit0 : Sym
  | bit1 : Sym
  deriving DecidableEq, Repr

/-- Embed a Boolean bit into the tape alphabet (`false ↦ bit0`, `true ↦ bit1`). -/
def Sym.ofBool : Bool → Sym
  | false => .bit0
  | true => .bit1

/-- Numeric code of a tape symbol (`blank ↦ 0`, `bit0 ↦ 1`, `bit1 ↦ 2`). -/
def Sym.toNat : Sym → Nat
  | .blank => 0
  | .bit0 => 1
  | .bit1 => 2

/-- `Sym.toNat` is injective. -/
theorem Sym.toNat_injective : Function.Injective Sym.toNat := by
  intro a b h
  cases a <;> cases b <;> simp [Sym.toNat] at h ⊢

/-- `Sym.toNat` is always strictly less than `3`. -/
theorem Sym.toNat_lt_three (s : Sym) : s.toNat < 3 := by
  cases s <;> decide

/-- Tape-head movement directions on semi-infinite tapes. -/
inductive Dir : Type
  | left : Dir
  | stay : Dir
  | right : Dir
  deriving DecidableEq, Repr

/-- Update a semi-infinite tape head position by one direction step (`left` saturates at `0`). -/
def moveHead (h : Nat) : Dir → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

/-- Every single head step increases head position by at most `1`. -/
theorem moveHead_le_succ (h : Nat) (d : Dir) : moveHead h d ≤ h + 1 := by
  cases d with
  | left => simp [moveHead]; omega
  | stay => simp [moveHead]
  | right => simp [moveHead]

/-- A single nondeterministic transition rule of a two-tape Turing machine. -/
structure Trans : Type where
  -- Source control state.
  src : Nat
  -- Symbol required under tape-0 head.
  read0 : Sym
  -- Symbol required under tape-1 head.
  read1 : Sym
  -- Destination control state.
  dst : Nat
  -- Symbol written at tape-0 head.
  write0 : Sym
  -- Movement direction of tape-0 head.
  dir0 : Dir
  -- Symbol written at tape-1 head.
  write1 : Sym
  -- Movement direction of tape-1 head.
  dir1 : Dir
  deriving DecidableEq, Repr

/-- Concrete two-tape nondeterministic Turing machine over `{blank, bit0, bit1}`. -/
structure FR74Machine : Type where
  -- Initial control state.
  startState : Nat
  -- Accepting control state.
  acceptState : Nat
  -- Finite transition relation.
  transitions : List Trans
  deriving DecidableEq, Repr

/-- A machine is deterministic iff at most one transition matches any `(state, read0, read1)`. -/
def FR74Machine.IsDeterministic (M : FR74Machine) : Prop :=
  ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
    t₁.src = t₂.src → t₁.read0 = t₂.read0 → t₁.read1 = t₂.read1 → t₁ = t₂

/-- Instantaneous configuration of a two-tape Turing machine. -/
structure Cfg : Type where
  -- Current control state.
  state : Nat
  -- Current head index on tape 0.
  head0 : Nat
  -- Current head index on tape 1.
  head1 : Nat
  -- Contents of tape 0 indexed by `Nat`.
  tape0 : Nat → Sym
  -- Contents of tape 1 indexed by `Nat`.
  tape1 : Nat → Sym

/-- Initial tape-0 contents for binary input `x : List Bool`. -/
def inputTape (x : List Bool) (i : Nat) : Sym :=
  match x[i]? with
  | some b => Sym.ofBool b
  | none => .blank

/-- Initial configuration of machine `M` on binary input `x`. -/
def initCfg (M : FR74Machine) (x : List Bool) : Cfg where
  state := M.startState
  head0 := 0
  head1 := 0
  tape0 := inputTape x
  tape1 := fun _ => .blank

/-- Functional tape cell update at index `i`. -/
def tapeUpdate (f : Nat → Sym) (i : Nat) (s : Sym) : Nat → Sym :=
  fun j => if j = i then s else f j

/-- One-step transition relation `StepRel M c c'` between configurations. -/
def StepRel (M : FR74Machine) (c c' : Cfg) : Prop :=
  ∃ tr ∈ M.transitions,
    c.state = tr.src ∧
    c.tape0 c.head0 = tr.read0 ∧
    c.tape1 c.head1 = tr.read1 ∧
    c'.state = tr.dst ∧
    c'.head0 = moveHead c.head0 tr.dir0 ∧
    c'.head1 = moveHead c.head1 tr.dir1 ∧
    c'.tape0 = tapeUpdate c.tape0 c.head0 tr.write0 ∧
    c'.tape1 = tapeUpdate c.tape1 c.head1 tr.write1

/-- Multi-step transition relation `Steps M t c₁ c₂` in exactly `t` steps. -/
inductive Steps (M : FR74Machine) : Nat → Cfg → Cfg → Prop
  | zero (c : Cfg) : Steps M 0 c c
  | succ {t : Nat} {c₁ c₂ c₃ : Cfg} :
      StepRel M c₁ c₂ → Steps M t c₂ c₃ → Steps M (t + 1) c₁ c₃

/-- Transitivity (composition) of multi-step runs. -/
theorem Steps.trans {M : FR74Machine} {t₁ t₂ : Nat} {c₁ c₂ c₃ : Cfg}
    (h₁ : Steps M t₁ c₁ c₂) (h₂ : Steps M t₂ c₂ c₃) :
    Steps M (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact Steps.succ hstep (ih h₂)

/-- Machine `M` accepts input `x` within strictly fewer than `T` steps. -/
def AcceptsInTime (M : FR74Machine) (x : List Bool) (T : Nat) : Prop :=
  ∃ t < T, ∃ c : Cfg, Steps M t (initCfg M x) c ∧ c.state = M.acceptState

/-- Machine `M` accepts input `x` in some finite number of steps. -/
def Accepts (M : FR74Machine) (x : List Bool) : Prop :=
  ∃ t : Nat, ∃ c : Cfg, Steps M t (initCfg M x) c ∧ c.state = M.acceptState

/-- Acceptance within `T` steps implies unrestricted acceptance. -/
theorem AcceptsInTime.toAccepts {M : FR74Machine} {x : List Bool} {T : Nat}
    (h : AcceptsInTime M x T) : Accepts M x := by
  rcases h with ⟨t, _, c, hsteps, hacc⟩
  exact ⟨t, c, hsteps, hacc⟩

/-- Monotonicity of time-bounded acceptance in the time bound `T`. -/
theorem AcceptsInTime.mono {M : FR74Machine} {x : List Bool} {T₁ T₂ : Nat}
    (h : AcceptsInTime M x T₁) (hle : T₁ ≤ T₂) : AcceptsInTime M x T₂ := by
  rcases h with ⟨t, ht, c, hsteps, hacc⟩
  exact ⟨t, Nat.lt_of_lt_of_le ht hle, c, hsteps, hacc⟩

/-- After `t` steps from `c₁` to `c₂`, head 0 moves at most `t` cells right. -/
theorem Steps.head0_le {M : FR74Machine} {t : Nat} {c₁ c₂ : Cfg}
    (h : Steps M t c₁ c₂) : c₂.head0 ≤ c₁.head0 + t := by
  induction h with
  | zero _ => omega
  | @succ t' a b c hstep _ ih =>
    rcases hstep with ⟨tr, _, _, _, _, _, hh0, _, _, _⟩
    have hm := moveHead_le_succ a.head0 tr.dir0
    omega

/-- After `t` steps from `c₁` to `c₂`, head 1 moves at most `t` cells right. -/
theorem Steps.head1_le {M : FR74Machine} {t : Nat} {c₁ c₂ : Cfg}
    (h : Steps M t c₁ c₂) : c₂.head1 ≤ c₁.head1 + t := by
  induction h with
  | zero _ => omega
  | @succ t' a b c hstep _ ih =>
    rcases hstep with ⟨tr, _, _, _, _, _, _, hh1, _, _⟩
    have hm := moveHead_le_succ a.head1 tr.dir1
    omega

/-- A nondeterministic machine `M` decides language `L` iff `Accepts M x ↔ L x` for all `x`. -/
def DecidesLang (M : FR74Machine) (L : List Bool → Prop) : Prop :=
  ∀ x : List Bool, Accepts M x ↔ L x

/-- Language `L` belongs to `NTIME(f)` iff some machine decides `L` and accepts every `x ∈ L`
within `f x.length` steps. -/
def InNTIME (f : Nat → Nat) (L : List Bool → Prop) : Prop :=
  ∃ M : FR74Machine,
    DecidesLang M L ∧
    ∀ x : List Bool, L x → AcceptsInTime M x (f x.length)

/-- Language `L` belongs to `DTIME(f)` iff some deterministic machine decides `L` within `f x.length` steps. -/
def InDTIME (f : Nat → Nat) (L : List Bool → Prop) : Prop :=
  ∃ M : FR74Machine,
    M.IsDeterministic ∧
    DecidesLang M L ∧
    ∀ x : List Bool, L x → AcceptsInTime M x (f x.length)

/-- Every `DTIME(f)` language belongs to `NTIME(f)`. -/
theorem inDTIME_implies_inNTIME {f : Nat → Nat} {L : List Bool → Prop}
    (h : InDTIME f L) : InNTIME f L := by
  rcases h with ⟨M, _, hdec, htime⟩
  exact ⟨M, hdec, htime⟩

/-! ## Section 6: Token-Stream Binary Machine Encoding -/

/-- Encode an LSB-first bit list as two-bit tokens (`00` for `false`, `01` for `true`)
terminated by the separator token `10`. -/
def encodeBitsTok : List Bool → List Bool
  | [] => [true, false]
  | false :: bs => [false, false] ++ encodeBitsTok bs
  | true :: bs => [false, true] ++ encodeBitsTok bs

/-- Encode a natural number as a token stream (`encodeBitsTok (natToBits n)`). -/
def encodeNatTok (n : Nat) : List Bool :=
  encodeBitsTok (natToBits n)

/-- Length of `encodeBitsTok bs` is `2 * bs.length + 2`. -/
theorem encodeBitsTok_length (bs : List Bool) :
    (encodeBitsTok bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [encodeBitsTok, ih] <;> omega

/-- Two-bit token encoding of a tape symbol (`blank ↦ 00`, `bit0 ↦ 01`, `bit1 ↦ 10`). -/
def encodeSymTok : Sym → List Bool
  | .blank => [false, false]
  | .bit0 => [false, true]
  | .bit1 => [true, false]

/-- Two-bit token encoding of a head direction (`left ↦ 00`, `stay ↦ 01`, `right ↦ 10`). -/
def encodeDirTok : Dir → List Bool
  | .left => [false, false]
  | .stay => [false, true]
  | .right => [true, false]

/-- Token-stream encoding of one transition rule, prefixed by `00` (rule-continuation marker). -/
def encodeTrans (tr : Trans) : List Bool :=
  [false, false] ++
  encodeNatTok tr.src ++
  encodeNatTok tr.dst ++
  encodeSymTok tr.read0 ++
  encodeSymTok tr.read1 ++
  encodeSymTok tr.write0 ++
  encodeDirTok tr.dir0 ++
  encodeSymTok tr.write1 ++
  encodeDirTok tr.dir1

/-- Token-stream binary encoding of a two-tape machine `M`, terminated by `[true, true]`.
Every two-bit pair prior to the terminator is in `{00, 01, 10}`. -/
def encodeMachine (M : FR74Machine) : List Bool :=
  encodeNatTok M.startState ++
  encodeNatTok M.acceptState ++
  (M.transitions.flatMap encodeTrans) ++
  [true, true]

/-- Bit-length size of machine `M`. -/
def machineSize (M : FR74Machine) : Nat := (encodeMachine M).length

/-- Number of two-bit tokens before the `[true, true]` terminator in `encodeMachine M`. -/
def machineTokens (M : FR74Machine) : Nat :=
  ((natToBits M.startState).length + 1) +
  ((natToBits M.acceptState).length + 1) +
  (M.transitions.map (fun tr =>
    1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum

/-- Exact length identity: `(encodeMachine M).length = 2 * machineTokens M + 2`. -/
theorem encodeMachine_length (M : FR74Machine) :
    (encodeMachine M).length = 2 * machineTokens M + 2 := by
  have htr : ∀ trs : List Trans,
      (trs.flatMap encodeTrans).length =
        2 * (trs.map (fun tr =>
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum := by
    intro trs
    induction trs with
    | nil => rfl
    | cons tr rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      have hsrc := encodeBitsTok_length (natToBits tr.src)
      have hdst := encodeBitsTok_length (natToBits tr.dst)
      have hr0 : (encodeSymTok tr.read0).length = 2 := by cases tr.read0 <;> rfl
      have hr1 : (encodeSymTok tr.read1).length = 2 := by cases tr.read1 <;> rfl
      have hw0 : (encodeSymTok tr.write0).length = 2 := by cases tr.write0 <;> rfl
      have hd0 : (encodeDirTok tr.dir0).length = 2 := by cases tr.dir0 <;> rfl
      have hw1 : (encodeSymTok tr.write1).length = 2 := by cases tr.write1 <;> rfl
      have hd1 : (encodeDirTok tr.dir1).length = 2 := by cases tr.dir1 <;> rfl
      simp only [encodeTrans, encodeNatTok, List.length_append, List.length_cons, List.length_nil]
      omega
  simp only [encodeMachine, machineTokens, encodeNatTok, List.length_append,
    encodeBitsTok_length, htr, List.length_cons, List.length_nil]
  omega

/-- Maximum control state number appearing in machine `M`. -/
def maxState (M : FR74Machine) : Nat :=
  max M.startState (max M.acceptState
    (M.transitions.foldr (fun tr acc => max (max tr.src tr.dst) acc) 0))

/-- Helper: `startState ≤ maxState M`. -/
theorem startState_le_maxState (M : FR74Machine) : M.startState ≤ maxState M :=
  le_max_left _ _

/-- Helper: `acceptState ≤ maxState M`. -/
theorem acceptState_le_maxState (M : FR74Machine) : M.acceptState ≤ maxState M :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Helper: every transition's `src` and `dst` are at most `maxState M`. -/
theorem trans_states_le_maxState {M : FR74Machine} {tr : Trans} (h : tr ∈ M.transitions) :
    tr.src ≤ maxState M ∧ tr.dst ≤ maxState M := by
  have hfold : ∀ (trs : List Trans), tr ∈ trs →
      max tr.src tr.dst ≤ trs.foldr (fun t acc => max (max t.src t.dst) acc) 0 := by
    intro trs hmem
    induction trs with
    | nil => cases hmem
    | cons t rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_max_left _ _
      · exact le_trans (ih hrest) (le_max_right _ _)
  have hle : max tr.src tr.dst ≤ maxState M :=
    le_trans (le_trans (hfold M.transitions h) (le_max_right M.acceptState _))
      (le_max_right M.startState _)
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

/-- Every state appearing in `M` is strictly bounded by `2 ^ machineTokens M`. -/
theorem maxState_lt_two_pow_machineTokens (M : FR74Machine) :
    maxState M < 2 ^ machineTokens M := by
  have hmono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h =>
    Nat.pow_le_pow_right (by decide) h
  have hstart : M.startState < 2 ^ machineTokens M := by
    have h1 := lt_two_pow_natToBits_length M.startState
    have h2 : (natToBits M.startState).length ≤ machineTokens M := by
      simp only [machineTokens]; omega
    exact lt_of_lt_of_le h1 (hmono _ _ h2)
  have hacc : M.acceptState < 2 ^ machineTokens M := by
    have h1 := lt_two_pow_natToBits_length M.acceptState
    have h2 : (natToBits M.acceptState).length ≤ machineTokens M := by
      simp only [machineTokens]; omega
    exact lt_of_lt_of_le h1 (hmono _ _ h2)
  have htrs : ∀ (trs : List Trans),
      trs.foldr (fun t acc => max (max t.src t.dst) acc) 0 <
        2 ^ ((trs.map (fun tr =>
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum + 1) := by
    intro trs
    induction trs with
    | nil => simp
    | cons tr rest ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hsrc := lt_two_pow_natToBits_length tr.src
      have hdst := lt_two_pow_natToBits_length tr.dst
      have h1 : (natToBits tr.src).length ≤
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6 +
            (rest.map (fun t =>
              1 + ((natToBits t.src).length + 1) + ((natToBits t.dst).length + 1) + 6)).sum + 1 := by
        omega
      have h2 : (natToBits tr.dst).length ≤
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6 +
            (rest.map (fun t =>
              1 + ((natToBits t.src).length + 1) + ((natToBits t.dst).length + 1) + 6)).sum + 1 := by
        omega
      have h3 : (rest.map (fun t =>
            1 + ((natToBits t.src).length + 1) + ((natToBits t.dst).length + 1) + 6)).sum + 1 ≤
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6 +
            (rest.map (fun t =>
              1 + ((natToBits t.src).length + 1) + ((natToBits t.dst).length + 1) + 6)).sum + 1 := by
        omega
      exact max_lt (max_lt (lt_of_lt_of_le hsrc (hmono _ _ h1))
        (lt_of_lt_of_le hdst (hmono _ _ h2)))
        (lt_of_lt_of_le ih (hmono _ _ h3))
  have htrBound : M.transitions.foldr (fun t acc => max (max t.src t.dst) acc) 0 <
      2 ^ machineTokens M := by
    have hsum : (M.transitions.map (fun tr =>
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum + 1 ≤
        machineTokens M := by
      simp only [machineTokens]; omega
    exact lt_of_lt_of_le (htrs M.transitions) (hmono _ _ hsum)
  exact max_lt hstart (max_lt hacc htrBound)

/-- Diagonalization input encoding pair `(M, k)` with a leading sentinel `false` bit followed by
`encodeMachine M ++ List.replicate k true`. -/
def encodeDiagInput (M : FR74Machine) (k : Nat) : List Bool :=
  false :: (encodeMachine M ++ List.replicate k true)

/-- Exact bit-length of `encodeDiagInput M k`. -/
theorem encodeDiagInput_length (M : FR74Machine) (k : Nat) :
    (encodeDiagInput M k).length = machineSize M + k + 1 := by
  simp [encodeDiagInput, machineSize]

/-! ## Section 7: Reusable Deterministic Two-Tape Machine Blocks -/

/-- Shift the source and destination states of a transition rule by `off`. -/
def shiftTrans (off : Nat) (tr : Trans) : Trans :=
  { tr with src := off + tr.src, dst := off + tr.dst }

/-- Shift the control state of a configuration by `off`. -/
def shiftCfg (off : Nat) (c : Cfg) : Cfg :=
  { c with state := off + c.state }

/-- A self-contained two-tape machine transition block with entry state `0`, internal states
`0 .. numStates - 1`, and exit state `numStates`. -/
structure MachineBlock : Type where
  -- Number of internal control states (exit state is `numStates`).
  numStates : Nat
  -- Finite list of transition rules belonging to this block.
  transitions : List Trans
  deriving DecidableEq, Repr

/-- Well-formedness of a deterministic block: every rule has `src < numStates`, `dst ≤ numStates`,
and `(src, read0, read1)` uniquely determines the transition rule. -/
def MachineBlock.WellFormed (B : MachineBlock) : Prop :=
  (∀ tr ∈ B.transitions, tr.src < B.numStates ∧ tr.dst ≤ B.numStates) ∧
  (∀ tr₁ ∈ B.transitions, ∀ tr₂ ∈ B.transitions,
    tr₁.src = tr₂.src → tr₁.read0 = tr₂.read0 → tr₁.read1 = tr₂.read1 → tr₁ = tr₂)

/-- Standalone two-tape machine for block `B`, starting at `0` and accepting at `B.numStates`. -/
def MachineBlock.toMachine (B : MachineBlock) : FR74Machine where
  startState := 0
  acceptState := B.numStates
  transitions := B.transitions

/-- Empty zero-state identity block. -/
def MachineBlock.empty : MachineBlock where
  numStates := 0
  transitions := []

/-- The empty block is well-formed. -/
theorem MachineBlock.wellFormed_empty : MachineBlock.empty.WellFormed :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Sequential composition of two blocks: exits of `B₁` (`B₁.numStates`) wire to entry `0` of `B₂`. -/
def MachineBlock.seq (B₁ B₂ : MachineBlock) : MachineBlock where
  numStates := B₁.numStates + B₂.numStates
  transitions := B₁.transitions ++ B₂.transitions.map (shiftTrans B₁.numStates)

/-- Sequential composition preserves block well-formedness. -/
theorem MachineBlock.wellFormed_seq {B₁ B₂ : MachineBlock}
    (h₁ : B₁.WellFormed) (h₂ : B₂.WellFormed) : (B₁.seq B₂).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [MachineBlock.seq, List.mem_append, List.mem_map] at htr ⊢
    rcases htr with h | ⟨t, ht, rfl⟩
    · have hb := h₁.1 tr h; omega
    · have hb := h₂.1 t ht; simp only [shiftTrans]; omega
  · intro tr₁ htr₁ tr₂ htr₂ hsrc hr0 hr1
    simp only [MachineBlock.seq, List.mem_append, List.mem_map] at htr₁ htr₂
    rcases htr₁ with h1 | ⟨t1, ht1, rfl⟩ <;> rcases htr₂ with h2 | ⟨t2, ht2, rfl⟩
    · exact h₁.2 tr₁ h1 tr₂ h2 hsrc hr0 hr1
    · have hb1 := h₁.1 tr₁ h1; simp only [shiftTrans] at hsrc; omega
    · have hb2 := h₁.1 tr₂ h2; simp only [shiftTrans] at hsrc; omega
    · simp only [shiftTrans] at hsrc hr0 hr1
      have heq := h₂.2 t1 ht1 t2 ht2 (by omega) hr0 hr1
      rw [heq]

/-- Sequential composition of a list of blocks. -/
def MachineBlock.seqList : List MachineBlock → MachineBlock
  | [] => .empty
  | B :: Bs => B.seq (seqList Bs)

/-- List sequential composition preserves well-formedness. -/
theorem MachineBlock.wellFormed_seqList {Bs : List MachineBlock}
    (h : ∀ B ∈ Bs, B.WellFormed) : (MachineBlock.seqList Bs).WellFormed := by
  induction Bs with
  | nil => exact MachineBlock.wellFormed_empty
  | cons B rest ih =>
    exact MachineBlock.wellFormed_seq (h B (by simp))
      (ih (fun B' hB' => h B' (List.mem_cons_of_mem B hB')))

/-- Monotonicity of single-step transitions under transition-list inclusion. -/
theorem stepRel_mono {M₁ M₂ : FR74Machine}
    (h : ∀ tr ∈ M₁.transitions, tr ∈ M₂.transitions)
    {c c' : Cfg} (hs : StepRel M₁ c c') : StepRel M₂ c c' := by
  rcases hs with ⟨tr, hmem, rest⟩
  exact ⟨tr, h tr hmem, rest⟩

/-- Monotonicity of multi-step runs under transition-list inclusion. -/
theorem steps_mono {M₁ M₂ : FR74Machine}
    (h : ∀ tr ∈ M₁.transitions, tr ∈ M₂.transitions)
    {t : Nat} {c c' : Cfg} (hs : Steps M₁ t c c') : Steps M₂ t c c' := by
  induction hs with
  | zero _ => exact Steps.zero _
  | succ hstep _ ih => exact Steps.succ (stepRel_mono h hstep) ih

/-- Shifting a single step by state offset `off`. -/
theorem stepRel_shift {M₁ M₂ : FR74Machine} {off : Nat}
    (h : ∀ tr ∈ M₁.transitions, shiftTrans off tr ∈ M₂.transitions)
    {c c' : Cfg} (hs : StepRel M₁ c c') :
    StepRel M₂ (shiftCfg off c) (shiftCfg off c') := by
  rcases hs with ⟨tr, hmem, hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
  refine ⟨shiftTrans off tr, h tr hmem, ?_, hr0, hr1, ?_, hh0, hh1, ht0, ht1⟩
  · simp [shiftCfg, shiftTrans, hsrc]
  · simp [shiftCfg, shiftTrans, hdst]

/-- Shifting a multi-step run by state offset `off`. -/
theorem steps_shift {M₁ M₂ : FR74Machine} {off : Nat}
    (h : ∀ tr ∈ M₁.transitions, shiftTrans off tr ∈ M₂.transitions)
    {t : Nat} {c c' : Cfg} (hs : Steps M₁ t c c') :
    Steps M₂ t (shiftCfg off c) (shiftCfg off c') := by
  induction hs with
  | zero _ => exact Steps.zero _
  | succ hstep _ ih => exact Steps.succ (stepRel_shift h hstep) ih

/-- Composing runs of `B₁` and `B₂` inside `B₁.seq B₂`. -/
theorem steps_seq {B₁ B₂ : MachineBlock} {t₁ t₂ : Nat} {c₀ c₁ c₁' c₂ : Cfg}
    (h₁ : Steps B₁.toMachine t₁ c₀ c₁)
    (h₂ : Steps B₂.toMachine t₂ c₁' c₂)
    (hc : c₁ = shiftCfg B₁.numStates c₁') :
    Steps (B₁.seq B₂).toMachine (t₁ + t₂) c₀ (shiftCfg B₁.numStates c₂) := by
  have hm₁ : Steps (B₁.seq B₂).toMachine t₁ c₀ c₁ :=
    steps_mono (fun tr htr => List.mem_append_left _ htr) h₁
  have hm₂ : Steps (B₁.seq B₂).toMachine t₂ (shiftCfg B₁.numStates c₁') (shiftCfg B₁.numStates c₂) :=
    steps_shift (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)) h₂
  rw [← hc] at hm₂
  exact Steps.trans hm₁ hm₂

/-- All three symbols of the two-tape alphabet `{blank, bit0, bit1}`. -/
def allSyms : List Sym := [.blank, .bit0, .bit1]

/-- Exhaustive membership in `allSyms`. -/
theorem mem_allSyms (s : Sym) : s ∈ allSyms := by
  cases s <;> simp [allSyms]

/-- Deterministic stay-in-place jump transitions from state `src` to state `dst` on all symbol pairs. -/
def jumpTransitions (src dst : Nat) : List Trans :=
  allSyms.flatMap (fun s0 =>
    allSyms.map (fun s1 =>
      { src := src, dst := dst, read0 := s0, read1 := s1,
        write0 := s0, dir0 := .stay, write1 := s1, dir1 := .stay }))

/-- Splice a preprocessing block `B` in front of an arbitrary machine `D`: runs `B` from `0` to
`B.numStates`, performs one stay-jump into `D.startState` shifted by `B.numStates + 1`, and then
executes `D` shifted by `B.numStates + 1`. -/
def MachineBlock.splice (B : MachineBlock) (D : FR74Machine) : FR74Machine where
  startState := 0
  acceptState := B.numStates + 1 + D.acceptState
  transitions :=
    B.transitions ++
    jumpTransitions B.numStates (B.numStates + 1 + D.startState) ++
    D.transitions.map (shiftTrans (B.numStates + 1))

private theorem cfg_ext {c₁ c₂ : Cfg}
    (hs : c₁.state = c₂.state) (h0 : c₁.head0 = c₂.head0) (h1 : c₁.head1 = c₂.head1)
    (ht0 : c₁.tape0 = c₂.tape0) (ht1 : c₁.tape1 = c₂.tape1) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hs h0 h1 ht0 ht1; subst hs h0 h1 ht0 ht1; rfl

private theorem tapeUpdate_same_eq (f : Nat → Sym) (i : Nat) :
    tapeUpdate f i (f i) = f := by
  funext j; simp only [tapeUpdate]; split_ifs with h
  · rw [h]
  · rfl

private theorem splice_step_det_lt {B : MachineBlock} (hB : B.WellFormed) (D : FR74Machine)
    {c c₁ c₂ : Cfg} (hlt : c.state < B.numStates)
    (h₁ : StepRel (B.splice D) c c₁) (h₂ : StepRel (B.splice D) c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨t1, ht1, hs1, hr01, hr11, hd1, hh01, hh11, htp01, htp11⟩
  rcases h₂ with ⟨t2, ht2, hs2, hr02, hr12, hd2, hh02, hh12, htp02, htp12⟩
  have hmem1 : t1 ∈ B.transitions := by
    simp only [MachineBlock.splice, List.mem_append, List.mem_map, jumpTransitions,
      List.mem_flatMap] at ht1
    rcases ht1 with (h | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact h
    · simp only at hs1; omega
    · simp only [shiftTrans] at hs1; omega
  have hmem2 : t2 ∈ B.transitions := by
    simp only [MachineBlock.splice, List.mem_append, List.mem_map, jumpTransitions,
      List.mem_flatMap] at ht2
    rcases ht2 with (h | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact h
    · simp only at hs2; omega
    · simp only [shiftTrans] at hs2; omega
  have heq : t1 = t2 := hB.2 t1 hmem1 t2 hmem2 (by omega) (by rw [← hr01, hr02]) (by rw [← hr11, hr12])
  subst heq
  exact cfg_ext (by rw [hd1, hd2]) (by rw [hh01, hh02]) (by rw [hh11, hh12])
    (by rw [htp01, htp02]) (by rw [htp11, htp12])

private theorem splice_steps_split {B : MachineBlock} (hB : B.WellFormed) (D : FR74Machine)
    {t₁ t : Nat} {c₀ c₁ c_end : Cfg}
    (hrun : Steps B.toMachine t₁ c₀ c₁)
    (hacc : c_end.state = (B.splice D).acceptState)
    (hfull : Steps (B.splice D) t c₀ c_end) :
    ∃ t₂, t = t₁ + t₂ ∧ Steps (B.splice D) t₂ c₁ c_end := by
  induction hrun generalizing t with
  | zero _ => exact ⟨t, by omega, hfull⟩
  | @succ t' a b c hstep hrest ih =>
    rcases hstep with ⟨tr, htr, hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
    have hlt : a.state < B.numStates := by rw [hsrc]; exact (hB.1 tr htr).1
    have hne : a.state ≠ c_end.state := by
      rw [hacc]; simp only [MachineBlock.splice]; omega
    cases hfull with
    | zero => exact absurd rfl hne
    | succ hstep' hrest' =>
      have hstep_sp : StepRel (B.splice D) a b :=
        ⟨tr, List.mem_append_left _ (List.mem_append_left _ htr),
          hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
      have heq := splice_step_det_lt hB D hlt hstep' hstep_sp
      subst heq
      rcases ih hrest' with ⟨t₂, rfl, hrem⟩
      exact ⟨t₂, by omega, hrem⟩

private theorem splice_steps_unshift {B : MachineBlock} (hB : B.WellFormed) (D : FR74Machine)
    {t : Nat} {c₁ c₂ : Cfg} (hge : B.numStates + 1 ≤ c₁.state)
    (hsteps : Steps (B.splice D) t c₁ c₂) :
    ∃ c₁' c₂', c₁ = shiftCfg (B.numStates + 1) c₁' ∧
      c₂ = shiftCfg (B.numStates + 1) c₂' ∧ Steps D t c₁' c₂' := by
  induction hsteps with
  | zero c =>
    refine ⟨{ c with state := c.state - (B.numStates + 1) },
      { c with state := c.state - (B.numStates + 1) }, ?_, ?_, Steps.zero _⟩
    · exact cfg_ext (by simp [shiftCfg]; omega) rfl rfl rfl rfl
    · exact cfg_ext (by simp [shiftCfg]; omega) rfl rfl rfl rfl
  | @succ t' a b c hstep hrest ih =>
    rcases hstep with ⟨tr, htr, hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
    have htrD : ∃ tr' ∈ D.transitions, tr = shiftTrans (B.numStates + 1) tr' := by
      simp only [MachineBlock.splice, List.mem_append, List.mem_map, jumpTransitions,
        List.mem_flatMap] at htr
      rcases htr with (h | ⟨_, _, _, _, rfl⟩) | ⟨tr', hmem', rfl⟩
      · have hb := (hB.1 tr h).1; omega
      · simp only at hsrc; omega
      · exact ⟨tr', hmem', rfl⟩
    rcases htrD with ⟨tr', hmem', rfl⟩
    have hb_ge : B.numStates + 1 ≤ b.state := by simp only [shiftTrans] at hdst; omega
    rcases ih hb_ge with ⟨b', c', hb_eq, hc_eq, hDrest⟩
    let a' : Cfg := { a with state := tr'.src }
    have ha_eq : a = shiftCfg (B.numStates + 1) a' :=
      cfg_ext (by simp [shiftCfg, a', shiftTrans] at hsrc ⊢; exact hsrc) rfl rfl rfl rfl
    have hstepD : StepRel D a' b' := by
      have hst_b : b'.state = tr'.dst := by
        have h1 : b.state = B.numStates + 1 + b'.state := by rw [hb_eq]; rfl
        simp only [shiftTrans] at hdst; omega
      have hh0_b : b'.head0 = b.head0 := by rw [hb_eq]; rfl
      have hh1_b : b'.head1 = b.head1 := by rw [hb_eq]; rfl
      have ht0_b : b'.tape0 = b.tape0 := by rw [hb_eq]; rfl
      have ht1_b : b'.tape1 = b.tape1 := by rw [hb_eq]; rfl
      exact ⟨tr', hmem', rfl, hr0, hr1, hst_b, by rw [hh0_b, hh0]; rfl, by rw [hh1_b, hh1]; rfl,
        by rw [ht0_b, ht0]; rfl, by rw [ht1_b, ht1]; rfl⟩
    exact ⟨a', c', ha_eq, hc_eq, Steps.succ hstepD hDrest⟩

/-- Forward simulation through `B.splice D`: if `B` transforms `w` into `out` in `t_B` steps and `D`
accepts `out` within `T` steps, then `B.splice D` accepts `w` within `t_B + 1 + T` steps. -/
theorem splice_acceptsInTime_of {B : MachineBlock} (D : FR74Machine)
    {w out : List Bool} {t_B T : Nat}
    (hB_run : Steps B.toMachine t_B (initCfg B.toMachine w)
      { state := B.numStates, head0 := 0, head1 := 0,
        tape0 := inputTape out, tape1 := fun _ => .blank })
    (hD : AcceptsInTime D out T) :
    AcceptsInTime (B.splice D) w (t_B + 1 + T) := by
  rcases hD with ⟨tD, htD, cD, hDsteps, hDacc⟩
  have h1 : Steps (B.splice D) t_B (initCfg (B.splice D) w)
      { state := B.numStates, head0 := 0, head1 := 0,
        tape0 := inputTape out, tape1 := fun _ => .blank } :=
    steps_mono (fun tr htr => List.mem_append_left _ (List.mem_append_left _ htr)) hB_run
  have hjump : StepRel (B.splice D)
      { state := B.numStates, head0 := 0, head1 := 0,
        tape0 := inputTape out, tape1 := fun _ => .blank }
      (shiftCfg (B.numStates + 1) (initCfg D out)) := by
    let trJ : Trans :=
      { src := B.numStates, dst := B.numStates + 1 + D.startState,
        read0 := inputTape out 0, read1 := .blank,
        write0 := inputTape out 0, dir0 := .stay, write1 := .blank, dir1 := .stay }
    refine ⟨trJ, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [jumpTransitions, List.mem_flatMap, List.mem_map]
      exact ⟨inputTape out 0, mem_allSyms _, .blank, mem_allSyms _, rfl⟩
    · exact (tapeUpdate_same_eq (inputTape out) 0).symm
    · exact (tapeUpdate_same_eq (fun _ => .blank) 0).symm
  have h2 : Steps (B.splice D) tD (shiftCfg (B.numStates + 1) (initCfg D out))
      (shiftCfg (B.numStates + 1) cD) :=
    steps_shift (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)) hDsteps
  have hall : Steps (B.splice D) (t_B + (tD + 1)) (initCfg (B.splice D) w)
      (shiftCfg (B.numStates + 1) cD) :=
    Steps.trans h1 (Steps.succ hjump h2)
  refine ⟨t_B + (tD + 1), by omega, shiftCfg (B.numStates + 1) cD, hall, ?_⟩
  simp [shiftCfg, MachineBlock.splice, hDacc]

/-- Backward soundness of `B.splice D`: if `B` is deterministic and transforms `w` into `out`,
then any accepting run of `B.splice D` on `w` yields an accepting run of `D` on `out`. -/
theorem splice_accepts_implies {B : MachineBlock} (hB : B.WellFormed) (D : FR74Machine)
    {w out : List Bool} {t_B : Nat}
    (hB_run : Steps B.toMachine t_B (initCfg B.toMachine w)
      { state := B.numStates, head0 := 0, head1 := 0,
        tape0 := inputTape out, tape1 := fun _ => .blank })
    (hacc : Accepts (B.splice D) w) : Accepts D out := by
  rcases hacc with ⟨t, c_end, hfull, hc_acc⟩
  have hinit : initCfg (B.splice D) w = initCfg B.toMachine w := rfl
  rw [hinit] at hfull
  rcases splice_steps_split hB D hB_run hc_acc hfull with ⟨t₂, _, hmid⟩
  cases hmid with
  | zero =>
    simp only [MachineBlock.splice] at hc_acc; omega
  | @succ t₃ _ c_after _ hjump hrest =>
    rcases hjump with ⟨tr, htr, hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
    let trJ : Trans :=
      { src := B.numStates, dst := B.numStates + 1 + D.startState,
        read0 := inputTape out 0, read1 := .blank,
        write0 := inputTape out 0, dir0 := .stay, write1 := .blank, dir1 := .stay }
    have htr_eq : tr = trJ := by
      simp only [MachineBlock.splice, List.mem_append, List.mem_map, jumpTransitions,
        List.mem_flatMap] at htr
      rcases htr with (h | ⟨s0, _, s1, _, rfl⟩) | ⟨_, _, rfl⟩
      · have hb := (hB.1 tr h).1; simp only at hsrc; omega
      · simp only at hr0 hr1; subst hr0; subst hr1; rfl
      · simp only [shiftTrans] at hsrc; omega
    subst htr_eq
    have hc_after_eq : c_after = shiftCfg (B.numStates + 1) (initCfg D out) := by
      exact cfg_ext hdst hh0 hh1
        (by rw [ht0]; exact tapeUpdate_same_eq (inputTape out) 0)
        (by rw [ht1]; exact tapeUpdate_same_eq (fun _ => .blank) 0)
    rw [hc_after_eq] at hrest
    rcases splice_steps_unshift hB D (by simp [shiftCfg]) hrest with ⟨c1', c2', h1eq, h2eq, hDrun⟩
    have hc1' : c1' = initCfg D out := by
      have hs : c1'.state = D.startState := by
        have h := congrArg Cfg.state h1eq; simp [shiftCfg, initCfg] at h; omega
      have h0 : c1'.head0 = 0 := by have h := congrArg Cfg.head0 h1eq; simpa [shiftCfg, initCfg] using h.symm
      have h1 : c1'.head1 = 0 := by have h := congrArg Cfg.head1 h1eq; simpa [shiftCfg, initCfg] using h.symm
      have ht0' : c1'.tape0 = inputTape out := by
        have h := congrArg Cfg.tape0 h1eq; simpa [shiftCfg, initCfg] using h.symm
      have ht1' : c1'.tape1 = fun _ => .blank := by
        have h := congrArg Cfg.tape1 h1eq; simpa [shiftCfg, initCfg] using h.symm
      exact cfg_ext hs h0 h1 ht0' ht1'
    have hc2'_acc : c2'.state = D.acceptState := by
      have h := congrArg Cfg.state h2eq
      simp only [shiftCfg, MachineBlock.splice] at h hc_acc
      omega
    rw [hc1'] at hDrun
    exact ⟨t₃, c2', hDrun, hc2'_acc⟩

/-- One-indexed sentinel tape: cell `0` is `.blank`, cells `1 .. bs.length` hold `bs`, and cells
`> bs.length` are `.blank`. -/
def shiftedTape (bs : List Bool) : Nat → Sym
  | 0 => .blank
  | i + 1 => match bs[i]? with
    | some b => Sym.ofBool b
    | none => .blank

/-- Cell `0` of `shiftedTape bs` is always `.blank`. -/
@[simp] theorem shiftedTape_zero (bs : List Bool) : shiftedTape bs 0 = .blank := rfl

/-- Writing `Sym.ofBool b` at cell `bs.length + 1` of `shiftedTape bs` yields `shiftedTape (bs ++ [b])`. -/
theorem tapeUpdate_shiftedTape_append (bs : List Bool) (b : Bool) :
    tapeUpdate (shiftedTape bs) (bs.length + 1) (Sym.ofBool b) = shiftedTape (bs ++ [b]) := by
  funext j
  cases j with
  | zero => simp [tapeUpdate, shiftedTape]
  | succ i =>
    simp only [tapeUpdate, shiftedTape, Nat.succ.injEq]
    split_ifs with h
    · subst h; simp
    · by_cases hlt : i < bs.length
      · simp [List.getElem?_append_left hlt]
      · have hgt : bs.length < i := by omega
        have h1 : bs[i]? = none := List.getElem?_eq_none (by omega)
        have h2 : (bs ++ [b])[i]? = none := List.getElem?_eq_none (by simp; omega)
        rw [h1, h2]

/-- Cell `bs.length + 1` of `shiftedTape bs` is `.blank`. -/
theorem shiftedTape_end (bs : List Bool) : shiftedTape bs (bs.length + 1) = .blank := by
  simp [shiftedTape]

/-- One-state block converting `initCfg (false :: rest)` into 1-indexed sentinel layout
`(shiftedTape rest, shiftedTape [], head0 = 1, head1 = 1)`. -/
def setupSentinelBlock : MachineBlock where
  numStates := 1
  transitions := [{
    src := 0, dst := 1, read0 := .bit0, read1 := .blank,
    write0 := .blank, dir0 := .right, write1 := .blank, dir1 := .right }]

/-- `setupSentinelBlock` is well-formed. -/
theorem wellFormed_setupSentinelBlock : setupSentinelBlock.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr; simp [setupSentinelBlock] at htr; subst htr; decide
  · intro t1 h1 t2 h2 _ _ _; simp [setupSentinelBlock] at h1 h2; rw [h1, h2]

/-- Exact 1-step execution of `setupSentinelBlock` on `false :: rest`. -/
theorem steps_setupSentinelBlock (rest : List Bool) :
    Steps setupSentinelBlock.toMachine 1 (initCfg setupSentinelBlock.toMachine (false :: rest))
      { state := 1, head0 := 1, head1 := 1,
        tape0 := shiftedTape rest, tape1 := shiftedTape [] } := by
  let trS : Trans :=
    { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
      write0 := .blank, dir0 := .right, write1 := .blank, dir1 := .right }
  refine Steps.succ ?_ (Steps.zero _)
  refine ⟨trS, by simp [MachineBlock.toMachine, setupSentinelBlock, trS],
    rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [initCfg, inputTape, Sym.ofBool, trS]
  · funext j; cases j with
    | zero => simp [initCfg, tapeUpdate, shiftedTape, trS]
    | succ i => simp [initCfg, tapeUpdate, inputTape, shiftedTape]
  · funext j; cases j <;> simp [initCfg, tapeUpdate, shiftedTape, trS]

/-- One-state block emitting a single bit `b` onto tape 1 while leaving tape 0 untouched. -/
def emitBitBlock (b : Bool) : MachineBlock where
  numStates := 1
  transitions := allSyms.map (fun s0 =>
    { src := 0, dst := 1, read0 := s0, read1 := .blank,
      write0 := s0, dir0 := .stay, write1 := Sym.ofBool b, dir1 := .right })

/-- `emitBitBlock b` is well-formed. -/
theorem wellFormed_emitBitBlock (b : Bool) : (emitBitBlock b).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr; simp only [emitBitBlock, List.mem_map] at htr
    rcases htr with ⟨s0, _, rfl⟩; simp only [emitBitBlock]; omega
  · intro t1 h1 t2 h2 _ hr0 _
    simp only [emitBitBlock, List.mem_map] at h1 h2
    rcases h1 with ⟨s1, _, rfl⟩; rcases h2 with ⟨s2, _, rfl⟩
    simp only at hr0; subst hr0; rfl

/-- Block emitting a constant bit string `bs` onto tape 1 while leaving tape 0 untouched. -/
def emitBitsBlock (bs : List Bool) : MachineBlock :=
  MachineBlock.seqList (bs.map emitBitBlock)

/-- `emitBitsBlock bs` has `bs.length` states. -/
theorem emitBitsBlock_numStates (bs : List Bool) : (emitBitsBlock bs).numStates = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [emitBitsBlock, List.map_cons, MachineBlock.seqList, MachineBlock.seq, emitBitBlock,
      List.length_cons] at ih ⊢
    omega

/-- `emitBitsBlock bs` is well-formed. -/
theorem wellFormed_emitBitsBlock (bs : List Bool) : (emitBitsBlock bs).WellFormed := by
  refine MachineBlock.wellFormed_seqList ?_
  intro B hB; rcases List.mem_map.mp hB with ⟨b, _, rfl⟩
  exact wellFormed_emitBitBlock b

/-- Exact execution of `emitBitsBlock bs` appending `bs` to `out` on tape 1 in `bs.length` steps. -/
theorem steps_emitBitsBlock (bs out : List Bool) (t0 : Nat → Sym) (h0 : Nat) :
    Steps (emitBitsBlock bs).toMachine bs.length
      { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
      { state := (emitBitsBlock bs).numStates, head0 := h0, head1 := (out ++ bs).length + 1,
        tape0 := t0, tape1 := shiftedTape (out ++ bs) } := by
  induction bs generalizing out with
  | nil => simp [emitBitsBlock, MachineBlock.seqList, MachineBlock.empty]; exact Steps.zero _
  | cons b rest ih =>
    have h1 : Steps (emitBitBlock b).toMachine 1
        { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
        { state := 1, head0 := h0, head1 := (out ++ [b]).length + 1,
          tape0 := t0, tape1 := shiftedTape (out ++ [b]) } := by
      let trE : Trans :=
        { src := 0, dst := 1, read0 := t0 h0, read1 := .blank,
          write0 := t0 h0, dir0 := .stay, write1 := Sym.ofBool b, dir1 := .right }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨trE, ?_, rfl, rfl, shiftedTape_end out, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [MachineBlock.toMachine, emitBitBlock, List.mem_map]
        exact ⟨t0 h0, mem_allSyms _, rfl⟩
      · simp [moveHead, trE]
      · exact (tapeUpdate_same_eq t0 h0).symm
      · exact (tapeUpdate_shiftedTape_append out b).symm
    have h2 := ih (out ++ [b])
    have hseq := steps_seq h1 h2 rfl
    have hlen : 1 + rest.length = (b :: rest).length := by simp; omega
    have happ : out ++ [b] ++ rest = out ++ (b :: rest) := by simp [List.append_assoc]
    rw [hlen, happ] at hseq
    simpa [emitBitsBlock, MachineBlock.seqList, MachineBlock.seq, emitBitBlock, shiftCfg] using hseq

/-- Two-state block rewinding `head0` from any `1 ≤ h0 ≤ rest.length + 1` back to `1` using the
cell-`0` blank sentinel on `shiftedTape rest`. -/
def rewind0Block : MachineBlock where
  numStates := 2
  transitions :=
    (allSyms.map (fun s0 =>
      { src := 0, dst := 1, read0 := s0, read1 := .blank,
        write0 := s0, dir0 := .left, write1 := .blank, dir1 := .stay })) ++
    [ { src := 1, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .left, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 1, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .left, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 2, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .right, write1 := .blank, dir1 := .stay } ]

/-- `rewind0Block` is well-formed. -/
theorem wellFormed_rewind0Block : rewind0Block.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [rewind0Block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at htr
    rcases htr with ⟨s0, _, rfl⟩ | rfl | rfl | rfl <;> (simp only [rewind0Block]; omega)
  · intro t1 h1 t2 h2 hsrc hr0 _
    simp only [rewind0Block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with ⟨s1, _, rfl⟩ | rfl | rfl | rfl <;>
      rcases h2 with ⟨s2, _, rfl⟩ | rfl | rfl | rfl <;>
      simp only at hsrc hr0 <;> first | rfl | contradiction | (subst hr0; rfl)

/-- Exact execution of `rewind0Block` from any `1 ≤ h0 ≤ rest.length + 1` back to `head0 = 1`
in `h0 + 1` steps. -/
theorem steps_rewind0Block (rest : List Bool) (t1 : Nat → Sym) (h1 : Nat)
    (ht1 : t1 h1 = .blank) {h0 : Nat} (hge : 1 ≤ h0) (hle : h0 ≤ rest.length + 1) :
    Steps rewind0Block.toMachine (h0 + 1)
      { state := 0, head0 := h0, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 }
      { state := 2, head0 := 1, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 } := by
  have hloop : ∀ m : Nat, m ≤ rest.length →
      Steps rewind0Block.toMachine (m + 1)
        { state := 1, head0 := m, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 }
        { state := 2, head0 := 1, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 } := by
    intro m
    induction m with
    | zero =>
      intro _
      let trZ : Trans :=
        { src := 1, dst := 2, read0 := .blank, read1 := .blank,
          write0 := .blank, dir0 := .right, write1 := .blank, dir1 := .stay }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨trZ, by simp [MachineBlock.toMachine, rewind0Block, trZ],
        rfl, rfl, ht1, rfl, rfl, rfl, ?_, ?_⟩
      · exact (tapeUpdate_same_eq (shiftedTape rest) 0).symm
      · dsimp only [trZ]; rw [← ht1]; exact (tapeUpdate_same_eq t1 h1).symm
    | succ m ih =>
      intro hm
      have hlt : m < rest.length := by omega
      have hcell : shiftedTape rest (m + 1) = Sym.ofBool rest[m] := by
        simp [shiftedTape, List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 1, dst := 1, read0 := Sym.ofBool rest[m], read1 := .blank,
          write0 := Sym.ofBool rest[m], dir0 := .left, write1 := .blank, dir1 := .stay }
      have htr_mem : trM ∈ rewind0Block.toMachine.transitions := by
        cases hbm : rest[m] <;> simp [trM, hbm, MachineBlock.toMachine, rewind0Block, Sym.ofBool]
      refine Steps.succ ?_ (ih (by omega))
      refine ⟨trM, htr_mem, rfl, hcell, ht1, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only [trM]; rw [← hcell]; exact (tapeUpdate_same_eq (shiftedTape rest) (m + 1)).symm
      · dsimp only [trM]; rw [← ht1]; exact (tapeUpdate_same_eq t1 h1).symm
  have hfirst : StepRel rewind0Block.toMachine
      { state := 0, head0 := h0, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 }
      { state := 1, head0 := h0 - 1, head1 := h1, tape0 := shiftedTape rest, tape1 := t1 } := by
    let trF : Trans :=
      { src := 0, dst := 1, read0 := shiftedTape rest h0, read1 := .blank,
        write0 := shiftedTape rest h0, dir0 := .left, write1 := .blank, dir1 := .stay }
    refine ⟨trF, ?_, rfl, rfl, ht1, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [MachineBlock.toMachine, rewind0Block, List.mem_append, List.mem_map]
      exact Or.inl ⟨shiftedTape rest h0, mem_allSyms _, rfl⟩
    · exact (tapeUpdate_same_eq (shiftedTape rest) h0).symm
    · dsimp only [trF]; rw [← ht1]; exact (tapeUpdate_same_eq t1 h1).symm
  have hrem := hloop (h0 - 1) (by omega)
  have hsteps := Steps.succ hfirst hrem
  have heq : (h0 - 1) + 1 + 1 = h0 + 1 := by omega
  rwa [heq] at hsteps

/-- Five-state block erasing `shiftedTape rest` on tape 0, copying `shiftedTape out` from tape 1
into `inputTape out` on tape 0, erasing tape 1, and parking both heads at cell `0`. -/
def erase0AndCopy1To0Block : MachineBlock where
  numStates := 5
  transitions :=
    [ -- State 0: walk head0 right to end of `rest`
      { src := 0, dst := 0, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 0, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 1, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .stay },
      -- State 1: erase tape0 right-to-left down to sentinel 0, then nudge head1 left
      { src := 1, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 1, read0 := .bit1, read1 := .blank,
        write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 2, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .left },
      -- State 2: rewind head1 left to sentinel 0, then step right to 1
      { src := 2, dst := 2, read0 := .blank, read1 := .bit0,
        write0 := .blank, dir0 := .stay, write1 := .bit0, dir1 := .left },
      { src := 2, dst := 2, read0 := .blank, read1 := .bit1,
        write0 := .blank, dir0 := .stay, write1 := .bit1, dir1 := .left },
      { src := 2, dst := 3, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .right },
      -- State 3: copy tape1[1..L] to tape0[0..L-1] leaving tape1 intact
      { src := 3, dst := 3, read0 := .blank, read1 := .bit0,
        write0 := .bit0, dir0 := .right, write1 := .bit0, dir1 := .right },
      { src := 3, dst := 3, read0 := .blank, read1 := .bit1,
        write0 := .bit1, dir0 := .right, write1 := .bit1, dir1 := .right },
      { src := 3, dst := 4, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .left },
      -- State 4: lockstep-rewind both heads erasing tape1[L..1] until tape1[0] = blank
      { src := 4, dst := 4, read0 := .bit0, read1 := .bit0,
        write0 := .bit0, dir0 := .left, write1 := .blank, dir1 := .left },
      { src := 4, dst := 4, read0 := .bit0, read1 := .bit1,
        write0 := .bit0, dir0 := .left, write1 := .blank, dir1 := .left },
      { src := 4, dst := 4, read0 := .bit1, read1 := .bit0,
        write0 := .bit1, dir0 := .left, write1 := .blank, dir1 := .left },
      { src := 4, dst := 4, read0 := .bit1, read1 := .bit1,
        write0 := .bit1, dir0 := .left, write1 := .blank, dir1 := .left },
      { src := 4, dst := 5, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .stay, write1 := .blank, dir1 := .stay },
      { src := 4, dst := 5, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .stay, write1 := .blank, dir1 := .stay } ]

/-- `erase0AndCopy1To0Block` is well-formed. -/
theorem wellFormed_erase0AndCopy1To0Block : erase0AndCopy1To0Block.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [erase0AndCopy1To0Block, List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro t1 h1 t2 h2 hsrc hr0 hr1
    simp only [erase0AndCopy1To0Block, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp only at hsrc hr0 hr1; try contradiction; try omega)

/-- Exact execution of `erase0AndCopy1To0Block` for any nonempty `out`, taking
`2 * rest.length + 3 * out.length + 5` steps to reach `(inputTape out, blank, head0 = 0, head1 = 0)`. -/
theorem steps_erase0AndCopy1To0Block (rest out : List Bool) (hout : 0 < out.length) :
    Steps erase0AndCopy1To0Block.toMachine (2 * rest.length + 3 * out.length + 5)
      { state := 0, head0 := 1, head1 := out.length + 1,
        tape0 := shiftedTape rest, tape1 := shiftedTape out }
      { state := 5, head0 := 0, head1 := 0,
        tape0 := inputTape out, tape1 := fun _ => .blank } := by
  have hp0 : ∀ i : Nat, i ≤ rest.length →
      Steps erase0AndCopy1To0Block.toMachine (rest.length - i + 1)
        { state := 0, head0 := i + 1, head1 := out.length + 1,
          tape0 := shiftedTape rest, tape1 := shiftedTape out }
        { state := 1, head0 := rest.length, head1 := out.length + 1,
          tape0 := shiftedTape rest, tape1 := shiftedTape out } := by
    intro i hi
    induction hrem : rest.length - i generalizing i with
    | zero =>
      have hi_eq : i = rest.length := by omega
      subst hi_eq
      let tr0 : Trans :=
        { src := 0, dst := 1, read0 := .blank, read1 := .blank,
          write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .stay }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨tr0, by simp [MachineBlock.toMachine, erase0AndCopy1To0Block, tr0],
        rfl, shiftedTape_end rest, shiftedTape_end out, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only [tr0]; rw [← shiftedTape_end rest]; exact (tapeUpdate_same_eq (shiftedTape rest) _).symm
      · dsimp only [tr0]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq (shiftedTape out) _).symm
    | succ d ih =>
      have hlt : i < rest.length := by omega
      have hcell : shiftedTape rest (i + 1) = Sym.ofBool rest[i] := by
        simp [shiftedTape, List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 0, dst := 0, read0 := Sym.ofBool rest[i], read1 := .blank,
          write0 := Sym.ofBool rest[i], dir0 := .right, write1 := .blank, dir1 := .stay }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hbi : rest[i] <;> simp [trM, hbi, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      refine Steps.succ ?_ (ih (i + 1) (by omega) (by omega))
      refine ⟨trM, htr_mem, rfl, hcell, shiftedTape_end out, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only [trM]; rw [← hcell]; exact (tapeUpdate_same_eq (shiftedTape rest) (i + 1)).symm
      · dsimp only [trM]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq (shiftedTape out) _).symm
  have hp1 : ∀ m : Nat, m ≤ rest.length →
      Steps erase0AndCopy1To0Block.toMachine (m + 1)
        { state := 1, head0 := m, head1 := out.length + 1,
          tape0 := shiftedTape (rest.take m), tape1 := shiftedTape out }
        { state := 2, head0 := 0, head1 := out.length,
          tape0 := fun _ => .blank, tape1 := shiftedTape out } := by
    intro m
    induction m with
    | zero =>
      intro _
      have hbl : shiftedTape (rest.take 0) = fun _ => .blank := by
        funext j; cases j <;> simp [shiftedTape]
      rw [hbl]
      let tr1 : Trans :=
        { src := 1, dst := 2, read0 := .blank, read1 := .blank,
          write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .left }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨tr1, by simp [MachineBlock.toMachine, erase0AndCopy1To0Block, tr1],
        rfl, rfl, shiftedTape_end out, rfl, rfl, rfl, ?_, ?_⟩
      · exact (tapeUpdate_same_eq (fun _ => .blank) 0).symm
      · dsimp only [tr1]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq (shiftedTape out) _).symm
    | succ m ih =>
      intro hm
      have hlt : m < rest.length := by omega
      have hcell : shiftedTape (rest.take (m + 1)) (m + 1) = Sym.ofBool rest[m] := by
        simp [shiftedTape, List.getElem?_take_of_lt (by omega : m < m + 1),
          List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 1, dst := 1, read0 := Sym.ofBool rest[m], read1 := .blank,
          write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .stay }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hbm : rest[m] <;> simp [trM, hbm, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      have hupd : tapeUpdate (shiftedTape (rest.take (m + 1))) (m + 1) .blank =
          shiftedTape (rest.take m) := by
        funext j; cases j with
        | zero => simp [tapeUpdate, shiftedTape]
        | succ k =>
          simp only [tapeUpdate, shiftedTape, Nat.succ.injEq]
          split_ifs with h
          · subst h; simp
          · by_cases hk : k < m
            · simp [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt (by omega : k < m + 1)]
            · have h1 : (rest.take (m + 1))[k]? = none := List.getElem?_eq_none (by simp; omega)
              have h2 : (rest.take m)[k]? = none := List.getElem?_eq_none (by simp; omega)
              rw [h1, h2]
      refine Steps.succ ?_ (ih (by omega))
      refine ⟨trM, htr_mem, rfl, hcell, shiftedTape_end out, rfl, rfl, rfl, hupd.symm, ?_⟩
      dsimp only [trM]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq (shiftedTape out) _).symm
  have hp2 : ∀ m : Nat, m ≤ out.length →
      Steps erase0AndCopy1To0Block.toMachine (m + 1)
        { state := 2, head0 := 0, head1 := m,
          tape0 := fun _ => .blank, tape1 := shiftedTape out }
        { state := 3, head0 := 0, head1 := 1,
          tape0 := fun _ => .blank, tape1 := shiftedTape out } := by
    intro m
    induction m with
    | zero =>
      intro _
      let tr2 : Trans :=
        { src := 2, dst := 3, read0 := .blank, read1 := .blank,
          write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .right }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨tr2, by simp [MachineBlock.toMachine, erase0AndCopy1To0Block, tr2],
        rfl, rfl, rfl, rfl, rfl, rfl,
        (tapeUpdate_same_eq (fun _ => .blank) 0).symm,
        (tapeUpdate_same_eq (shiftedTape out) 0).symm⟩
    | succ m ih =>
      intro hm
      have hlt : m < out.length := by omega
      have hcell : shiftedTape out (m + 1) = Sym.ofBool out[m] := by
        simp [shiftedTape, List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 2, dst := 2, read0 := .blank, read1 := Sym.ofBool out[m],
          write0 := .blank, dir0 := .stay, write1 := Sym.ofBool out[m], dir1 := .left }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hbm : out[m] <;> simp [trM, hbm, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      refine Steps.succ ?_ (ih (by omega))
      refine ⟨trM, htr_mem, rfl, rfl, hcell, rfl, rfl, rfl,
        (tapeUpdate_same_eq (fun _ => .blank) 0).symm, ?_⟩
      dsimp only [trM]; rw [← hcell]; exact (tapeUpdate_same_eq (shiftedTape out) (m + 1)).symm
  have hp3 : ∀ i : Nat, i ≤ out.length →
      Steps erase0AndCopy1To0Block.toMachine (out.length - i + 1)
        { state := 3, head0 := i, head1 := i + 1,
          tape0 := inputTape (out.take i), tape1 := shiftedTape out }
        { state := 4, head0 := out.length - 1, head1 := out.length,
          tape0 := inputTape out, tape1 := shiftedTape out } := by
    intro i hi
    induction hrem : out.length - i generalizing i with
    | zero =>
      have hi_eq : i = out.length := by omega
      subst hi_eq
      rw [List.take_length]
      have h0bl : inputTape out out.length = .blank := by simp [inputTape]
      let tr3 : Trans :=
        { src := 3, dst := 4, read0 := .blank, read1 := .blank,
          write0 := .blank, dir0 := .left, write1 := .blank, dir1 := .left }
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨tr3, by simp [MachineBlock.toMachine, erase0AndCopy1To0Block, tr3],
        rfl, h0bl, shiftedTape_end out, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only [tr3]; rw [← h0bl]; exact (tapeUpdate_same_eq (inputTape out) out.length).symm
      · dsimp only [tr3]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq (shiftedTape out) _).symm
    | succ d ih =>
      have hlt : i < out.length := by omega
      have h0bl : inputTape (out.take i) i = .blank := by simp [inputTape]
      have h1cell : shiftedTape out (i + 1) = Sym.ofBool out[i] := by
        simp [shiftedTape, List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 3, dst := 3, read0 := .blank, read1 := Sym.ofBool out[i],
          write0 := Sym.ofBool out[i], dir0 := .right,
          write1 := Sym.ofBool out[i], dir1 := .right }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hbi : out[i] <;> simp [trM, hbi, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      have hupd0 : tapeUpdate (inputTape (out.take i)) i (Sym.ofBool out[i]) =
          inputTape (out.take (i + 1)) := by
        funext j; simp only [tapeUpdate, inputTape]
        split_ifs with h
        · subst h; simp [List.getElem?_take_of_lt (by omega : j < j + 1),
            List.getElem?_eq_getElem hlt]
        · by_cases hj : j < i
          · simp [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt (by omega : j < i + 1)]
          · have h1 : (out.take i)[j]? = none := List.getElem?_eq_none (by simp; omega)
            have h2 : (out.take (i + 1))[j]? = none := List.getElem?_eq_none (by simp; omega)
            rw [h1, h2]
      refine Steps.succ ?_ (ih (i + 1) (by omega) (by omega))
      refine ⟨trM, htr_mem, rfl, h0bl, h1cell, rfl, rfl, rfl, hupd0.symm, ?_⟩
      dsimp only [trM]; rw [← h1cell]; exact (tapeUpdate_same_eq (shiftedTape out) (i + 1)).symm
  have hp4 : ∀ m : Nat, m ≤ out.length →
      Steps erase0AndCopy1To0Block.toMachine (m + 1)
        { state := 4, head0 := m - 1, head1 := m,
          tape0 := inputTape out, tape1 := shiftedTape (out.take m) }
        { state := 5, head0 := 0, head1 := 0,
          tape0 := inputTape out, tape1 := fun _ => .blank } := by
    intro m
    induction m with
    | zero =>
      intro _
      have hbl : shiftedTape (out.take 0) = fun _ => .blank := by
        funext j; cases j <;> simp [shiftedTape]
      rw [hbl]
      have h0cell : inputTape out 0 = Sym.ofBool out[0] := by
        simp [inputTape, List.getElem?_eq_getElem hout]
      let trM : Trans :=
        { src := 4, dst := 5, read0 := Sym.ofBool out[0], read1 := .blank,
          write0 := Sym.ofBool out[0], dir0 := .stay, write1 := .blank, dir1 := .stay }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hb0 : out[0] <;> simp [trM, hb0, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨trM, htr_mem, rfl, h0cell, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · dsimp only [trM]; rw [← h0cell]; exact (tapeUpdate_same_eq (inputTape out) 0).symm
      · exact (tapeUpdate_same_eq (fun _ => .blank) 0).symm
    | succ m ih =>
      intro hm
      have hlt : m < out.length := by omega
      have h0cell : inputTape out m = Sym.ofBool out[m] := by
        simp [inputTape, List.getElem?_eq_getElem hlt]
      have h1cell : shiftedTape (out.take (m + 1)) (m + 1) = Sym.ofBool out[m] := by
        simp [shiftedTape, List.getElem?_take_of_lt (by omega : m < m + 1),
          List.getElem?_eq_getElem hlt]
      let trM : Trans :=
        { src := 4, dst := 4, read0 := Sym.ofBool out[m], read1 := Sym.ofBool out[m],
          write0 := Sym.ofBool out[m], dir0 := .left, write1 := .blank, dir1 := .left }
      have htr_mem : trM ∈ erase0AndCopy1To0Block.toMachine.transitions := by
        cases hbm : out[m] <;> simp [trM, hbm, MachineBlock.toMachine, erase0AndCopy1To0Block, Sym.ofBool]
      have hupd1 : tapeUpdate (shiftedTape (out.take (m + 1))) (m + 1) .blank =
          shiftedTape (out.take m) := by
        funext j; cases j with
        | zero => simp [tapeUpdate, shiftedTape]
        | succ k =>
          simp only [tapeUpdate, shiftedTape, Nat.succ.injEq]
          split_ifs with h
          · subst h; simp
          · by_cases hk : k < m
            · simp [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt (by omega : k < m + 1)]
            · have h1 : (out.take (m + 1))[k]? = none := List.getElem?_eq_none (by simp; omega)
              have h2 : (out.take m)[k]? = none := List.getElem?_eq_none (by simp; omega)
              rw [h1, h2]
      refine Steps.succ ?_ (ih (by omega))
      refine ⟨trM, htr_mem, rfl, h0cell, h1cell, rfl, rfl, rfl, ?_, hupd1.symm⟩
      dsimp only [trM]; rw [← h0cell]; exact (tapeUpdate_same_eq (inputTape out) m).symm
  have s0 := hp0 0 (Nat.zero_le _)
  have s1 := hp1 rest.length (le_refl _)
  rw [List.take_length] at s1
  have s2 := hp2 out.length (le_refl _)
  have s3 := hp3 0 (Nat.zero_le _)
  have htake0 : inputTape (out.take 0) = fun _ => .blank := by
    funext j; simp [inputTape]
  rw [htake0] at s3
  have s4 := hp4 out.length (le_refl _)
  rw [List.take_length] at s4
  have sall := Steps.trans s0 (Steps.trans s1 (Steps.trans s2 (Steps.trans s3 s4)))
  have hsum : (rest.length - 0 + 1) + (rest.length + 1 + (out.length + 1 +
      (out.length - 0 + 1 + (out.length + 1)))) = 2 * rest.length + 3 * out.length + 5 := by omega
  rwa [hsum] at sall

/-- One-state no-op block leaving both tapes and heads unchanged (when tape 1 reads blank). -/
def nopBlock : MachineBlock where
  numStates := 1
  transitions := allSyms.map (fun s0 =>
    { src := 0, dst := 1, read0 := s0, read1 := .blank,
      write0 := s0, dir0 := .stay, write1 := .blank, dir1 := .stay })

/-- `nopBlock` is well-formed. -/
theorem wellFormed_nopBlock : nopBlock.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr; simp only [nopBlock, List.mem_map] at htr
    rcases htr with ⟨s0, _, rfl⟩; simp only [nopBlock]; omega
  · intro t1 h1 t2 h2 _ hr0 _
    simp only [nopBlock, List.mem_map] at h1 h2
    rcases h1 with ⟨s1, _, rfl⟩; rcases h2 with ⟨s2, _, rfl⟩
    simp only at hr0; subst hr0; rfl

/-- Exact 1-step execution of `nopBlock`. -/
theorem steps_nopBlock (t0 t1 : Nat → Sym) (h0 h1 : Nat) (ht1 : t1 h1 = .blank) :
    Steps nopBlock.toMachine 1
      { state := 0, head0 := h0, head1 := h1, tape0 := t0, tape1 := t1 }
      { state := 1, head0 := h0, head1 := h1, tape0 := t0, tape1 := t1 } := by
  let trN : Trans :=
    { src := 0, dst := 1, read0 := t0 h0, read1 := .blank,
      write0 := t0 h0, dir0 := .stay, write1 := .blank, dir1 := .stay }
  refine Steps.succ ?_ (Steps.zero _)
  refine ⟨trN, ?_, rfl, rfl, ht1, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [MachineBlock.toMachine, nopBlock, List.mem_map]
    exact ⟨t0 h0, mem_allSyms _, rfl⟩
  · exact (tapeUpdate_same_eq t0 h0).symm
  · dsimp only [trN]; rw [← ht1]; exact (tapeUpdate_same_eq t1 h1).symm

/-- Shift a block transition by `off`, redirecting exits (`dst = exitState`) to `target`. -/
def redirectTrans (off exitState target : Nat) (tr : Trans) : Trans :=
  { tr with
    src := off + tr.src,
    dst := if tr.dst = exitState then target else off + tr.dst }

/-- Transfer a run of a well-formed block `B` through `redirectTrans off B.numStates target`. -/
theorem steps_redirect {B : MachineBlock} (hB : B.WellFormed) {M : FR74Machine}
    {off target : Nat}
    (hmem : ∀ tr ∈ B.transitions, redirectTrans off B.numStates target tr ∈ M.transitions)
    {t : Nat} {c₀ c₁ : Cfg}
    (hsteps : Steps B.toMachine t c₀ c₁)
    (hlt0 : c₀.state < B.numStates) (hexit : c₁.state = B.numStates) :
    Steps M t (shiftCfg off c₀) { c₁ with state := target } := by
  induction hsteps with
  | zero c => omega
  | @succ t' a b c hstep hrest ih =>
    rcases hstep with ⟨tr, htr, hsrc, hr0, hr1, hdst, hh0, hh1, ht0, ht1⟩
    have htr_b := hB.1 tr htr
    by_cases hbd : tr.dst = B.numStates
    · have ht0' : t' = 0 ∧ b = c := by
        cases hrest with
        | zero => exact ⟨rfl, rfl⟩
        | succ hstep2 _ =>
          rcases hstep2 with ⟨tr2, htr2, hsrc2, _⟩
          have hb2 := (hB.1 tr2 htr2).1; omega
      rcases ht0' with ⟨rfl, rfl⟩
      refine Steps.succ ?_ (Steps.zero _)
      refine ⟨redirectTrans off B.numStates target tr, hmem tr htr, ?_, hr0, hr1, ?_, hh0, hh1, ht0, ht1⟩
      · simp [shiftCfg, redirectTrans, hsrc]
      · simp [redirectTrans, hbd]
    · have hblt : b.state < B.numStates := by omega
      have hstep' : StepRel M (shiftCfg off a) (shiftCfg off b) := by
        refine ⟨redirectTrans off B.numStates target tr, hmem tr htr, ?_, hr0, hr1, ?_, hh0, hh1, ht0, ht1⟩
        · simp [shiftCfg, redirectTrans, hsrc]
        · simp [shiftCfg, redirectTrans, hbd, hdst]
      exact Steps.succ hstep' (ih hblt hexit)

/-- Loop block: while tape 0 reads `.bit1`, advance `head0` right and run `B`; exit on `.blank`. -/
def whileBit1Block (B : MachineBlock) : MachineBlock where
  numStates := 1 + B.numStates
  transitions :=
    [ { src := 0, dst := 1, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 1 + B.numStates, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .stay } ] ++
    B.transitions.map (redirectTrans 1 B.numStates 0)

/-- `whileBit1Block B` is well-formed whenever `B` is well-formed with `0 < B.numStates`. -/
theorem wellFormed_whileBit1Block {B : MachineBlock} (hB : B.WellFormed) (hpos : 0 < B.numStates) :
    (whileBit1Block B).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [whileBit1Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at htr ⊢
    rcases htr with (rfl | rfl) | ⟨t, ht, rfl⟩
    · simp only; omega
    · simp only; omega
    · have hb := hB.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
  · intro t1 h1 t2 h2 hsrc hr0 hr1
    simp only [whileBit1Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h1 h2
    rcases h1 with (rfl | rfl) | ⟨a, ha, rfl⟩ <;> rcases h2 with (rfl | rfl) | ⟨b, hb, rfl⟩ <;>
      simp only [redirectTrans] at hsrc hr0 hr1
    · rfl
    · contradiction
    · omega
    · contradiction
    · rfl
    · omega
    · omega
    · omega
    · have heq := hB.2 a ha b hb (by omega) hr0 hr1; rw [heq]

/-- Execution of `whileBit1Block (emitBitsBlock bs)` over a `n`-bit suffix of `true`s. -/
theorem steps_whileBit1_emitBits {bs : List Bool} (hbs : 0 < bs.length)
    (pref out : List Bool) (n : Nat) :
    Steps (whileBit1Block (emitBitsBlock bs)).toMachine (n * (bs.length + 1) + 1)
      { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ List.replicate n true), tape1 := shiftedTape out }
      { state := (whileBit1Block (emitBitsBlock bs)).numStates,
        head0 := (pref ++ List.replicate n true).length + 1,
        head1 := (out ++ (List.replicate n bs).flatten).length + 1,
        tape0 := shiftedTape (pref ++ List.replicate n true),
        tape1 := shiftedTape (out ++ (List.replicate n bs).flatten) } := by
  induction n generalizing pref out with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil, Nat.zero_mul, Nat.zero_add]
    let trE : Trans :=
      { src := 0, dst := 1 + (emitBitsBlock bs).numStates, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .stay }
    refine Steps.succ ?_ (Steps.zero _)
    refine ⟨trE, by simp [MachineBlock.toMachine, whileBit1Block, trE], rfl, shiftedTape_end pref,
      shiftedTape_end out, rfl, by simp [moveHead, trE], by simp [moveHead, trE], ?_, ?_⟩
    · dsimp only [trE]; rw [← shiftedTape_end pref]; exact (tapeUpdate_same_eq _ _).symm
    · dsimp only [trE]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq _ _).symm
  | succ n ih =>
    have hlist : pref ++ List.replicate (n + 1) true = (pref ++ [true]) ++ List.replicate n true := by
      simp [List.replicate_succ, List.append_assoc]
    have hcell : shiftedTape (pref ++ List.replicate (n + 1) true) (pref.length + 1) = .bit1 := by
      simp [shiftedTape, List.replicate_succ, Sym.ofBool]
    let tr1 : Trans :=
      { src := 0, dst := 1, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay }
    let cMid : Cfg :=
      { state := 0, head0 := (pref ++ [true]).length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ List.replicate (n + 1) true), tape1 := shiftedTape out }
    have hstep1 : StepRel (whileBit1Block (emitBitsBlock bs)).toMachine
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ List.replicate (n + 1) true), tape1 := shiftedTape out }
        (shiftCfg 1 cMid) := by
      refine ⟨tr1, by simp [MachineBlock.toMachine, whileBit1Block, tr1], rfl, hcell,
        shiftedTape_end out, rfl, by simp [cMid, shiftCfg, moveHead, tr1], rfl, ?_, ?_⟩
      · dsimp only [tr1, cMid, shiftCfg]; rw [← hcell]; exact (tapeUpdate_same_eq _ _).symm
      · dsimp only [tr1, cMid, shiftCfg]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq _ _).symm
    have hemit := steps_redirect (wellFormed_emitBitsBlock bs)
      (M := (whileBit1Block (emitBitsBlock bs)).toMachine) (off := 1) (target := 0)
      (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))
      (steps_emitBitsBlock bs out (shiftedTape (pref ++ List.replicate (n + 1) true))
        ((pref ++ [true]).length + 1))
      (by rw [emitBitsBlock_numStates]; exact hbs) rfl
    have hih := ih (pref ++ [true]) (out ++ bs)
    rw [← hlist] at hih
    have hcomb := Steps.succ hstep1 (Steps.trans hemit hih)
    have hsteps_eq : bs.length + (n * (bs.length + 1) + 1) + 1 = (n + 1) * (bs.length + 1) + 1 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    have hflat : out ++ bs ++ (List.replicate n bs).flatten =
        out ++ (List.replicate (n + 1) bs).flatten := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hsteps_eq, hflat] at hcomb
    exact hcomb

/-- Loop block: while tape 0 reads `.bit0` run `B0`, while `.bit1` run `B1`, advancing `head0` right;
exit on `.blank`. -/
def whileBit01Block (B0 B1 : MachineBlock) : MachineBlock where
  numStates := 1 + B0.numStates + B1.numStates
  transitions :=
    [ { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 1 + B0.numStates, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 1 + B0.numStates + B1.numStates, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .stay } ] ++
    B0.transitions.map (redirectTrans 1 B0.numStates 0) ++
    B1.transitions.map (redirectTrans (1 + B0.numStates) B1.numStates 0)

/-- `whileBit01Block B0 B1` is well-formed whenever both bodies are well-formed and nonempty. -/
theorem wellFormed_whileBit01Block {B0 B1 : MachineBlock}
    (h0 : B0.WellFormed) (h1 : B1.WellFormed) (hp0 : 0 < B0.numStates) (hp1 : 0 < B1.numStates) :
    (whileBit01Block B0 B1).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [whileBit01Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at htr ⊢
    rcases htr with ((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have hb := h0.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h1.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
  · intro t1 ht1 t2 ht2 hsrc hr0 hr1
    simp only [whileBit01Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht1 ht2
    rcases ht1 with ((rfl | rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases ht2 with ((rfl | rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩ <;>
      simp only [redirectTrans] at hsrc hr0 hr1
    all_goals try rfl
    all_goals try contradiction
    all_goals try (have := (h0.1 a ha).1; omega)
    all_goals try (have := (h0.1 b hb).1; omega)
    all_goals try (have := (h1.1 a ha).1; omega)
    all_goals try (have := (h1.1 b hb).1; omega)
    · have heq := h0.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h1.2 a ha b hb (by omega) hr0 hr1; rw [heq]

/-- Execution of `whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)` over a suffix `suf`. -/
theorem steps_whileBit01_emitBits {bs0 bs1 : List Bool}
    (h0 : 0 < bs0.length) (h1 : 0 < bs1.length) (pref suf out : List Bool) :
    ∃ t ≤ suf.length * (max bs0.length bs1.length + 1) + 1,
      Steps (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ suf), tape1 := shiftedTape out }
        { state := (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).numStates,
          head0 := (pref ++ suf).length + 1,
          head1 := (out ++ suf.flatMap (fun b => if b then bs1 else bs0)).length + 1,
          tape0 := shiftedTape (pref ++ suf),
          tape1 := shiftedTape (out ++ suf.flatMap (fun b => if b then bs1 else bs0)) } := by
  induction suf generalizing pref out with
  | nil =>
    simp only [List.append_nil, List.flatMap_nil]
    let B := whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)
    let trE : Trans :=
      { src := 0, dst := B.numStates, read0 := .blank, read1 := .blank,
        write0 := .blank, dir0 := .stay, write1 := .blank, dir1 := .stay }
    refine ⟨1, by omega, Steps.succ ?_ (Steps.zero _)⟩
    refine ⟨trE, by simp [B, MachineBlock.toMachine, whileBit01Block, trE], rfl,
      shiftedTape_end pref, shiftedTape_end out, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only [trE]; rw [← shiftedTape_end pref]; exact (tapeUpdate_same_eq _ _).symm
    · dsimp only [trE]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq _ _).symm
  | cons b rest ih =>
    have hlist : pref ++ b :: rest = (pref ++ [b]) ++ rest := by simp [List.append_assoc]
    have hcell : shiftedTape (pref ++ b :: rest) (pref.length + 1) = Sym.ofBool b := by
      simp [shiftedTape]
    cases b with
    | false =>
      let tr0 : Trans :=
        { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
          write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay }
      let cMid : Cfg :=
        { state := 0, head0 := (pref ++ [false]).length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ false :: rest), tape1 := shiftedTape out }
      have hstep1 : StepRel (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).toMachine
          { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
            tape0 := shiftedTape (pref ++ false :: rest), tape1 := shiftedTape out }
          (shiftCfg 1 cMid) := by
        refine ⟨tr0, by simp [MachineBlock.toMachine, whileBit01Block, tr0], rfl,
          by simpa [Sym.ofBool] using hcell, shiftedTape_end out, rfl,
          by simp [cMid, shiftCfg, moveHead, tr0], rfl, ?_, ?_⟩
        · dsimp only [tr0, cMid, shiftCfg]
          rw [← show shiftedTape (pref ++ false :: rest) (pref.length + 1) = .bit0 from
            by simpa [Sym.ofBool] using hcell]
          exact (tapeUpdate_same_eq _ _).symm
        · dsimp only [tr0, cMid, shiftCfg]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq _ _).symm
      have hemit := steps_redirect (wellFormed_emitBitsBlock bs0)
        (M := (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).toMachine)
        (off := 1) (target := 0)
        (fun tr htr => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)))
        (steps_emitBitsBlock bs0 out (shiftedTape (pref ++ false :: rest)) ((pref ++ [false]).length + 1))
        (by rw [emitBitsBlock_numStates]; exact h0) rfl
      rcases ih (pref ++ [false]) (out ++ bs0) with ⟨t2, ht2, hrun2⟩
      rw [← hlist] at hrun2
      refine ⟨1 + bs0.length + t2, ?_, ?_⟩
      · have hle : bs0.length ≤ max bs0.length bs1.length := le_max_left _ _
        simp only [List.length_cons]
        have hmul : (rest.length + 1) * (max bs0.length bs1.length + 1) =
            rest.length * (max bs0.length bs1.length + 1) + (max bs0.length bs1.length + 1) := by
          simp [Nat.add_mul]
        omega
      · have hcomb := Steps.succ hstep1 (Steps.trans hemit hrun2)
        have heqt : bs0.length + t2 + 1 = 1 + bs0.length + t2 := by omega
        have happ : out ++ bs0 ++ rest.flatMap (fun b => if b then bs1 else bs0) =
            out ++ (false :: rest).flatMap (fun b => if b then bs1 else bs0) := by
          simp [List.append_assoc]
        rwa [heqt, happ] at hcomb
    | true =>
      let tr1 : Trans :=
        { src := 0, dst := 1 + (emitBitsBlock bs0).numStates, read0 := .bit1, read1 := .blank,
          write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay }
      let cMid : Cfg :=
        { state := 0, head0 := (pref ++ [true]).length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ true :: rest), tape1 := shiftedTape out }
      have hstep1 : StepRel (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).toMachine
          { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
            tape0 := shiftedTape (pref ++ true :: rest), tape1 := shiftedTape out }
          (shiftCfg (1 + (emitBitsBlock bs0).numStates) cMid) := by
        refine ⟨tr1, by simp [MachineBlock.toMachine, whileBit01Block, tr1], rfl,
          by simpa [Sym.ofBool] using hcell, shiftedTape_end out, rfl,
          by simp [cMid, shiftCfg, moveHead, tr1], rfl, ?_, ?_⟩
        · dsimp only [tr1, cMid, shiftCfg]
          rw [← show shiftedTape (pref ++ true :: rest) (pref.length + 1) = .bit1 from
            by simpa [Sym.ofBool] using hcell]
          exact (tapeUpdate_same_eq _ _).symm
        · dsimp only [tr1, cMid, shiftCfg]; rw [← shiftedTape_end out]; exact (tapeUpdate_same_eq _ _).symm
      have hemit := steps_redirect (wellFormed_emitBitsBlock bs1)
        (M := (whileBit01Block (emitBitsBlock bs0) (emitBitsBlock bs1)).toMachine)
        (off := 1 + (emitBitsBlock bs0).numStates) (target := 0)
        (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))
        (steps_emitBitsBlock bs1 out (shiftedTape (pref ++ true :: rest)) ((pref ++ [true]).length + 1))
        (by rw [emitBitsBlock_numStates]; exact h1) rfl
      rcases ih (pref ++ [true]) (out ++ bs1) with ⟨t2, ht2, hrun2⟩
      rw [← hlist] at hrun2
      refine ⟨1 + bs1.length + t2, ?_, ?_⟩
      · have hle : bs1.length ≤ max bs0.length bs1.length := le_max_right _ _
        simp only [List.length_cons]
        have hmul : (rest.length + 1) * (max bs0.length bs1.length + 1) =
            rest.length * (max bs0.length bs1.length + 1) + (max bs0.length bs1.length + 1) := by
          simp [Nat.add_mul]
        omega
      · have hcomb := Steps.succ hstep1 (Steps.trans hemit hrun2)
        have heqt : bs1.length + t2 + 1 = 1 + bs1.length + t2 := by omega
        have happ : out ++ bs1 ++ rest.flatMap (fun b => if b then bs1 else bs0) =
            out ++ (true :: rest).flatMap (fun b => if b then bs1 else bs0) := by
          simp [List.append_assoc]
        rwa [heqt, happ] at hcomb

/-- Two-bit pair dispatch block: reads 2 bits from tape 0 (`00`, `01`, or `10`), advances `head0`
by 2, executes `B00`, `B01`, or `B10`, and exits. -/
def pairDispatchBlock (B00 B01 B10 : MachineBlock) : MachineBlock where
  numStates := 3 + B00.numStates + B01.numStates + B10.numStates
  transitions :=
    let exit := 3 + B00.numStates + B01.numStates + B10.numStates
    [ { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 2, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3 + B00.numStates, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 2, dst := 3 + B00.numStates + B01.numStates, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay } ] ++
    B00.transitions.map (redirectTrans 3 B00.numStates exit) ++
    B01.transitions.map (redirectTrans (3 + B00.numStates) B01.numStates exit) ++
    B10.transitions.map (redirectTrans (3 + B00.numStates + B01.numStates) B10.numStates exit)

/-- `pairDispatchBlock` is well-formed when all three branch blocks are well-formed and nonempty. -/
theorem wellFormed_pairDispatchBlock {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (h01 : B01.WellFormed) (h10 : B10.WellFormed)
    (p00 : 0 < B00.numStates) (p01 : 0 < B01.numStates) (p10 : 0 < B10.numStates) :
    (pairDispatchBlock B00 B01 B10).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [pairDispatchBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at htr ⊢
    rcases htr with (((rfl | rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have hb := h00.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h01.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h10.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
  · intro t1 ht1 t2 ht2 hsrc hr0 hr1
    simp only [pairDispatchBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht1 ht2
    rcases ht1 with (((rfl | rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases ht2 with (((rfl | rfl | rfl | rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩ <;>
      simp only [redirectTrans] at hsrc hr0 hr1
    all_goals try rfl
    all_goals try contradiction
    all_goals try (have := (h00.1 a ha).1; omega)
    all_goals try (have := (h00.1 b hb).1; omega)
    all_goals try (have := (h01.1 a ha).1; omega)
    all_goals try (have := (h01.1 b hb).1; omega)
    all_goals try (have := (h10.1 a ha).1; omega)
    all_goals try (have := (h10.1 b hb).1; omega)
    · have heq := h00.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h01.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h10.2 a ha b hb (by omega) hr0 hr1; rw [heq]

/-- Two-bit pair loop stopping on `10`: loops back to `0` after `B00`/`B01`, exits after `B10`. -/
def pairLoop10Block (B00 B01 B10 : MachineBlock) : MachineBlock where
  numStates := 3 + B00.numStates + B01.numStates + B10.numStates
  transitions :=
    let exit := 3 + B00.numStates + B01.numStates + B10.numStates
    [ { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 2, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3 + B00.numStates, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 2, dst := 3 + B00.numStates + B01.numStates, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay } ] ++
    B00.transitions.map (redirectTrans 3 B00.numStates 0) ++
    B01.transitions.map (redirectTrans (3 + B00.numStates) B01.numStates 0) ++
    B10.transitions.map (redirectTrans (3 + B00.numStates + B01.numStates) B10.numStates exit)

/-- `pairLoop10Block` is well-formed when all three branch blocks are well-formed and nonempty. -/
theorem wellFormed_pairLoop10Block {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (h01 : B01.WellFormed) (h10 : B10.WellFormed)
    (p00 : 0 < B00.numStates) (p01 : 0 < B01.numStates) (p10 : 0 < B10.numStates) :
    (pairLoop10Block B00 B01 B10).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [pairLoop10Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at htr ⊢
    rcases htr with (((rfl | rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have hb := h00.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h01.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h10.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
  · intro t1 ht1 t2 ht2 hsrc hr0 hr1
    simp only [pairLoop10Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht1 ht2
    rcases ht1 with (((rfl | rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases ht2 with (((rfl | rfl | rfl | rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩ <;>
      simp only [redirectTrans] at hsrc hr0 hr1
    all_goals try rfl
    all_goals try contradiction
    all_goals try (have := (h00.1 a ha).1; omega)
    all_goals try (have := (h00.1 b hb).1; omega)
    all_goals try (have := (h01.1 a ha).1; omega)
    all_goals try (have := (h01.1 b hb).1; omega)
    all_goals try (have := (h10.1 a ha).1; omega)
    all_goals try (have := (h10.1 b hb).1; omega)
    · have heq := h00.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h01.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h10.2 a ha b hb (by omega) hr0 hr1; rw [heq]

/-- Two-bit pair loop stopping on `11`: loops back to `0` after `B00`/`B01`/`B10`, exits on `11`. -/
def pairLoop11Block (B00 B01 B10 : MachineBlock) : MachineBlock where
  numStates := 3 + B00.numStates + B01.numStates + B10.numStates
  transitions :=
    let exit := 3 + B00.numStates + B01.numStates + B10.numStates
    [ { src := 0, dst := 1, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 0, dst := 2, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 1, dst := 3 + B00.numStates, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 2, dst := 3 + B00.numStates + B01.numStates, read0 := .bit0, read1 := .blank,
        write0 := .bit0, dir0 := .right, write1 := .blank, dir1 := .stay },
      { src := 2, dst := exit, read0 := .bit1, read1 := .blank,
        write0 := .bit1, dir0 := .right, write1 := .blank, dir1 := .stay } ] ++
    B00.transitions.map (redirectTrans 3 B00.numStates 0) ++
    B01.transitions.map (redirectTrans (3 + B00.numStates) B01.numStates 0) ++
    B10.transitions.map (redirectTrans (3 + B00.numStates + B01.numStates) B10.numStates 0)

/-- `pairLoop11Block` is well-formed when all three branch blocks are well-formed and nonempty. -/
theorem wellFormed_pairLoop11Block {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (h01 : B01.WellFormed) (h10 : B10.WellFormed)
    (p00 : 0 < B00.numStates) (p01 : 0 < B01.numStates) (p10 : 0 < B10.numStates) :
    (pairLoop11Block B00 B01 B10).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro tr htr
    simp only [pairLoop11Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at htr ⊢
    rcases htr with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have hb := h00.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h01.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
    · have hb := h10.1 t ht; simp only [redirectTrans]; split_ifs <;> omega
  · intro t1 ht1 t2 ht2 hsrc hr0 hr1
    simp only [pairLoop11Block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht1 ht2
    rcases ht1 with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases ht2 with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩ <;>
      simp only [redirectTrans] at hsrc hr0 hr1
    all_goals try rfl
    all_goals try contradiction
    all_goals try (have := (h00.1 a ha).1; omega)
    all_goals try (have := (h00.1 b hb).1; omega)
    all_goals try (have := (h01.1 a ha).1; omega)
    all_goals try (have := (h01.1 b hb).1; omega)
    all_goals try (have := (h10.1 a ha).1; omega)
    all_goals try (have := (h10.1 b hb).1; omega)
    · have heq := h00.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h01.2 a ha b hb (by omega) hr0 hr1; rw [heq]
    · have heq := h10.2 a ha b hb (by omega) hr0 hr1; rw [heq]

/-- Helper: reading two consecutive bits `(b1, b2)` from tape 0 in states `0 → 1|2 → dst`. -/
theorem steps_readPair {M : FR74Machine} {b1 b2 : Bool} {dst : Nat}
    (h0 :
      { src := 0, dst := if b1 then 2 else 1, read0 := Sym.ofBool b1, read1 := .blank,
        write0 := Sym.ofBool b1, dir0 := .right, write1 := .blank, dir1 := .stay } ∈ M.transitions)
    (h1 :
      { src := if b1 then 2 else 1, dst := dst, read0 := Sym.ofBool b2, read1 := .blank,
        write0 := Sym.ofBool b2, dir0 := .right, write1 := .blank, dir1 := .stay } ∈ M.transitions)
    (t0 t1 : Nat → Sym) (h0p h1p : Nat)
    (hb1 : t0 h0p = Sym.ofBool b1) (hb2 : t0 (h0p + 1) = Sym.ofBool b2) (ht1 : t1 h1p = .blank) :
    Steps M 2
      { state := 0, head0 := h0p, head1 := h1p, tape0 := t0, tape1 := t1 }
      { state := dst, head0 := h0p + 2, head1 := h1p, tape0 := t0, tape1 := t1 } := by
  have hs1 : StepRel M
      { state := 0, head0 := h0p, head1 := h1p, tape0 := t0, tape1 := t1 }
      { state := if b1 then 2 else 1, head0 := h0p + 1, head1 := h1p, tape0 := t0, tape1 := t1 } := by
    refine ⟨_, h0, rfl, hb1, ht1, rfl, rfl, rfl, ?_, ?_⟩
    · rw [← hb1]; exact (tapeUpdate_same_eq t0 h0p).symm
    · rw [← ht1]; exact (tapeUpdate_same_eq t1 h1p).symm
  have hs2 : StepRel M
      { state := if b1 then 2 else 1, head0 := h0p + 1, head1 := h1p, tape0 := t0, tape1 := t1 }
      { state := dst, head0 := h0p + 2, head1 := h1p, tape0 := t0, tape1 := t1 } := by
    refine ⟨_, h1, rfl, hb2, ht1, rfl, rfl, rfl, ?_, ?_⟩
    · rw [← hb2]; exact (tapeUpdate_same_eq t0 (h0p + 1)).symm
    · rw [← ht1]; exact (tapeUpdate_same_eq t1 h1p).symm
  exact Steps.succ hs1 (Steps.succ hs2 (Steps.zero _))

/-- Helper: reading two bits at `pref.length + 1` and `pref.length + 2` on `shiftedTape (pref ++ b1 :: b2 :: suf)`. -/
theorem shiftedTape_pair (pref suf : List Bool) (b1 b2 : Bool) :
    shiftedTape (pref ++ b1 :: b2 :: suf) (pref.length + 1) = Sym.ofBool b1 ∧
    shiftedTape (pref ++ b1 :: b2 :: suf) (pref.length + 2) = Sym.ofBool b2 := by
  constructor
  · simp [shiftedTape]
  · simp [shiftedTape]

/-- One iteration of `pairDispatchBlock` when tape 0 holds `(b1, b2) ∈ {(0,0), (0,1), (1,0)}`. -/
theorem steps_pairDispatchBlock {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (h01 : B01.WellFormed) (h10 : B10.WellFormed)
    (p00 : 0 < B00.numStates) (p01 : 0 < B01.numStates) (p10 : 0 < B10.numStates)
    (pref suf : List Bool) (b1 b2 : Bool) (hnot11 : ¬(b1 = true ∧ b2 = true))
    (out out' : List Bool) (tB : Nat)
    (hbody :
      Steps (if b1 then B10 else if b2 then B01 else B00).toMachine tB
        { state := 0, head0 := pref.length + 3, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ b1 :: b2 :: suf), tape1 := shiftedTape out }
        { state := (if b1 then B10 else if b2 then B01 else B00).numStates,
          head0 := pref.length + 3, head1 := out'.length + 1,
          tape0 := shiftedTape (pref ++ b1 :: b2 :: suf), tape1 := shiftedTape out' }) :
    Steps (pairDispatchBlock B00 B01 B10).toMachine (2 + tB)
      { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ b1 :: b2 :: suf), tape1 := shiftedTape out }
      { state := (pairDispatchBlock B00 B01 B10).numStates,
        head0 := pref.length + 3, head1 := out'.length + 1,
        tape0 := shiftedTape (pref ++ b1 :: b2 :: suf), tape1 := shiftedTape out' } := by
  have ⟨hb1, hb2⟩ := shiftedTape_pair pref suf b1 b2
  cases b1 <;> cases b2
  · have hr := steps_readPair (M := (pairDispatchBlock B00 B01 B10).toMachine) (b1 := false) (b2 := false)
      (dst := 3) (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
    have hrun := steps_redirect h00 (M := (pairDispatchBlock B00 B01 B10).toMachine)
      (off := 3) (target := (pairDispatchBlock B00 B01 B10).numStates)
      (fun tr htr => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))))
      (by simpa using hbody) p00 rfl
    exact Steps.trans hr hrun
  · have hr := steps_readPair (M := (pairDispatchBlock B00 B01 B10).toMachine) (b1 := false) (b2 := true)
      (dst := 3 + B00.numStates) (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
    have hrun := steps_redirect h01 (M := (pairDispatchBlock B00 B01 B10).toMachine)
      (off := 3 + B00.numStates) (target := (pairDispatchBlock B00 B01 B10).numStates)
      (fun tr htr => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)))
      (by simpa using hbody) p01 rfl
    exact Steps.trans hr hrun
  · have hr := steps_readPair (M := (pairDispatchBlock B00 B01 B10).toMachine) (b1 := true) (b2 := false)
      (dst := 3 + B00.numStates + B01.numStates) (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      (by simp [MachineBlock.toMachine, pairDispatchBlock, Sym.ofBool])
      _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
    have hrun := steps_redirect h10 (M := (pairDispatchBlock B00 B01 B10).toMachine)
      (off := 3 + B00.numStates + B01.numStates) (target := (pairDispatchBlock B00 B01 B10).numStates)
      (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))
      (by simpa using hbody) p10 rfl
    exact Steps.trans hr hrun
  · exact absurd ⟨rfl, rfl⟩ hnot11

/-- Execution of `pairLoop10Block` over `encodeBitsTok bits` when `B00`, `B01`, `B10` append
`bs00`, `bs01`, `bs10` in `t00`, `t01`, `t10` steps respectively. -/
theorem steps_pairLoop10_gen {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (h01 : B01.WellFormed) (h10 : B10.WellFormed)
    (p00 : 0 < B00.numStates) (p01 : 0 < B01.numStates) (p10 : 0 < B10.numStates)
    (bs00 bs01 bs10 : List Bool) (t00 t01 t10 : Nat)
    (hr00 : ∀ t0 h0 out, Steps B00.toMachine t00
      { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
      { state := B00.numStates, head0 := h0, head1 := (out ++ bs00).length + 1,
        tape0 := t0, tape1 := shiftedTape (out ++ bs00) })
    (hr01 : ∀ t0 h0 out, Steps B01.toMachine t01
      { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
      { state := B01.numStates, head0 := h0, head1 := (out ++ bs01).length + 1,
        tape0 := t0, tape1 := shiftedTape (out ++ bs01) })
    (hr10 : ∀ t0 h0 out, Steps B10.toMachine t10
      { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
      { state := B10.numStates, head0 := h0, head1 := (out ++ bs10).length + 1,
        tape0 := t0, tape1 := shiftedTape (out ++ bs10) })
    (pref bits suf out : List Bool) :
    ∃ t ≤ (bits.length + 1) * (max t00 (max t01 t10) + 2),
      Steps (pairLoop10Block B00 B01 B10).toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf), tape1 := shiftedTape out }
        { state := (pairLoop10Block B00 B01 B10).numStates,
          head0 := (pref ++ encodeBitsTok bits).length + 1,
          head1 := (out ++ bits.flatMap (fun b => if b then bs01 else bs00) ++ bs10).length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf),
          tape1 := shiftedTape (out ++ bits.flatMap (fun b => if b then bs01 else bs00) ++ bs10) } := by
  induction bits generalizing pref out with
  | nil =>
    have hlist : pref ++ encodeBitsTok [] ++ suf = pref ++ true :: false :: suf := by
      simp [encodeBitsTok, List.append_assoc]
    have ⟨hb1, hb2⟩ := shiftedTape_pair pref suf true false
    rw [← hlist] at hb1 hb2
    have hr := steps_readPair (M := (pairLoop10Block B00 B01 B10).toMachine) (b1 := true) (b2 := false)
      (dst := 3 + B00.numStates + B01.numStates)
      (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
      (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
      _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
    have hrun := steps_redirect h10 (M := (pairLoop10Block B00 B01 B10).toMachine)
      (off := 3 + B00.numStates + B01.numStates) (target := (pairLoop10Block B00 B01 B10).numStates)
      (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))
      (hr10 (shiftedTape (pref ++ encodeBitsTok [] ++ suf)) (pref.length + 3) out) p10 rfl
    refine ⟨2 + t10, ?_, ?_⟩
    · have := le_max_right t01 t10; have := le_max_right t00 (max t01 t10); simp; omega
    · have hcomb := Steps.trans hr hrun
      simpa [encodeBitsTok, List.append_assoc] using hcomb
  | cons b rest ih =>
    cases b with
    | false =>
      have hlist : pref ++ encodeBitsTok (false :: rest) ++ suf =
          pref ++ false :: false :: (encodeBitsTok rest ++ suf) := by
        simp [encodeBitsTok, List.append_assoc]
      have hlist2 : pref ++ encodeBitsTok (false :: rest) ++ suf =
          (pref ++ [false, false]) ++ encodeBitsTok rest ++ suf := by
        simp [encodeBitsTok, List.append_assoc]
      have ⟨hb1, hb2⟩ := shiftedTape_pair pref (encodeBitsTok rest ++ suf) false false
      rw [← hlist] at hb1 hb2
      have hr := steps_readPair (M := (pairLoop10Block B00 B01 B10).toMachine) (b1 := false) (b2 := false)
        (dst := 3) (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
        (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
        _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
      have hrun := steps_redirect h00 (M := (pairLoop10Block B00 B01 B10).toMachine)
        (off := 3) (target := 0)
        (fun tr htr => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))))
        (hr00 (shiftedTape (pref ++ encodeBitsTok (false :: rest) ++ suf)) (pref.length + 3) out) p00 rfl
      rcases ih (pref ++ [false, false]) (out ++ bs00) with ⟨t2, ht2, hrem⟩
      rw [← hlist2] at hrem
      have hlen_p : (pref ++ [false, false]).length + 1 = pref.length + 3 := by simp
      have hlen_end : (pref ++ [false, false] ++ encodeBitsTok rest).length =
          (pref ++ encodeBitsTok (false :: rest)).length := by
        simp [encodeBitsTok, List.append_assoc]
      rw [hlen_p, hlen_end] at hrem
      refine ⟨2 + t00 + t2, ?_, ?_⟩
      · have hle : t00 ≤ max t00 (max t01 t10) := le_max_left _ _
        simp only [List.length_cons]
        have hmul : (rest.length + 1 + 1) * (max t00 (max t01 t10) + 2) =
            (rest.length + 1) * (max t00 (max t01 t10) + 2) + (max t00 (max t01 t10) + 2) := by
          simp [Nat.add_mul]
        omega
      · have hcomb := Steps.trans (Steps.trans hr hrun) hrem
        have happ : out ++ bs00 ++ rest.flatMap (fun b => if b then bs01 else bs00) ++ bs10 =
            out ++ (false :: rest).flatMap (fun b => if b then bs01 else bs00) ++ bs10 := by
          simp [List.append_assoc]
        rwa [happ] at hcomb
    | true =>
      have hlist : pref ++ encodeBitsTok (true :: rest) ++ suf =
          pref ++ false :: true :: (encodeBitsTok rest ++ suf) := by
        simp [encodeBitsTok, List.append_assoc]
      have hlist2 : pref ++ encodeBitsTok (true :: rest) ++ suf =
          (pref ++ [false, true]) ++ encodeBitsTok rest ++ suf := by
        simp [encodeBitsTok, List.append_assoc]
      have ⟨hb1, hb2⟩ := shiftedTape_pair pref (encodeBitsTok rest ++ suf) false true
      rw [← hlist] at hb1 hb2
      have hr := steps_readPair (M := (pairLoop10Block B00 B01 B10).toMachine) (b1 := false) (b2 := true)
        (dst := 3 + B00.numStates) (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
        (by simp [MachineBlock.toMachine, pairLoop10Block, Sym.ofBool])
        _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
      have hrun := steps_redirect h01 (M := (pairLoop10Block B00 B01 B10).toMachine)
        (off := 3 + B00.numStates) (target := 0)
        (fun tr htr => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)))
        (hr01 (shiftedTape (pref ++ encodeBitsTok (true :: rest) ++ suf)) (pref.length + 3) out) p01 rfl
      rcases ih (pref ++ [false, true]) (out ++ bs01) with ⟨t2, ht2, hrem⟩
      rw [← hlist2] at hrem
      have hlen_p : (pref ++ [false, true]).length + 1 = pref.length + 3 := by simp
      have hlen_end : (pref ++ [false, true] ++ encodeBitsTok rest).length =
          (pref ++ encodeBitsTok (true :: rest)).length := by
        simp [encodeBitsTok, List.append_assoc]
      rw [hlen_p, hlen_end] at hrem
      refine ⟨2 + t01 + t2, ?_, ?_⟩
      · have hle : t01 ≤ max t00 (max t01 t10) := le_trans (le_max_left _ _) (le_max_right _ _)
        simp only [List.length_cons]
        have hmul : (rest.length + 1 + 1) * (max t00 (max t01 t10) + 2) =
            (rest.length + 1) * (max t00 (max t01 t10) + 2) + (max t00 (max t01 t10) + 2) := by
          simp [Nat.add_mul]
        omega
      · have hcomb := Steps.trans (Steps.trans hr hrun) hrem
        have happ : out ++ bs01 ++ rest.flatMap (fun b => if b then bs01 else bs00) ++ bs10 =
            out ++ (true :: rest).flatMap (fun b => if b then bs01 else bs00) ++ bs10 := by
          simp [List.append_assoc]
        rwa [happ] at hcomb

/-- One iteration of `pairLoop11Block` on `(0, 0)`, looping back to state `0` after `B00`. -/
theorem steps_pairLoop11_00 {B00 B01 B10 : MachineBlock}
    (h00 : B00.WellFormed) (p00 : 0 < B00.numStates)
    (pref suf : List Bool) (out out' : List Bool) (h0_end tB : Nat)
    (hbody : Steps B00.toMachine tB
      { state := 0, head0 := pref.length + 3, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ false :: false :: suf), tape1 := shiftedTape out }
      { state := B00.numStates, head0 := h0_end, head1 := out'.length + 1,
        tape0 := shiftedTape (pref ++ false :: false :: suf), tape1 := shiftedTape out' }) :
    Steps (pairLoop11Block B00 B01 B10).toMachine (2 + tB)
      { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ false :: false :: suf), tape1 := shiftedTape out }
      { state := 0, head0 := h0_end, head1 := out'.length + 1,
        tape0 := shiftedTape (pref ++ false :: false :: suf), tape1 := shiftedTape out' } := by
  have ⟨hb1, hb2⟩ := shiftedTape_pair pref suf false false
  have hr := steps_readPair (M := (pairLoop11Block B00 B01 B10).toMachine) (b1 := false) (b2 := false)
    (dst := 3) (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
    (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
    _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
  have hrun := steps_redirect h00 (M := (pairLoop11Block B00 B01 B10).toMachine)
    (off := 3) (target := 0)
    (fun tr htr => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))))
    hbody p00 rfl
  exact Steps.trans hr hrun

/-- Exit step of `pairLoop11Block` on `(1, 1)` in 2 steps. -/
theorem steps_pairLoop11_11 (B00 B01 B10 : MachineBlock)
    (pref suf out : List Bool) :
    Steps (pairLoop11Block B00 B01 B10).toMachine 2
      { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ true :: true :: suf), tape1 := shiftedTape out }
      { state := (pairLoop11Block B00 B01 B10).numStates,
        head0 := pref.length + 3, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ true :: true :: suf), tape1 := shiftedTape out } := by
  have ⟨hb1, hb2⟩ := shiftedTape_pair pref suf true true
  exact steps_readPair (M := (pairLoop11Block B00 B01 B10).toMachine) (b1 := true) (b2 := true)
    (dst := (pairLoop11Block B00 B01 B10).numStates)
    (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
    (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
    _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)

/-- Uniform iteration of `pairLoop11Block B B B` over any list of non-`11` two-bit tokens. -/
theorem steps_pairLoop11_uniform {B : MachineBlock} (hB : B.WellFormed) (pB : 0 < B.numStates)
    (bs : List Bool) (tB : Nat)
    (hrun : ∀ t0 h0 out, Steps B.toMachine tB
      { state := 0, head0 := h0, head1 := out.length + 1, tape0 := t0, tape1 := shiftedTape out }
      { state := B.numStates, head0 := h0, head1 := (out ++ bs).length + 1,
        tape0 := t0, tape1 := shiftedTape (out ++ bs) })
    (pref mid suf out : List Bool) (n : Nat)
    (htok : ∃ pairs : List (Bool × Bool),
      pairs.length = n ∧
      (∀ p ∈ pairs, ¬(p.1 = true ∧ p.2 = true)) ∧
      mid = pairs.flatMap (fun p => [p.1, p.2])) :
    Steps (pairLoop11Block B B B).toMachine (n * (2 + tB))
      { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
        tape0 := shiftedTape (pref ++ mid ++ suf), tape1 := shiftedTape out }
      { state := 0, head0 := (pref ++ mid).length + 1,
        head1 := (out ++ (List.replicate n bs).flatten).length + 1,
        tape0 := shiftedTape (pref ++ mid ++ suf),
        tape1 := shiftedTape (out ++ (List.replicate n bs).flatten) } := by
  rcases htok with ⟨pairs, rfl, hno11, rfl⟩
  induction pairs generalizing pref out with
  | nil => simp; exact Steps.zero _
  | cons p rest ih =>
    have hp := hno11 p (by simp)
    have hrest := fun q hq => hno11 q (List.mem_cons_of_mem p hq)
    have hlist : pref ++ (p :: rest).flatMap (fun q => [q.1, q.2]) ++ suf =
        pref ++ p.1 :: p.2 :: (rest.flatMap (fun q => [q.1, q.2]) ++ suf) := by
      simp [List.append_assoc]
    have hlist2 : pref ++ (p :: rest).flatMap (fun q => [q.1, q.2]) ++ suf =
        (pref ++ [p.1, p.2]) ++ rest.flatMap (fun q => [q.1, q.2]) ++ suf := by
      simp [List.append_assoc]
    have ⟨hb1, hb2⟩ := shiftedTape_pair pref (rest.flatMap (fun q => [q.1, q.2]) ++ suf) p.1 p.2
    rw [← hlist] at hb1 hb2
    have hstep1 : Steps (pairLoop11Block B B B).toMachine (2 + tB)
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ (p :: rest).flatMap (fun q => [q.1, q.2]) ++ suf),
          tape1 := shiftedTape out }
        { state := 0, head0 := pref.length + 3, head1 := (out ++ bs).length + 1,
          tape0 := shiftedTape (pref ++ (p :: rest).flatMap (fun q => [q.1, q.2]) ++ suf),
          tape1 := shiftedTape (out ++ bs) } := by
      rcases p with ⟨b1, b2⟩; simp only at hp hb1 hb2 ⊢
      cases b1 <;> cases b2
      · have hr := steps_readPair (M := (pairLoop11Block B B B).toMachine) (b1 := false) (b2 := false)
          (dst := 3) (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
        have hbody := steps_redirect hB (M := (pairLoop11Block B B B).toMachine) (off := 3) (target := 0)
          (fun tr htr => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))))
          (hrun (shiftedTape (pref ++ ((false, false) :: rest).flatMap (fun q => [q.1, q.2]) ++ suf))
            (pref.length + 3) out) pB rfl
        exact Steps.trans hr hbody
      · have hr := steps_readPair (M := (pairLoop11Block B B B).toMachine) (b1 := false) (b2 := true)
          (dst := 3 + B.numStates) (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
        have hbody := steps_redirect hB (M := (pairLoop11Block B B B).toMachine) (off := 3 + B.numStates) (target := 0)
          (fun tr htr => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)))
          (hrun (shiftedTape (pref ++ ((false, true) :: rest).flatMap (fun q => [q.1, q.2]) ++ suf))
            (pref.length + 3) out) pB rfl
        exact Steps.trans hr hbody
      · have hr := steps_readPair (M := (pairLoop11Block B B B).toMachine) (b1 := true) (b2 := false)
          (dst := 3 + B.numStates + B.numStates) (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          (by simp [MachineBlock.toMachine, pairLoop11Block, Sym.ofBool])
          _ _ (pref.length + 1) (out.length + 1) hb1 hb2 (shiftedTape_end out)
        have hbody := steps_redirect hB (M := (pairLoop11Block B B B).toMachine)
          (off := 3 + B.numStates + B.numStates) (target := 0)
          (fun tr htr => List.mem_append_right _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))
          (hrun (shiftedTape (pref ++ ((true, false) :: rest).flatMap (fun q => [q.1, q.2]) ++ suf))
            (pref.length + 3) out) pB rfl
        exact Steps.trans hr hbody
      · exact absurd ⟨rfl, rfl⟩ hp
    have hih := ih (pref ++ [p.1, p.2]) (out ++ bs) hrest
    rw [← hlist2] at hih
    have hlen_p : (pref ++ [p.1, p.2]).length + 1 = pref.length + 3 := by simp
    have hlen_end : (pref ++ [p.1, p.2] ++ rest.flatMap (fun q => [q.1, q.2])).length =
        (pref ++ (p :: rest).flatMap (fun q => [q.1, q.2])).length := by
      simp [List.append_assoc]
    rw [hlen_p, hlen_end] at hih
    have hcomb := Steps.trans hstep1 hih
    have hsteps_eq : (2 + tB) + rest.length * (2 + tB) = (p :: rest).length * (2 + tB) := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hflat : out ++ bs ++ (List.replicate rest.length bs).flatten =
        out ++ (List.replicate (p :: rest).length bs).flatten := by
      simp [List.replicate_succ, List.append_assoc]
    rwa [hsteps_eq, hflat] at hcomb

/-- Token-pair decomposition of `encodeMachine M`: the prefix before `[true, true]` consists of
exact `machineTokens M` two-bit pairs, none equal to `(true, true)`. -/
theorem encodeMachine_token_pairs (M : FR74Machine) :
    ∃ pairs : List (Bool × Bool),
      pairs.length = machineTokens M ∧
      (∀ p ∈ pairs, ¬(p.1 = true ∧ p.2 = true)) ∧
      encodeMachine M = pairs.flatMap (fun p => [p.1, p.2]) ++ [true, true] := by
  have hbits : ∀ bs : List Bool, ∃ ps : List (Bool × Bool),
      ps.length = bs.length + 1 ∧ (∀ p ∈ ps, ¬(p.1 = true ∧ p.2 = true)) ∧
      encodeBitsTok bs = ps.flatMap (fun p => [p.1, p.2]) := by
    intro bs
    induction bs with
    | nil =>
      refine ⟨[(true, false)], rfl, ?_, rfl⟩
      intro p hp; simp at hp; subst hp; decide
    | cons b rest ih =>
      rcases ih with ⟨ps, hlen, hno, heq⟩
      cases b with
      | false =>
        refine ⟨(false, false) :: ps, by simp [hlen], ?_, by simp [encodeBitsTok, heq]⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · decide
        · exact hno p h
      | true =>
        refine ⟨(false, true) :: ps, by simp [hlen], ?_, by simp [encodeBitsTok, heq]⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · decide
        · exact hno p h
  have hsym : ∀ s : Sym, ∃ p : Bool × Bool, ¬(p.1 = true ∧ p.2 = true) ∧ encodeSymTok s = [p.1, p.2] := by
    intro s; cases s
    · exact ⟨(false, false), by decide, rfl⟩
    · exact ⟨(false, true), by decide, rfl⟩
    · exact ⟨(true, false), by decide, rfl⟩
  have hdir : ∀ d : Dir, ∃ p : Bool × Bool, ¬(p.1 = true ∧ p.2 = true) ∧ encodeDirTok d = [p.1, p.2] := by
    intro d; cases d
    · exact ⟨(false, false), by decide, rfl⟩
    · exact ⟨(false, true), by decide, rfl⟩
    · exact ⟨(true, false), by decide, rfl⟩
  have htrs : ∀ trs : List Trans, ∃ ps : List (Bool × Bool),
      ps.length = (trs.map (fun tr =>
        1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum ∧
      (∀ p ∈ ps, ¬(p.1 = true ∧ p.2 = true)) ∧
      trs.flatMap encodeTrans = ps.flatMap (fun p => [p.1, p.2]) := by
    intro trs
    induction trs with
    | nil => exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
    | cons tr rest ih =>
      rcases hbits (natToBits tr.src) with ⟨ps1, hl1, hn1, he1⟩
      rcases hbits (natToBits tr.dst) with ⟨ps2, hl2, hn2, he2⟩
      rcases hsym tr.read0 with ⟨p1, h1, e1⟩
      rcases hsym tr.read1 with ⟨p2, h2, e2⟩
      rcases hsym tr.write0 with ⟨p3, h3, e3⟩
      rcases hdir tr.dir0 with ⟨p4, h4, e4⟩
      rcases hsym tr.write1 with ⟨p5, h5, e5⟩
      rcases hdir tr.dir1 with ⟨p6, h6, e6⟩
      rcases ih with ⟨psr, hlr, hnr, her⟩
      refine ⟨[(false, false)] ++ ps1 ++ ps2 ++ [p1, p2, p3, p4, p5, p6] ++ psr, ?_, ?_, ?_⟩
      · simp [hl1, hl2, hlr]; omega
      · intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (((rfl | h) | h) | (rfl | rfl | rfl | rfl | rfl | rfl)) | h
        · decide
        · exact hn1 p h
        · exact hn2 p h
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact hnr p h
      · simp [encodeTrans, encodeNatTok, he1, he2, e1, e2, e3, e4, e5, e6, her, List.append_assoc]
  rcases hbits (natToBits M.startState) with ⟨psS, hlS, hnS, heS⟩
  rcases hbits (natToBits M.acceptState) with ⟨psA, hlA, hnA, heA⟩
  rcases htrs M.transitions with ⟨psT, hlT, hnT, heT⟩
  refine ⟨psS ++ psA ++ psT, ?_, ?_, ?_⟩
  · simp [machineTokens, hlS, hlA, hlT]; omega
  · intro p hp; simp only [List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact hnS p h
    · exact hnA p h
    · exact hnT p h
  · simp [encodeMachine, encodeNatTok, heS, heA, heT, List.append_assoc]

end PNP.FR74Presburger
