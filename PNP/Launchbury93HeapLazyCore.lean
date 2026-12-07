/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Relation

/-!
# Launchbury (1993) Natural Semantics for Lazy Evaluation: Heap & Memoization Core

This module formalizes the syntax, heap model, and big-step natural semantics for
call-by-need (lazy) evaluation introduced by John Launchbury in
*"A natural semantics for lazy evaluation"*, POPL '93, pp. 144–154 (January 1993),
`doi:10.1145/158511.158618`.

## Key Components

1. **Normalized Launchbury Syntax (`LExpr`):**
   Variables (`var`), lambda abstractions (`lam`), normalized variable-argument
   applications (`app e x`), recursive/non-recursive bindings (`letE x e₁ e₂`),
   natural-number literals (`natLit`), and addition (`add`).
2. **Capture-Free Variable Substitution & Deterministic Binder Freshening:**
   `substVar` replaces free occurrences of a variable by another variable, and
   `freshenBinders` deterministically renames every binder (`lam` and `letE`) to
   fresh indices `≥ next`, preserving expression size, free-variable membership,
   and acyclicity while guaranteeing capture-freedom under `App`.
3. **Heaps (`Heap`), Black-Holing, and Memoizing Call-by-Need Semantics (`NeedEvalCost`):**
   - `NeedEvalCost Γ next e Δ next' z c` models Launchbury's big-step call-by-need
     semantics with an explicit fresh-name counter `next` and exact evaluation step
     count `c`.
   - The `var` rule removes `x` from `Γ` before evaluating its bound thunk
     (**black-holing**, detecting direct self-referential cycles without looping)
     and writes the evaluated value back via `heapUpdate Δ x z` (**memoizing update**),
     so subsequent lookups of `x` hit the cached value directly.
   - `NeedEval` is the uncosted projection `∃ c, NeedEvalCost ... c`.
4. **Structural Invariants, Determinism, Acyclicity, and Computable Evaluator:**
   - Value preservation (`needEvalCost_isVal`), positive cost (`needEvalCost_cost_pos`),
     fresh-counter monotonicity (`needEvalCost_next_le`), heap domain monotonicity
     (`needEvalCost_dom_mono`), variable-bound freshness (`needEvalCost_allVarsLt`),
     unique-key preservation (`needEvalCost_nodup`), exact determinism
     (`needEvalCost_det`), reachability isolation (`needEvalCost_preserves_notReach`),
     and graph-acyclicity preservation (`needEvalCost_preserves_acyclicHeap`).
   - Executable fuel-bounded evaluator (`evalNeedFuel`) proven both sound and
     complete with respect to `NeedEvalCost`.

## Prior Art & Honest Scope Disclosure

Call-by-need operational semantics originates with Launchbury (POPL 1993,
`doi:10.1145/158511.158618`), further refined into abstract machines by Sestoft (1997)
and equational calculi by Ariola & Felleisen (1997). Notable prior mechanizations include
Joachim Breitner's Isabelle/HOL AFP development `Launchbury` (2013) as well as Coq and
Lean call-by-need formalizations. This development models single-binding `letE` with
an explicit fresh-name counter and integer addition rather than mutually recursive
binding groups or algebraic constructors with `case`.
-/

namespace PNP.Launchbury93HeapLazyCore

/-- Heap pointer / variable identifier. -/
abbrev Var := Nat

/-- Normalized Launchbury expression syntax (applications take a variable argument). -/
inductive LExpr : Type
  | var (x : Var)
  | lam (y : Var) (body : LExpr)
  | app (e : LExpr) (x : Var)
  | letE (x : Var) (e₁ : LExpr) (e₂ : LExpr)
  | natLit (n : Nat)
  | add (e₁ e₂ : LExpr)
  deriving DecidableEq, Repr, BEq

/-- Structural AST size of a Launchbury expression (strictly positive). -/
def LExpr.size : LExpr → Nat
  | .var _ => 1
  | .lam _ b => 1 + b.size
  | .app e _ => 1 + e.size
  | .letE _ e₁ e₂ => 1 + e₁.size + e₂.size
  | .natLit _ => 1
  | .add e₁ e₂ => 1 + e₁.size + e₂.size

/-- Recognizes weak head normal form values (`lam` and `natLit`). -/
def LExpr.isVal : LExpr → Bool
  | .lam _ _ => true
  | .natLit _ => true
  | _ => false

/-- List of free variables occurring in an `LExpr` (with recursive `letE` scope). -/
def LExpr.freeVars : LExpr → List Var
  | .var x => [x]
  | .lam y b => b.freeVars.filter (· != y)
  | .app e x => x :: e.freeVars
  | .letE x e₁ e₂ => (e₁.freeVars ++ e₂.freeVars).filter (· != x)
  | .natLit _ => []
  | .add e₁ e₂ => e₁.freeVars ++ e₂.freeVars

/-- Predicate asserting that every variable (free or bound) in `e` is strictly below `bound`. -/
def LExpr.allVarsLt (bound : Nat) : LExpr → Prop
  | .var x => x < bound
  | .lam y b => y < bound ∧ b.allVarsLt bound
  | .app e x => e.allVarsLt bound ∧ x < bound
  | .letE x e₁ e₂ => x < bound ∧ e₁.allVarsLt bound ∧ e₂.allVarsLt bound
  | .natLit _ => True
  | .add e₁ e₂ => e₁.allVarsLt bound ∧ e₂.allVarsLt bound

/-- Predicate asserting that every binder (`lam` and `letE`) in `e` is at least `lo`. -/
def LExpr.bindersGe (lo : Nat) : LExpr → Prop
  | .var _ => True
  | .lam y b => lo ≤ y ∧ b.bindersGe lo
  | .app e _ => e.bindersGe lo
  | .letE x e₁ e₂ => lo ≤ x ∧ e₁.bindersGe lo ∧ e₂.bindersGe lo
  | .natLit _ => True
  | .add e₁ e₂ => e₁.bindersGe lo ∧ e₂.bindersGe lo

/-- Predicate asserting that every `letE x e₁ e₂` in `e` is non-recursive (`x ∉ e₁.freeVars`). -/
def LExpr.acyclic : LExpr → Prop
  | .var _ => True
  | .lam _ b => b.acyclic
  | .app e _ => e.acyclic
  | .letE x e₁ e₂ => x ∉ e₁.freeVars ∧ e₁.acyclic ∧ e₂.acyclic
  | .natLit _ => True
  | .add e₁ e₂ => e₁.acyclic ∧ e₂.acyclic

/-- Computable strict upper bound on all variable identifiers appearing in `e`. -/
def LExpr.maxVarBound : LExpr → Nat
  | .var x => x + 1
  | .lam y b => max (y + 1) b.maxVarBound
  | .app e x => max e.maxVarBound (x + 1)
  | .letE x e₁ e₂ => max (x + 1) (max e₁.maxVarBound e₂.maxVarBound)
  | .natLit _ => 0
  | .add e₁ e₂ => max e₁.maxVarBound e₂.maxVarBound

/-- Monotonicity of `allVarsLt` in the upper bound. -/
theorem LExpr.allVarsLt.mono {e : LExpr} {b₁ b₂ : Nat} (h : e.allVarsLt b₁) (hle : b₁ ≤ b₂) :
    e.allVarsLt b₂ := by
  induction e with
  | var x => exact Nat.lt_of_lt_of_le h hle
  | lam y b ih => exact ⟨Nat.lt_of_lt_of_le h.1 hle, ih h.2⟩
  | app e x ih => exact ⟨ih h.1, Nat.lt_of_lt_of_le h.2 hle⟩
  | letE x e₁ e₂ ih₁ ih₂ =>
      exact ⟨Nat.lt_of_lt_of_le h.1 hle, ih₁ h.2.1, ih₂ h.2.2⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Every variable in `e` is strictly below `e.maxVarBound`. -/
theorem LExpr.allVarsLt_maxVarBound (e : LExpr) : e.allVarsLt e.maxVarBound := by
  induction e with
  | var x => exact Nat.lt_succ_self x
  | lam y b ih =>
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self y) (Nat.le_max_left _ _),
             ih.mono (Nat.le_max_right _ _)⟩
  | app e x ih =>
      exact ⟨ih.mono (Nat.le_max_left _ _),
             Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_right _ _)⟩
  | letE x e₁ e₂ ih₁ ih₂ =>
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_left _ _), ?_, ?_⟩
      · exact ih₁.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact ih₂.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ =>
      exact ⟨ih₁.mono (Nat.le_max_left _ _),
             ih₂.mono (Nat.le_max_right _ _)⟩

/-- Every free variable of `e` is strictly below `bound` whenever `e.allVarsLt bound`. -/
theorem LExpr.mem_freeVars_lt {e : LExpr} {bound x : Nat}
    (h : e.allVarsLt bound) (hx : x ∈ e.freeVars) : x < bound := by
  induction e with
  | var z =>
      simp only [LExpr.freeVars, List.mem_singleton] at hx
      exact hx ▸ h
  | lam y b ih =>
      simp only [LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hx
      exact ih h.2 hx.1
  | app e z ih =>
      simp only [LExpr.freeVars, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.2
      · exact ih h.1 hx
  | letE z e₁ e₂ ih₁ ih₂ =>
      simp only [LExpr.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hx
      rcases hx.1 with h1 | h2
      · exact ih₁ h.2.1 h1
      · exact ih₂ h.2.2 h2
  | natLit _ => simp [LExpr.freeVars] at hx
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [LExpr.freeVars, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact ih₁ h.1 h1
      · exact ih₂ h.2 h2

/-- Antitonicity of `bindersGe` in the lower bound. -/
theorem LExpr.bindersGe.mono {e : LExpr} {lo₁ lo₂ : Nat}
    (h : e.bindersGe lo₂) (hle : lo₁ ≤ lo₂) : e.bindersGe lo₁ := by
  induction e with
  | var _ => trivial
  | lam y b ih => exact ⟨Nat.le_trans hle h.1, ih h.2⟩
  | app e _ ih => exact ih h
  | letE x e₁ e₂ ih₁ ih₂ => exact ⟨Nat.le_trans hle h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-! ## Variable Substitution and Deterministic Binder Freshening -/

/-- Substitutes free occurrences of variable `y` with variable `x` inside `e`. -/
def substVar : LExpr → Var → Var → LExpr
  | .var z, y, x => if z = y then .var x else .var z
  | .lam z b, y, x => if z = y then .lam z b else .lam z (substVar b y x)
  | .app e z, y, x => .app (substVar e y x) (if z = y then x else z)
  | .letE z e₁ e₂, y, x =>
      if z = y then .letE z e₁ e₂
      else .letE z (substVar e₁ y x) (substVar e₂ y x)
  | .natLit n, _, _ => .natLit n
  | .add e₁ e₂, y, x => .add (substVar e₁ y x) (substVar e₂ y x)

/-- Variable substitution preserves AST size identically. -/
@[simp] theorem substVar_size (e : LExpr) (y x : Var) : (substVar e y x).size = e.size := by
  induction e with
  | var z => by_cases h : z = y <;> simp [substVar, h, LExpr.size]
  | lam z b ih => by_cases h : z = y <;> simp [substVar, h, LExpr.size, ih]
  | app e z ih => simp [substVar, LExpr.size, ih]
  | letE z e₁ e₂ ih₁ ih₂ => by_cases h : z = y <;> simp [substVar, h, LExpr.size, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substVar, LExpr.size, ih₁, ih₂]

/-- Substituting a variable for itself is the identity. -/
@[simp] theorem substVar_self (e : LExpr) (y : Var) : substVar e y y = e := by
  induction e with
  | var z => by_cases h : z = y <;> simp [substVar, h]
  | lam z b ih => by_cases h : z = y <;> simp [substVar, h, ih]
  | app e z ih => by_cases h : z = y <;> simp [substVar, h, ih]
  | letE z e₁ e₂ ih₁ ih₂ => by_cases h : z = y <;> simp [substVar, h, ih₁, ih₂]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substVar, ih₁, ih₂]

/-- Substituting for a variable not free in `e` leaves `e` unchanged. -/
theorem substVar_of_not_mem_freeVars {e : LExpr} {y x : Var} (h : y ∉ e.freeVars) :
    substVar e y x = e := by
  induction e with
  | var z =>
      simp only [LExpr.freeVars, List.mem_singleton] at h
      have hne : z ≠ y := fun hzy => h hzy.symm
      simp [substVar, hne]
  | lam z b ih =>
      by_cases hzy : z = y
      · simp [substVar, hzy]
      · simp only [LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq, not_and] at h
        have hb : y ∉ b.freeVars := fun hmem => h hmem (Ne.symm hzy)
        simp [substVar, hzy, ih hb]
  | app e z ih =>
      simp only [LExpr.freeVars, List.mem_cons, not_or] at h
      have hne : z ≠ y := fun hzy => h.1 hzy.symm
      simp [substVar, hne, ih h.2]
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · simp [substVar, hzy]
      · simp only [LExpr.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq,
          not_and] at h
        have h1 : y ∉ e₁.freeVars := fun hmem => h (Or.inl hmem) (Ne.symm hzy)
        have h2 : y ∉ e₂.freeVars := fun hmem => h (Or.inr hmem) (Ne.symm hzy)
        simp [substVar, hzy, ih₁ h1, ih₂ h2]
  | natLit _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [LExpr.freeVars, List.mem_append, not_or] at h
      simp [substVar, ih₁ h.1, ih₂ h.2]

/-- `substVar` preserves `allVarsLt bound` whenever the replacement `x < bound`. -/
theorem substVar_allVarsLt {e : LExpr} {y x bound : Nat}
    (he : e.allVarsLt bound) (hx : x < bound) : (substVar e y x).allVarsLt bound := by
  induction e with
  | var z =>
      by_cases h : z = y
      · simp [substVar, h, LExpr.allVarsLt, hx]
      · simp [substVar, h, he]
  | lam z b ih =>
      by_cases h : z = y
      · subst h; simp only [substVar, ↓reduceIte]; exact he
      · simp only [substVar, h, ↓reduceIte, LExpr.allVarsLt]
        exact ⟨he.1, ih he.2⟩
  | app e z ih =>
      refine ⟨ih he.1, ?_⟩
      by_cases h : z = y <;> simp [h, hx, he.2]
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases h : z = y
      · subst h; simp only [substVar, ↓reduceIte]; exact he
      · simp only [substVar, h, ↓reduceIte, LExpr.allVarsLt]
        exact ⟨he.1, ih₁ he.2.1, ih₂ he.2.2⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩

/-- `substVar` preserves `bindersGe lo` identically because binders are never modified. -/
theorem substVar_bindersGe {e : LExpr} {y x lo : Nat} (h : e.bindersGe lo) :
    (substVar e y x).bindersGe lo := by
  induction e with
  | var z => by_cases hzy : z = y <;> simp [substVar, hzy, LExpr.bindersGe]
  | lam z b ih =>
      by_cases hzy : z = y
      · subst hzy; simp only [substVar, ↓reduceIte]; exact h
      · simp only [substVar, hzy, ↓reduceIte, LExpr.bindersGe]
        exact ⟨h.1, ih h.2⟩
  | app e z ih => exact ih h
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy; simp only [substVar, ↓reduceIte]; exact h
      · simp only [substVar, hzy, ↓reduceIte, LExpr.bindersGe]
        exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Free-variable containment under `substVar`: any free variable of `substVar e y x` is either
`x` (when `y ∈ e.freeVars`) or a free variable of `e` distinct from `y`. -/
theorem mem_freeVars_substVar_subset {e : LExpr} {y x v : Var}
    (hv : v ∈ (substVar e y x).freeVars) :
    (v = x ∧ y ∈ e.freeVars) ∨ (v ∈ e.freeVars ∧ v ≠ y) := by
  induction e with
  | var z =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, LExpr.freeVars, List.mem_singleton] at hv ⊢
        exact Or.inl ⟨hv, trivial⟩
      · simp only [substVar, hzy, ↓reduceIte, LExpr.freeVars, List.mem_singleton] at hv ⊢
        exact Or.inr ⟨hv, hv ▸ hzy⟩
  | lam z b ih =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hv ⊢
        exact Or.inr ⟨hv, hv.2⟩
      · simp only [substVar, hzy, ↓reduceIte, LExpr.freeVars, List.mem_filter, bne_iff_ne,
          ne_eq] at hv ⊢
        rcases ih hv.1 with ⟨rfl, hyb⟩ | ⟨hvb, hvy⟩
        · exact Or.inl ⟨rfl, hyb, Ne.symm hzy⟩
        · exact Or.inr ⟨⟨hvb, hv.2⟩, hvy⟩
  | app e z ih =>
      simp only [substVar, LExpr.freeVars, List.mem_cons] at hv ⊢
      rcases hv with rfl | hve
      · by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      · rcases ih hve with ⟨rfl, hye⟩ | ⟨hve', hvy⟩
        · exact Or.inl ⟨rfl, Or.inr hye⟩
        · exact Or.inr ⟨Or.inr hve', hvy⟩
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases hzy : z = y
      · subst hzy
        simp only [substVar, ↓reduceIte, LExpr.freeVars, List.mem_filter, List.mem_append,
          bne_iff_ne, ne_eq] at hv ⊢
        exact Or.inr ⟨hv, hv.2⟩
      · simp only [substVar, hzy, ↓reduceIte, LExpr.freeVars, List.mem_filter, List.mem_append,
          bne_iff_ne, ne_eq] at hv ⊢
        rcases hv.1 with h1 | h2
        · rcases ih₁ h1 with ⟨rfl, hy1⟩ | ⟨hv1, hvy⟩
          · exact Or.inl ⟨rfl, Or.inl hy1, Ne.symm hzy⟩
          · exact Or.inr ⟨⟨Or.inl hv1, hv.2⟩, hvy⟩
        · rcases ih₂ h2 with ⟨rfl, hy2⟩ | ⟨hv2, hvy⟩
          · exact Or.inl ⟨rfl, Or.inr hy2, Ne.symm hzy⟩
          · exact Or.inr ⟨⟨Or.inr hv2, hv.2⟩, hvy⟩
  | natLit _ => simp [substVar, LExpr.freeVars] at hv
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [substVar, LExpr.freeVars, List.mem_append] at hv ⊢
      rcases hv with h1 | h2
      · rcases ih₁ h1 with ⟨rfl, hy1⟩ | ⟨hv1, hvy⟩
        · exact Or.inl ⟨rfl, Or.inl hy1⟩
        · exact Or.inr ⟨Or.inl hv1, hvy⟩
      · rcases ih₂ h2 with ⟨rfl, hy2⟩ | ⟨hv2, hvy⟩
        · exact Or.inl ⟨rfl, Or.inr hy2⟩
        · exact Or.inr ⟨Or.inr hv2, hvy⟩

/-- Exact free-variable characterization when replacement `x` avoids every binder in `e`
(either because `e.allVarsLt x` or because `e.bindersGe lo` with `x < lo`). -/
theorem mem_freeVars_substVar_of_capture_free {e : LExpr} {y x v : Var}
    (hnc : e.allVarsLt x ∨ ∃ lo, e.bindersGe lo ∧ x < lo) :
    v ∈ (substVar e y x).freeVars ↔
      (v = x ∧ y ∈ e.freeVars) ∨ (v ∈ e.freeVars ∧ v ≠ y) := by
  constructor
  · exact mem_freeVars_substVar_subset
  · induction e with
    | var z =>
        intro hv
        by_cases hzy : z = y
        · subst hzy
          simp only [LExpr.freeVars, List.mem_singleton] at hv
          rcases hv with ⟨rfl, _⟩ | ⟨rfl, hne⟩
          · simp [substVar, LExpr.freeVars]
          · exact absurd rfl hne
        · simp only [LExpr.freeVars, List.mem_singleton] at hv
          rcases hv with ⟨_, h⟩ | ⟨rfl, _⟩
          · exact absurd h.symm hzy
          · simp [substVar, hzy, LExpr.freeVars]
    | lam z b ih =>
        intro hv
        have hzx : z ≠ x := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Nat.ne_of_lt hlt.1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlo hge.1)
        have hnc_b : b.allVarsLt x ∨ ∃ lo, b.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2
          · exact Or.inr ⟨lo, hge.2, hxlo⟩
        by_cases hzy : z = y
        · subst hzy
          simp only [LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hv
          rcases hv with ⟨_, _, hne⟩ | ⟨hvb, _⟩
          · exact absurd trivial hne
          · simp [substVar, LExpr.freeVars, hvb]
        · simp only [substVar, hzy, ↓reduceIte, LExpr.freeVars, List.mem_filter, bne_iff_ne,
            ne_eq] at hv ⊢
          rcases hv with ⟨rfl, hyb, _⟩ | ⟨⟨hvb, hvz⟩, hvy⟩
          · exact ⟨ih hnc_b (Or.inl ⟨rfl, hyb⟩), Ne.symm hzx⟩
          · exact ⟨ih hnc_b (Or.inr ⟨hvb, hvy⟩), hvz⟩
    | app e z ih =>
        intro hv
        have hnc_e : e.allVarsLt x ∨ ∃ lo, e.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.1
          · exact Or.inr ⟨lo, hge, hxlo⟩
        simp only [substVar, LExpr.freeVars, List.mem_cons] at hv ⊢
        rcases hv with ⟨rfl, rfl | hye⟩ | ⟨rfl | hve, hvy⟩
        · simp
        · exact Or.inr (ih hnc_e (Or.inl ⟨rfl, hye⟩))
        · simp [hvy]
        · exact Or.inr (ih hnc_e (Or.inr ⟨hve, hvy⟩))
    | letE z e₁ e₂ ih₁ ih₂ =>
        intro hv
        have hzx : z ≠ x := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Nat.ne_of_lt hlt.1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlo hge.1)
        have hnc₁ : e₁.allVarsLt x ∨ ∃ lo, e₁.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.1
          · exact Or.inr ⟨lo, hge.2.1, hxlo⟩
        have hnc₂ : e₂.allVarsLt x ∨ ∃ lo, e₂.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.2
          · exact Or.inr ⟨lo, hge.2.2, hxlo⟩
        by_cases hzy : z = y
        · subst hzy
          simp only [LExpr.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hv
          rcases hv with ⟨_, _, hne⟩ | ⟨hv12, _⟩
          · exact absurd trivial hne
          · simp [substVar, LExpr.freeVars, hv12]
        · simp only [substVar, hzy, ↓reduceIte, LExpr.freeVars, List.mem_filter, List.mem_append,
            bne_iff_ne, ne_eq] at hv ⊢
          rcases hv with ⟨rfl, hy1 | hy2, _⟩ | ⟨⟨hv1 | hv2, hvz⟩, hvy⟩
          · exact ⟨Or.inl (ih₁ hnc₁ (Or.inl ⟨rfl, hy1⟩)), Ne.symm hzx⟩
          · exact ⟨Or.inr (ih₂ hnc₂ (Or.inl ⟨rfl, hy2⟩)), Ne.symm hzx⟩
          · exact ⟨Or.inl (ih₁ hnc₁ (Or.inr ⟨hv1, hvy⟩)), hvz⟩
          · exact ⟨Or.inr (ih₂ hnc₂ (Or.inr ⟨hv2, hvy⟩)), hvz⟩
    | natLit _ =>
        intro hv
        rcases hv with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [LExpr.freeVars] at h
    | add e₁ e₂ ih₁ ih₂ =>
        intro hv
        have hnc₁ : e₁.allVarsLt x ∨ ∃ lo, e₁.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.1
          · exact Or.inr ⟨lo, hge.1, hxlo⟩
        have hnc₂ : e₂.allVarsLt x ∨ ∃ lo, e₂.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2
          · exact Or.inr ⟨lo, hge.2, hxlo⟩
        simp only [substVar, LExpr.freeVars, List.mem_append] at hv ⊢
        rcases hv with ⟨rfl, hy1 | hy2⟩ | ⟨hv1 | hv2, hvy⟩
        · exact Or.inl (ih₁ hnc₁ (Or.inl ⟨rfl, hy1⟩))
        · exact Or.inr (ih₂ hnc₂ (Or.inl ⟨rfl, hy2⟩))
        · exact Or.inl (ih₁ hnc₁ (Or.inr ⟨hv1, hvy⟩))
        · exact Or.inr (ih₂ hnc₂ (Or.inr ⟨hv2, hvy⟩))

/-- `substVar` preserves `LExpr.acyclic` when the replacement `x` avoids every binder in `e`. -/
theorem substVar_acyclic {e : LExpr} {y x : Var}
    (ha : e.acyclic) (hnc : e.allVarsLt x ∨ ∃ lo, e.bindersGe lo ∧ x < lo) :
    (substVar e y x).acyclic := by
  induction e with
  | var z => by_cases h : z = y <;> simp [substVar, h, LExpr.acyclic]
  | lam z b ih =>
      by_cases h : z = y
      · subst h; simp only [substVar, ↓reduceIte]; exact ha
      · simp only [substVar, h, ↓reduceIte, LExpr.acyclic]
        rcases hnc with hlt | ⟨lo, hge, hxlo⟩
        · exact ih ha (Or.inl hlt.2)
        · exact ih ha (Or.inr ⟨lo, hge.2, hxlo⟩)
  | app e z ih =>
      rcases hnc with hlt | ⟨lo, hge, hxlo⟩
      · exact ih ha (Or.inl hlt.1)
      · exact ih ha (Or.inr ⟨lo, hge, hxlo⟩)
  | letE z e₁ e₂ ih₁ ih₂ =>
      by_cases h : z = y
      · subst h; simp only [substVar, ↓reduceIte]; exact ha
      · simp only [substVar, h, ↓reduceIte, LExpr.acyclic]
        have hzx : z ≠ x := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Nat.ne_of_lt hlt.1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlo hge.1)
        have hnc₁ : e₁.allVarsLt x ∨ ∃ lo, e₁.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.1
          · exact Or.inr ⟨lo, hge.2.1, hxlo⟩
        have hnc₂ : e₂.allVarsLt x ∨ ∃ lo, e₂.bindersGe lo ∧ x < lo := by
          rcases hnc with hlt | ⟨lo, hge, hxlo⟩
          · exact Or.inl hlt.2.2
          · exact Or.inr ⟨lo, hge.2.2, hxlo⟩
        refine ⟨?_, ih₁ ha.2.1 hnc₁, ih₂ ha.2.2 hnc₂⟩
        intro hz
        rcases mem_freeVars_substVar_subset hz with ⟨hzx', _⟩ | ⟨hz1, _⟩
        · exact hzx hzx'
        · exact ha.1 hz1
  | natLit _ => trivial
  | add e₁ e₂ ih₁ ih₂ =>
      rcases hnc with hlt | ⟨lo, hge, hxlo⟩
      · exact ⟨ih₁ ha.1 (Or.inl hlt.1), ih₂ ha.2 (Or.inl hlt.2)⟩
      · exact ⟨ih₁ ha.1 (Or.inr ⟨lo, hge.1, hxlo⟩), ih₂ ha.2 (Or.inr ⟨lo, hge.2, hxlo⟩)⟩

/-- Deterministically alpha-renames every `lam` and `letE` binder in `e` to fresh identifiers
allocated sequentially from `next`, returning `(e', next')`. -/
def freshenBinders : LExpr → Nat → LExpr × Nat
  | .var z, next => (.var z, next)
  | .natLit n, next => (.natLit n, next)
  | .app e z, next =>
      (.app (freshenBinders e next).1 z, (freshenBinders e next).2)
  | .add e₁ e₂, next =>
      (.add (freshenBinders e₁ next).1 (freshenBinders e₂ (freshenBinders e₁ next).2).1,
        (freshenBinders e₂ (freshenBinders e₁ next).2).2)
  | .lam z b, next =>
      (.lam next (freshenBinders (substVar b z next) (next + 1)).1,
        (freshenBinders (substVar b z next) (next + 1)).2)
  | .letE z e₁ e₂, next =>
      (.letE next (freshenBinders (substVar e₁ z next) (next + 1)).1
        (freshenBinders (substVar e₂ z next)
          (freshenBinders (substVar e₁ z next) (next + 1)).2).1,
        (freshenBinders (substVar e₂ z next)
          (freshenBinders (substVar e₁ z next) (next + 1)).2).2)
termination_by e => e.size
decreasing_by
  all_goals simp_wf
  all_goals simp [LExpr.size]
  all_goals omega

/-- `freshenBinders` never decreases the fresh-name counter. -/
theorem freshenBinders_le (e : LExpr) (next : Nat) : next ≤ (freshenBinders e next).2 := by
  fun_induction freshenBinders e next with
  | case1 => exact Nat.le_refl _
  | case2 => exact Nat.le_refl _
  | case3 e z next ih => exact ih
  | case4 e₁ e₂ next ih₁ ih₂ => exact Nat.le_trans ih₁ ih₂
  | case5 z b next ih => exact Nat.le_trans (Nat.le_succ next) ih
  | case6 z e₁ e₂ next ih₁ ih₂ => exact Nat.le_trans (Nat.le_succ next) (Nat.le_trans ih₁ ih₂)

/-- `freshenBinders` produces an expression whose variables are all strictly below the new counter. -/
theorem freshenBinders_allVarsLt (e : LExpr) (next : Nat) (h : e.allVarsLt next) :
    (freshenBinders e next).1.allVarsLt (freshenBinders e next).2 := by
  fun_induction freshenBinders e next with
  | case1 z next => exact h
  | case2 n next => trivial
  | case3 e z next ih =>
      exact ⟨ih h.1, Nat.lt_of_lt_of_le h.2 (freshenBinders_le e next)⟩
  | case4 e₁ e₂ next ih₁ ih₂ =>
      have hle₁ := freshenBinders_le e₁ next
      have hle₂ := freshenBinders_le e₂ (freshenBinders e₁ next).2
      exact ⟨(ih₁ h.1).mono hle₂, ih₂ (h.2.mono hle₁)⟩
  | case5 z b next ih =>
      have hsub : (substVar b z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hle := freshenBinders_le (substVar b z next) (next + 1)
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle, ih hsub⟩
  | case6 z e₁ e₂ next ih₁ ih₂ =>
      have hsub₁ : (substVar e₁ z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.1.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hle₁ := freshenBinders_le (substVar e₁ z next) (next + 1)
      have hsub₂ : (substVar e₂ z next).allVarsLt (freshenBinders (substVar e₁ z next) (next + 1)).2 :=
        substVar_allVarsLt
          (h.2.2.mono (Nat.le_trans (Nat.le_succ next) hle₁))
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle₁)
      have hle₂ := freshenBinders_le (substVar e₂ z next)
        (freshenBinders (substVar e₁ z next) (next + 1)).2
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self next) (Nat.le_trans hle₁ hle₂),
             (ih₁ hsub₁).mono hle₂, ih₂ hsub₂⟩

/-- Every binder in `(freshenBinders e next).1` is at least `next`. -/
theorem freshenBinders_bindersGe (e : LExpr) (next : Nat) :
    (freshenBinders e next).1.bindersGe next := by
  fun_induction freshenBinders e next with
  | case1 => trivial
  | case2 => trivial
  | case3 e z next ih => exact ih
  | case4 e₁ e₂ next ih₁ ih₂ =>
      exact ⟨ih₁, ih₂.mono (freshenBinders_le e₁ next)⟩
  | case5 z b next ih =>
      exact ⟨Nat.le_refl next, ih.mono (Nat.le_succ next)⟩
  | case6 z e₁ e₂ next ih₁ ih₂ =>
      have hle₁ := freshenBinders_le (substVar e₁ z next) (next + 1)
      exact ⟨Nat.le_refl next, ih₁.mono (Nat.le_succ next),
             ih₂.mono (Nat.le_trans (Nat.le_succ next) hle₁)⟩

/-- `freshenBinders` preserves free-variable membership identically when `e.allVarsLt next`. -/
theorem mem_freeVars_freshenBinders (e : LExpr) (next : Nat) (h : e.allVarsLt next) (v : Var) :
    v ∈ (freshenBinders e next).1.freeVars ↔ v ∈ e.freeVars := by
  fun_induction freshenBinders e next generalizing v with
  | case1 => rfl
  | case2 => rfl
  | case3 e z next ih =>
      simp only [LExpr.freeVars, List.mem_cons]
      rw [ih h.1 v]
  | case4 e₁ e₂ next ih₁ ih₂ =>
      simp only [LExpr.freeVars, List.mem_append]
      rw [ih₁ h.1 v, ih₂ (h.2.mono (freshenBinders_le e₁ next)) v]
  | case5 z b next ih =>
      have hsub : (substVar b z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      simp only [LExpr.freeVars, List.mem_filter, bne_iff_ne, ne_eq]
      rw [ih hsub v, mem_freeVars_substVar_of_capture_free (Or.inl h.2)]
      constructor
      · rintro ⟨⟨rfl, _⟩ | ⟨hvb, hvz⟩, hvn⟩
        · exact absurd rfl hvn
        · exact ⟨hvb, hvz⟩
      · rintro ⟨hvb, hvz⟩
        have hvlt : v < next := b.mem_freeVars_lt h.2 hvb
        exact ⟨Or.inr ⟨hvb, hvz⟩, Nat.ne_of_lt hvlt⟩
  | case6 z e₁ e₂ next ih₁ ih₂ =>
      have hsub₁ : (substVar e₁ z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.1.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hle₁ := freshenBinders_le (substVar e₁ z next) (next + 1)
      have hsub₂ : (substVar e₂ z next).allVarsLt (freshenBinders (substVar e₁ z next) (next + 1)).2 :=
        substVar_allVarsLt
          (h.2.2.mono (Nat.le_trans (Nat.le_succ next) hle₁))
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle₁)
      simp only [LExpr.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq]
      rw [ih₁ hsub₁ v, ih₂ hsub₂ v,
          mem_freeVars_substVar_of_capture_free (Or.inl h.2.1),
          mem_freeVars_substVar_of_capture_free (Or.inl h.2.2)]
      constructor
      · rintro ⟨(⟨rfl, _⟩ | ⟨hv1, hvz⟩) | (⟨rfl, _⟩ | ⟨hv2, hvz⟩), hvn⟩
        · exact absurd rfl hvn
        · exact ⟨Or.inl hv1, hvz⟩
        · exact absurd rfl hvn
        · exact ⟨Or.inr hv2, hvz⟩
      · rintro ⟨hv1 | hv2, hvz⟩
        · have hvlt : v < next := e₁.mem_freeVars_lt h.2.1 hv1
          exact ⟨Or.inl (Or.inr ⟨hv1, hvz⟩), Nat.ne_of_lt hvlt⟩
        · have hvlt : v < next := e₂.mem_freeVars_lt h.2.2 hv2
          exact ⟨Or.inr (Or.inr ⟨hv2, hvz⟩), Nat.ne_of_lt hvlt⟩

/-- `freshenBinders` preserves `LExpr.acyclic` when `e.allVarsLt next`. -/
theorem freshenBinders_acyclic (e : LExpr) (next : Nat)
    (h : e.allVarsLt next) (ha : e.acyclic) : (freshenBinders e next).1.acyclic := by
  fun_induction freshenBinders e next with
  | case1 => trivial
  | case2 => trivial
  | case3 e z next ih => exact ih h.1 ha
  | case4 e₁ e₂ next ih₁ ih₂ =>
      exact ⟨ih₁ h.1 ha.1, ih₂ (h.2.mono (freshenBinders_le e₁ next)) ha.2⟩
  | case5 z b next ih =>
      have hsub : (substVar b z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      exact ih hsub (substVar_acyclic ha (Or.inl h.2))
  | case6 z e₁ e₂ next ih₁ ih₂ =>
      have hsub₁ : (substVar e₁ z next).allVarsLt (next + 1) :=
        substVar_allVarsLt (h.2.1.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hle₁ := freshenBinders_le (substVar e₁ z next) (next + 1)
      have hsub₂ : (substVar e₂ z next).allVarsLt (freshenBinders (substVar e₁ z next) (next + 1)).2 :=
        substVar_allVarsLt
          (h.2.2.mono (Nat.le_trans (Nat.le_succ next) hle₁))
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle₁)
      refine ⟨?_, ih₁ hsub₁ (substVar_acyclic ha.2.1 (Or.inl h.2.1)),
              ih₂ hsub₂ (substVar_acyclic ha.2.2 (Or.inl h.2.2))⟩
      rw [mem_freeVars_freshenBinders _ _ hsub₁ next,
          mem_freeVars_substVar_of_capture_free (Or.inl h.2.1)]
      rintro (⟨_, hz1⟩ | ⟨hn1, _⟩)
      · exact ha.1 hz1
      · exact Nat.lt_irrefl next (e₁.mem_freeVars_lt h.2.1 hn1)

/-! ## Heaps, Lookup, Removal, and Update -/

/-- A Launchbury heap maps variable pointers to unevaluated thunks or memoized values. -/
abbrev Heap := List (Var × LExpr)

/-- Looks up the first binding for variable `x` in heap `Γ`. -/
def heapLookup : Heap → Var → Option LExpr
  | [], _ => none
  | (k, e) :: rest, x => if k = x then some e else heapLookup rest x

/-- Removes every binding for variable `x` from heap `Γ` (used for black-holing). -/
def heapRemove (Γ : Heap) (x : Var) : Heap :=
  Γ.filter (fun p => p.1 != x)

/-- Updates heap `Γ` so that `x` maps uniquely to `e` at the head (memoizing update). -/
def heapUpdate (Γ : Heap) (x : Var) (e : LExpr) : Heap :=
  (x, e) :: heapRemove Γ x

/-- List of heap pointer keys bound in `Γ`. -/
def heapDom (Γ : Heap) : List Var :=
  Γ.map Prod.fst

/-- Every key and expression stored in `Γ` has all variables strictly below `bound`. -/
def HeapAllVarsLt (bound : Nat) (Γ : Heap) : Prop :=
  ∀ k e, (k, e) ∈ Γ → k < bound ∧ e.allVarsLt bound

/-- Every key in `Γ` appears at most once. -/
def HeapNoDup (Γ : Heap) : Prop :=
  (heapDom Γ).Nodup

/-- Every expression stored in `Γ` is non-recursive (`LExpr.acyclic`). -/
def HeapAcyclicExprs (Γ : Heap) : Prop :=
  ∀ k e, (k, e) ∈ Γ → e.acyclic

/-- Lookup at the head of a cons-heap when keys match. -/
@[simp] theorem heapLookup_cons_self (Γ : Heap) (x : Var) (e : LExpr) :
    heapLookup ((x, e) :: Γ) x = some e := by
  simp [heapLookup]

/-- Lookup at the head of a cons-heap when keys differ. -/
@[simp] theorem heapLookup_cons_ne (Γ : Heap) {x y : Var} (e : LExpr) (hne : x ≠ y) :
    heapLookup ((x, e) :: Γ) y = heapLookup Γ y := by
  simp [heapLookup, hne]

/-- Looking up a variable removed from `Γ` always returns `none`. -/
@[simp] theorem heapLookup_remove_self (Γ : Heap) (x : Var) :
    heapLookup (heapRemove Γ x) x = none := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      by_cases h : k = x
      · subst h
        simp only [heapRemove, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hb : (k != x) = true := bne_iff_ne.mpr h
        simp only [heapRemove, List.filter_cons, hb, ↓reduceIte, heapLookup, h]
        exact ih

/-- Removing `x` does not affect lookup of any other variable `y ≠ x`. -/
theorem heapLookup_remove_ne (Γ : Heap) {x y : Var} (hne : y ≠ x) :
    heapLookup (heapRemove Γ x) y = heapLookup Γ y := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      by_cases hkx : k = x
      · subst hkx
        have hky : k ≠ y := Ne.symm hne
        simp only [heapRemove, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          heapLookup, hky]
        exact ih
      · have hb : (k != x) = true := bne_iff_ne.mpr hkx
        by_cases hky : k = y
        · subst hky; simp only [heapRemove, List.filter_cons, hb, ↓reduceIte, heapLookup]
        · simp only [heapRemove, List.filter_cons, hb, ↓reduceIte, heapLookup, hky]
          exact ih

/-- Lookup after `heapUpdate` at the updated key returns the new expression. -/
@[simp] theorem heapLookup_update_self (Γ : Heap) (x : Var) (e : LExpr) :
    heapLookup (heapUpdate Γ x e) x = some e := by
  simp [heapUpdate]

/-- Lookup after `heapUpdate` at any other key `y ≠ x` is unchanged. -/
theorem heapLookup_update_ne (Γ : Heap) {x y : Var} (e : LExpr) (hne : y ≠ x) :
    heapLookup (heapUpdate Γ x e) y = heapLookup Γ y := by
  simp [heapUpdate, Ne.symm hne, heapLookup_remove_ne Γ hne]

/-- A successful `heapLookup` corresponds to a pair in `Γ`. -/
theorem mem_of_heapLookup_eq_some {Γ : Heap} {x : Var} {e : LExpr}
    (h : heapLookup Γ x = some e) : (x, e) ∈ Γ := by
  induction Γ with
  | nil => simp [heapLookup] at h
  | cons p rest ih =>
      rcases p with ⟨k, e'⟩
      by_cases hkx : k = x
      · subst hkx
        simp only [heapLookup, ↓reduceIte, Option.some.injEq] at h
        subst h; exact List.mem_cons_self
      · simp only [heapLookup, hkx, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- `heapLookup Γ x ≠ none` iff `x ∈ heapDom Γ`. -/
theorem heapLookup_isSome_iff_mem_dom (Γ : Heap) (x : Var) :
    (heapLookup Γ x).isSome ↔ x ∈ heapDom Γ := by
  induction Γ with
  | nil => simp [heapLookup, heapDom]
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      by_cases hkx : k = x
      · subst hkx; simp [heapLookup, heapDom]
      · simp only [heapLookup, hkx, ↓reduceIte, heapDom, List.map_cons, List.mem_cons]
        rw [ih]
        exact ⟨Or.inr, fun h => h.resolve_left (Ne.symm hkx)⟩

/-- If `x ∉ heapDom Γ`, then `heapLookup Γ x = none`. -/
theorem heapLookup_eq_none_of_not_mem_dom {Γ : Heap} {x : Var} (h : x ∉ heapDom Γ) :
    heapLookup Γ x = none := by
  cases hl : heapLookup Γ x with
  | none => rfl
  | some e =>
      exfalso
      have hm : (heapLookup Γ x).isSome := by simp [hl]
      exact h ((heapLookup_isSome_iff_mem_dom Γ x).mp hm)

/-- Removing a variable not in `heapDom Γ` leaves `Γ` unchanged. -/
theorem heapRemove_of_lookup_none {Γ : Heap} {x : Var} (h : heapLookup Γ x = none) :
    heapRemove Γ x = Γ := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      by_cases hkx : k = x
      · subst hkx; simp [heapLookup] at h
      · simp only [heapLookup, hkx, ↓reduceIte] at h
        have hb : (k != x) = true := bne_iff_ne.mpr hkx
        simp only [heapRemove, List.filter_cons, hb, ↓reduceIte]
        exact congrArg ((k, e) :: ·) (ih h)

/-- Removing an existing key strictly decreases the length of the heap. -/
theorem heapRemove_length_lt {Γ : Heap} {x : Var} {e : LExpr}
    (h : heapLookup Γ x = some e) : (heapRemove Γ x).length < Γ.length := by
  induction Γ with
  | nil => simp [heapLookup] at h
  | cons p rest ih =>
      rcases p with ⟨k, e'⟩
      by_cases hkx : k = x
      · subst hkx
        simp only [heapRemove, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · simp only [heapLookup, hkx, ↓reduceIte] at h
        have hb : (k != x) = true := bne_iff_ne.mpr hkx
        simp only [heapRemove, List.filter_cons, hb, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ (ih h)

/-- Monotonicity of `HeapAllVarsLt` in the upper bound. -/
theorem HeapAllVarsLt.mono {Γ : Heap} {b₁ b₂ : Nat}
    (h : HeapAllVarsLt b₁ Γ) (hle : b₁ ≤ b₂) : HeapAllVarsLt b₂ Γ :=
  fun k e hmem =>
    let ⟨hk, he⟩ := h k e hmem
    ⟨Nat.lt_of_lt_of_le hk hle, he.mono hle⟩

/-- `heapRemove` preserves `HeapAllVarsLt`. -/
theorem HeapAllVarsLt.remove {Γ : Heap} {bound : Nat} (h : HeapAllVarsLt bound Γ) (x : Var) :
    HeapAllVarsLt bound (heapRemove Γ x) := by
  intro k e hmem
  simp only [heapRemove, List.mem_filter] at hmem
  exact h k e hmem.1

/-- `heapUpdate` preserves `HeapAllVarsLt`. -/
theorem HeapAllVarsLt.update {Γ : Heap} {bound : Nat} {x : Var} {e : LExpr}
    (hΓ : HeapAllVarsLt bound Γ) (hx : x < bound) (he : e.allVarsLt bound) :
    HeapAllVarsLt bound (heapUpdate Γ x e) := by
  intro k e' hmem
  rcases List.mem_cons.mp hmem with hhead | htail
  · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
    exact ⟨hx, he⟩
  · exact hΓ.remove x k e' htail

/-- Under `HeapAllVarsLt bound Γ`, every key `x ≥ bound` has `heapLookup Γ x = none`. -/
theorem heapLookup_eq_none_of_ge {Γ : Heap} {bound x : Nat}
    (hΓ : HeapAllVarsLt bound Γ) (hge : bound ≤ x) : heapLookup Γ x = none := by
  cases hl : heapLookup Γ x with
  | none => rfl
  | some e =>
      have hlt := (hΓ x e (mem_of_heapLookup_eq_some hl)).1
      exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl x)

/-- `heapRemove` preserves `HeapNoDup`. -/
theorem HeapNoDup.remove {Γ : Heap} (h : HeapNoDup Γ) (x : Var) : HeapNoDup (heapRemove Γ x) := by
  unfold HeapNoDup heapDom heapRemove at *
  induction Γ with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨k, e⟩
      simp only [List.map_cons, List.nodup_cons] at h
      by_cases hkx : k = x
      · subst hkx; simp [ih h.2]
      · have hb : (k != x) = true := bne_iff_ne.mpr hkx
        simp only [List.filter_cons, hb, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨q, hqf, rfl⟩
        rw [List.mem_filter] at hqf
        exact h.1 (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)

/-- `heapUpdate` preserves `HeapNoDup`. -/
theorem HeapNoDup.update {Γ : Heap} (h : HeapNoDup Γ) (x : Var) (e : LExpr) :
    HeapNoDup (heapUpdate Γ x e) := by
  unfold HeapNoDup heapDom heapUpdate
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, h.remove x⟩
  intro hmem
  have hm := (heapLookup_isSome_iff_mem_dom (heapRemove Γ x) x).mpr hmem
  simp at hm

/-- `heapRemove` preserves `HeapAcyclicExprs`. -/
theorem HeapAcyclicExprs.remove {Γ : Heap} (h : HeapAcyclicExprs Γ) (x : Var) :
    HeapAcyclicExprs (heapRemove Γ x) := by
  intro k e hmem
  simp only [heapRemove, List.mem_filter] at hmem
  exact h k e hmem.1

/-- `heapUpdate` preserves `HeapAcyclicExprs`. -/
theorem HeapAcyclicExprs.update {Γ : Heap} {x : Var} {e : LExpr}
    (hΓ : HeapAcyclicExprs Γ) (he : e.acyclic) : HeapAcyclicExprs (heapUpdate Γ x e) := by
  intro k e' hmem
  rcases List.mem_cons.mp hmem with hhead | htail
  · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
    exact he
  · exact hΓ.remove x k e' htail

/-! ## Launchbury Natural Call-by-Need Semantics (`NeedEvalCost` and `NeedEval`) -/

/-- Launchbury (1993) natural (big-step) call-by-need semantics with explicit fresh-name
counter `next`, black-holing and memoizing update in `var`, and exact step counter `c`. -/
inductive NeedEvalCost : Heap → Nat → LExpr → Heap → Nat → LExpr → Nat → Prop
  | lam (Γ : Heap) (next : Nat) (y : Var) (body : LExpr) :
      NeedEvalCost Γ next (.lam y body) Γ next (.lam y body) 1
  | lit (Γ : Heap) (next : Nat) (n : Nat) :
      NeedEvalCost Γ next (.natLit n) Γ next (.natLit n) 1
  | add {Γ Δ₁ Δ₂ : Heap} {next next₁ next₂ : Nat} {e₁ e₂ : LExpr} {n₁ n₂ c₁ c₂ : Nat} :
      NeedEvalCost Γ next e₁ Δ₁ next₁ (.natLit n₁) c₁ →
      NeedEvalCost Δ₁ next₁ e₂ Δ₂ next₂ (.natLit n₂) c₂ →
      NeedEvalCost Γ next (.add e₁ e₂) Δ₂ next₂ (.natLit (n₁ + n₂)) (1 + c₁ + c₂)
  | app {Γ Δ Θ : Heap} {next next₁ next₂ next₃ : Nat} {e body body' z : LExpr}
        {y x : Var} {c₁ c₂ : Nat} :
      NeedEvalCost Γ next e Δ next₁ (.lam y body) c₁ →
      freshenBinders body next₁ = (body', next₂) →
      NeedEvalCost Δ next₂ (substVar body' y x) Θ next₃ z c₂ →
      NeedEvalCost Γ next (.app e x) Θ next₃ z (1 + c₁ + c₂)
  | var {Γ Δ : Heap} {next next' : Nat} {x : Var} {e z : LExpr} {c : Nat} :
      heapLookup Γ x = some e →
      NeedEvalCost (heapRemove Γ x) next e Δ next' z c →
      NeedEvalCost Γ next (.var x) (heapUpdate Δ x z) next' z (1 + c)
  | letE {Γ Δ : Heap} {next next' : Nat} {y : Var} {e₁ e₂ z : LExpr} {c : Nat} :
      NeedEvalCost ((next, substVar e₁ y next) :: Γ) (next + 1) (substVar e₂ y next)
        Δ next' z c →
      NeedEvalCost Γ next (.letE y e₁ e₂) Δ next' z (1 + c)

/-- Uncosted Launchbury call-by-need big-step evaluation judgment. -/
def NeedEval (Γ : Heap) (next : Nat) (e : LExpr) (Δ : Heap) (next' : Nat) (z : LExpr) : Prop :=
  ∃ c, NeedEvalCost Γ next e Δ next' z c

/-- Every expression returned by `NeedEvalCost` is a weak head normal form value. -/
theorem needEvalCost_isVal {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c) : z.isVal = true := by
  induction h with
  | lam => rfl
  | lit => rfl
  | add => rfl
  | app _ _ _ _ ih₂ => exact ih₂
  | var _ _ ih => exact ih
  | letE _ ih => exact ih

/-- Every `NeedEvalCost` derivation incurs at least 1 evaluation step. -/
theorem needEvalCost_cost_pos {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c) : 1 ≤ c := by
  cases h <;> omega

/-- Fresh-name counter monotonicity: `NeedEvalCost` never decreases `next`. -/
theorem needEvalCost_next_le {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c) : next ≤ next' := by
  induction h with
  | lam => exact Nat.le_refl _
  | lit => exact Nat.le_refl _
  | add _ _ ih₁ ih₂ => exact Nat.le_trans ih₁ ih₂
  | @app _ _ _ _ next₁ _ _ _ body _ _ _ _ _ _ _ hf _ ih₁ ih₂ =>
      have hle := freshenBinders_le body next₁
      rw [hf] at hle
      exact Nat.le_trans ih₁ (Nat.le_trans hle ih₂)
  | var _ _ ih => exact ih
  | letE _ ih => exact Nat.le_trans (Nat.le_succ _) ih

/-- Heap domain monotonicity: every variable bound in `Γ` remains bound in `Δ`. -/
theorem needEvalCost_dom_mono {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c) :
    ∀ w, w ∈ heapDom Γ → w ∈ heapDom Δ := by
  induction h with
  | lam => intro w hw; exact hw
  | lit => intro w hw; exact hw
  | add _ _ ih₁ ih₂ => intro w hw; exact ih₂ w (ih₁ w hw)
  | app _ _ _ ih₁ ih₂ => intro w hw; exact ih₂ w (ih₁ w hw)
  | @var Γ Δ next next' x e z c hlook _ ih =>
      intro w hw
      by_cases hwx : w = x
      · subst hwx
        simp [heapUpdate, heapDom]
      · have hrem : w ∈ heapDom (heapRemove Γ x) := by
          rw [← heapLookup_isSome_iff_mem_dom, heapLookup_remove_ne Γ hwx,
              heapLookup_isSome_iff_mem_dom]
          exact hw
        have hΔ := ih w hrem
        rw [← heapLookup_isSome_iff_mem_dom, heapLookup_update_ne Δ z hwx,
            heapLookup_isSome_iff_mem_dom]
        exact hΔ
  | letE _ ih =>
      intro w hw
      exact ih w (List.mem_cons_of_mem _ hw)

/-- Freshness invariant: `NeedEvalCost` preserves `HeapAllVarsLt` and `LExpr.allVarsLt`. -/
theorem needEvalCost_allVarsLt {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next) :
    HeapAllVarsLt next' Δ ∧ z.allVarsLt next' := by
  induction h with
  | lam => exact ⟨hΓ, he⟩
  | lit => exact ⟨hΓ, trivial⟩
  | add h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hΔ₁, _⟩ := ih₁ hΓ he.1
      exact ih₂ hΔ₁ (he.2.mono (needEvalCost_next_le h₁))
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf h₂ ih₁ ih₂ =>
      obtain ⟨hΔ, hlam⟩ := ih₁ hΓ he.1
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      rw [hf] at hfr_le hfr_lt
      have hx_lt : x < next₂ :=
        Nat.lt_of_lt_of_le he.2 (Nat.le_trans (needEvalCost_next_le h₁) hfr_le)
      exact ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt)
  | @var Γ Δ next next' x e z c hlook h₁ ih =>
      have ⟨hx, he_rhs⟩ := hΓ x e (mem_of_heapLookup_eq_some hlook)
      obtain ⟨hΔ, hz⟩ := ih (hΓ.remove x) he_rhs
      have hx' : x < next' := Nat.lt_of_lt_of_le hx (needEvalCost_next_le h₁)
      exact ⟨hΔ.update hx' hz, hz⟩
  | @letE Γ Δ next next' y e₁ e₂ z c h₁ ih =>
      have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _))
                   (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      exact ih hΓ₁ he₂'

/-- `NeedEvalCost` preserves unique heap keys (`HeapNoDup`) under freshness. -/
theorem needEvalCost_nodup {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next) (hnd : HeapNoDup Γ) :
    HeapNoDup Δ := by
  induction h with
  | lam => exact hnd
  | lit => exact hnd
  | add h₁ _ ih₁ ih₂ =>
      obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      exact ih₂ hΔ₁ (he.2.mono (needEvalCost_next_le h₁)) (ih₁ hΓ he.1 hnd)
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf _ ih₁ ih₂ =>
      obtain ⟨hΔ, hlam⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      rw [hf] at hfr_le hfr_lt
      have hx_lt : x < next₂ :=
        Nat.lt_of_lt_of_le he.2 (Nat.le_trans (needEvalCost_next_le h₁) hfr_le)
      exact ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt) (ih₁ hΓ he.1 hnd)
  | @var Γ Δ next next' x e z c hlook _ ih =>
      have ⟨_, he_rhs⟩ := hΓ x e (mem_of_heapLookup_eq_some hlook)
      exact (ih (hΓ.remove x) he_rhs (hnd.remove x)).update x z
  | @letE Γ Δ next next' y e₁ e₂ z c _ ih =>
      have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _))
                   (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have hnd₁ : HeapNoDup ((next, substVar e₁ y next) :: Γ) := by
        unfold HeapNoDup heapDom
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        have hl := heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)
        have his := (heapLookup_isSome_iff_mem_dom Γ next).mpr hmem
        simp [hl] at his
      exact ih hΓ₁ he₂' hnd₁

/-- `NeedEvalCost` preserves non-recursive expressions (`LExpr.acyclic` and `HeapAcyclicExprs`). -/
theorem needEvalCost_acyclicExprs {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic) :
    HeapAcyclicExprs Δ ∧ z.acyclic := by
  induction h with
  | lam => exact ⟨haΓ, hae⟩
  | lit => exact ⟨haΓ, trivial⟩
  | add h₁ _ ih₁ ih₂ =>
      obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ₁, _⟩ := ih₁ hΓ he.1 haΓ hae.1
      exact ih₂ hΔ₁ (he.2.mono (needEvalCost_next_le h₁)) haΔ₁ hae.2
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf _ ih₁ ih₂ =>
      obtain ⟨hΔ, hlam⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ, ha_lam⟩ := ih₁ hΓ he.1 haΓ hae
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      have hfr_ge := freshenBinders_bindersGe body next₁
      have hfr_ac := freshenBinders_acyclic body next₁ hlam.2 ha_lam
      rw [hf] at hfr_le hfr_lt hfr_ge hfr_ac
      have hx_lt1 : x < next₁ := Nat.lt_of_lt_of_le he.2 (needEvalCost_next_le h₁)
      have hx_lt2 : x < next₂ := Nat.lt_of_lt_of_le hx_lt1 hfr_le
      exact ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt2)
        haΔ (substVar_acyclic hfr_ac (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩))
  | @var Γ Δ next next' x e z c hlook _ ih =>
      have hmem := mem_of_heapLookup_eq_some hlook
      obtain ⟨haΔ, haz⟩ := ih (hΓ.remove x) (hΓ x e hmem).2 (haΓ.remove x) (haΓ x e hmem)
      exact ⟨haΔ.update haz, haz⟩
  | @letE Γ Δ next next' y e₁ e₂ z c _ ih =>
      have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _))
                   (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have ha₁' : (substVar e₁ y next).acyclic := substVar_acyclic hae.2.1 (Or.inl he.2.1)
      have ha₂' : (substVar e₂ y next).acyclic := substVar_acyclic hae.2.2 (Or.inl he.2.2)
      have haΓ₁ : HeapAcyclicExprs ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact ha₁'
        · exact haΓ k e' htail
      exact ih hΓ₁ he₂' haΓ₁ ha₂'

/-- **Exact Determinism of Launchbury Call-by-Need Evaluation** (with explicit fresh-name
counter): every `(Γ, next, e)` has at most one resulting heap, counter, value, and cost. -/
theorem needEvalCost_det {Γ Δ₁ Δ₂ : Heap} {next next₁ next₂ c₁ c₂ : Nat} {e z₁ z₂ : LExpr}
    (h₁ : NeedEvalCost Γ next e Δ₁ next₁ z₁ c₁)
    (h₂ : NeedEvalCost Γ next e Δ₂ next₂ z₂ c₂) :
    Δ₁ = Δ₂ ∧ next₁ = next₂ ∧ z₁ = z₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing Δ₂ next₂ z₂ c₂ with
  | lam =>
      cases h₂; exact ⟨rfl, rfl, rfl, rfl⟩
  | lit =>
      cases h₂; exact ⟨rfl, rfl, rfl, rfl⟩
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add ha hb =>
          obtain ⟨rfl, rfl, hval, rfl⟩ := ih₁ ha
          injection hval with hn₁
          subst hn₁
          obtain ⟨rfl, rfl, hval₂, rfl⟩ := ih₂ hb
          injection hval₂ with hn₂
          subst hn₂
          exact ⟨rfl, rfl, rfl, rfl⟩
  | app _ hf _ ih₁ ih₂ =>
      cases h₂ with
      | app ha hf' hb =>
          obtain ⟨rfl, rfl, hlam, rfl⟩ := ih₁ ha
          injection hlam with hy hbody
          subst hy; subst hbody
          rw [hf] at hf'
          injection hf' with hb' hnext₂
          subst hb'; subst hnext₂
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ih₂ hb
          exact ⟨rfl, rfl, rfl, rfl⟩
  | var hlook _ ih =>
      cases h₂ with
      | var hlook' hsub =>
          rw [hlook] at hlook'
          injection hlook' with he
          subst he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ih hsub
          exact ⟨rfl, rfl, rfl, rfl⟩
  | letE _ ih =>
      cases h₂ with
      | letE hsub =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ih hsub
          exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Heap Dependency Graph, Reachability Isolation, and Acyclicity Preservation -/

/-- One-step heap dependency edge: `x` is bound in `Γ` to an expression mentioning `y` free. -/
def HeapDep (Γ : Heap) (x y : Var) : Prop :=
  ∃ e, heapLookup Γ x = some e ∧ y ∈ e.freeVars

/-- Reflexive-transitive reachability in heap `Γ`. -/
def HeapReach (Γ : Heap) (x y : Var) : Prop :=
  Relation.ReflTransGen (HeapDep Γ) x y

/-- Expression `e` reaches variable `target` through heap `Γ`. -/
def ExprReaches (Γ : Heap) (e : LExpr) (target : Var) : Prop :=
  ∃ u ∈ e.freeVars, HeapReach Γ u target

/-- A heap `Γ` is acyclic if its dependency graph has no infinite paths (well-founded). -/
def AcyclicHeap (Γ : Heap) : Prop :=
  WellFounded (fun y x => HeapDep Γ x y)

/-- Removing a key from `Γ` yields a subgraph of `HeapDep Γ`. -/
theorem heapDep_remove_imp {Γ : Heap} {x u v : Var} (h : HeapDep (heapRemove Γ x) u v) :
    HeapDep Γ u v := by
  rcases h with ⟨e, hl, hv⟩
  by_cases hux : u = x
  · subst hux; simp at hl
  · rw [heapLookup_remove_ne Γ hux] at hl
    exact ⟨e, hl, hv⟩

/-- Reachability in `heapRemove Γ x` implies reachability in `Γ`. -/
theorem heapReach_remove_imp {Γ : Heap} {x u v : Var} (h : HeapReach (heapRemove Γ x) u v) :
    HeapReach Γ u v :=
  h.lift id (fun _ _ hdep => heapDep_remove_imp hdep)

/-- Removing a key preserves `AcyclicHeap`. -/
theorem AcyclicHeap.remove {Γ : Heap} (h : AcyclicHeap Γ) (x : Var) :
    AcyclicHeap (heapRemove Γ x) :=
  Subrelation.wf (fun hdep => heapDep_remove_imp hdep) h

/-- In an acyclic heap, a binding `x ↦ e` cannot reach `x` back through `heapRemove Γ x`. -/
theorem AcyclicHeap.not_exprReaches_self {Γ : Heap} (ha : AcyclicHeap Γ) {x : Var} {e : LExpr}
    (hl : heapLookup Γ x = some e) : ¬ ExprReaches (heapRemove Γ x) e x := by
  rintro ⟨u, hu, hreach⟩
  have hdep : HeapDep Γ x u := ⟨e, hl, hu⟩
  have hreachΓ : HeapReach Γ u x := heapReach_remove_imp hreach
  have hcycle : Relation.TransGen (fun b a => HeapDep Γ a b) x x := by
    have hrev : ∀ a b, HeapReach Γ a b → Relation.ReflTransGen (fun q p => HeapDep Γ p q) b a := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih
    exact Relation.TransGen.tail' (hrev u x hreachΓ) hdep
  have hirr : ∀ y, Acc (Relation.TransGen (fun b a => HeapDep Γ a b)) y →
      ¬ Relation.TransGen (fun b a => HeapDep Γ a b) y y := by
    intro y hacc
    induction hacc with
    | intro z _ ih => intro hzz; exact ih z hzz hzz
  exact hirr x ((WellFounded.transGen ha).apply x) hcycle

/-- If `x` cannot reach `target` in `Δ`, then updating `x ↦ z` with `¬ ExprReaches Δ z target`
never creates any new path to `target`. -/
theorem heapReach_update_imp {Δ : Heap} {x target u : Var} {z : LExpr}
    (hz : ¬ ExprReaches Δ z target) (hxt : x ≠ target)
    (hr : HeapReach (heapUpdate Δ x z) u target) : HeapReach Δ u target := by
  suffices h : ∀ a b, HeapReach (heapUpdate Δ x z) a b → b = target →
      a ≠ x ∧ HeapReach Δ a target from (h u target hr rfl).2
  intro a b hab hbt
  subst hbt
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
      exact ⟨hxt.symm, .refl⟩
  | @head a c hdep _ ih =>
      obtain ⟨_, hct⟩ := ih
      rcases hdep with ⟨e, hl, hc⟩
      by_cases hax : a = x
      · subst hax
        simp only [heapLookup_update_self, Option.some.injEq] at hl
        subst hl
        exact absurd ⟨c, hc, hct⟩ hz
      · rw [heapLookup_update_ne Δ z hax] at hl
        exact ⟨hax, Relation.ReflTransGen.head ⟨e, hl, hc⟩ hct⟩

/-- Extending an acyclic heap `Δ` at a key `x` absent from `Δ` with an expression `z` that
cannot reach `x` in `Δ` yields an acyclic heap `(x, z) :: Δ` (= `heapUpdate Δ x z`). -/
theorem acyclicHeap_update_of_not_reaches {Δ : Heap} {x : Var} {z : LExpr}
    (ha : AcyclicHeap Δ) (hnone : heapLookup Δ x = none) (hz : ¬ ExprReaches Δ z x) :
    AcyclicHeap (heapUpdate Δ x z) := by
  have hacc_not_reach : ∀ u, ¬ HeapReach Δ u x →
      Acc (fun b a => HeapDep (heapUpdate Δ x z) a b) u := by
    intro u hnr
    induction u using ha.induction with
    | h u ih =>
        refine Acc.intro u (fun v hdep => ?_)
        have hux : u ≠ x := fun h => hnr (h ▸ .refl)
        rcases hdep with ⟨e, hl, hv⟩
        rw [heapLookup_update_ne Δ z hux] at hl
        have hdepΔ : HeapDep Δ u v := ⟨e, hl, hv⟩
        have hvnr : ¬ HeapReach Δ v x := fun hvr => hnr (Relation.ReflTransGen.head hdepΔ hvr)
        exact ih v hdepΔ hvnr
  have hacc_x : Acc (fun b a => HeapDep (heapUpdate Δ x z) a b) x := by
    refine Acc.intro x (fun v hdep => ?_)
    rcases hdep with ⟨e, hl, hv⟩
    simp only [heapLookup_update_self, Option.some.injEq] at hl
    subst hl
    exact hacc_not_reach v (fun hvr => hz ⟨v, hv, hvr⟩)
  refine ⟨fun u => ?_⟩
  induction u using ha.induction with
  | h u ih =>
      by_cases hux : u = x
      · subst hux; exact hacc_x
      · refine Acc.intro u (fun v hdep => ?_)
        rcases hdep with ⟨e, hl, hv⟩
        rw [heapLookup_update_ne Δ z hux] at hl
        exact ih v ⟨e, hl, hv⟩

/-- **Reachability Isolation Theorem:** If `target < next` is black-holed (unbound in `Γ`) and
unreachable from `e` in `Γ`, then `NeedEvalCost` never binds `target`, never lets the returned
value `z` reach `target`, and never creates any new path to `target`. -/
theorem needEvalCost_preserves_notReach {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    {target : Var}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (ht_lt : target < next) (ht_none : heapLookup Γ target = none)
    (ht_nr : ¬ ExprReaches Γ e target) :
    heapLookup Δ target = none ∧
    ¬ ExprReaches Δ z target ∧
    (∀ u, HeapReach Δ u target → HeapReach Γ u target) := by
  induction h with
  | lam => exact ⟨ht_none, ht_nr, fun _ hr => hr⟩
  | lit => exact ⟨ht_none, by rintro ⟨_, hm, _⟩; simp [LExpr.freeVars] at hm, fun _ hr => hr⟩
  | @add Γ Δ₁ Δ₂ next next₁ next₂ e₁ e₂ n₁ n₂ c₁ c₂ h₁ h₂ ih₁ ih₂ =>
      have hnr₁ : ¬ ExprReaches Γ e₁ target := by
        rintro ⟨u, hu, hr⟩; exact ht_nr ⟨u, List.mem_append_left _ hu, hr⟩
      have hnr₂ : ¬ ExprReaches Γ e₂ target := by
        rintro ⟨u, hu, hr⟩; exact ht_nr ⟨u, List.mem_append_right _ hu, hr⟩
      obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨ht₁, _, himp₁⟩ := ih₁ hΓ he.1 ht_lt ht_none hnr₁
      have hnr₂' : ¬ ExprReaches Δ₁ e₂ target := by
        rintro ⟨u, hu, hr⟩; exact hnr₂ ⟨u, hu, himp₁ u hr⟩
      obtain ⟨ht₂, hz₂, himp₂⟩ := ih₂ hΔ₁ (he.2.mono (needEvalCost_next_le h₁))
        (Nat.lt_of_lt_of_le ht_lt (needEvalCost_next_le h₁)) ht₁ hnr₂'
      exact ⟨ht₂, hz₂, fun u hr => himp₁ u (himp₂ u hr)⟩
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf h₂ ih₁ ih₂ =>
      have hnr_e : ¬ ExprReaches Γ e target := by
        rintro ⟨u, hu, hr⟩; exact ht_nr ⟨u, List.mem_cons_of_mem _ hu, hr⟩
      have hnr_x : ¬ HeapReach Γ x target := fun hr => ht_nr ⟨x, List.mem_cons_self, hr⟩
      obtain ⟨hΔ, hlam⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨ht₁, hnr_lam, himp₁⟩ := ih₁ hΓ he.1 ht_lt ht_none hnr_e
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      have hfr_fv := mem_freeVars_freshenBinders body next₁ hlam.2
      rw [hf] at hfr_le hfr_lt hfr_fv
      have hx_lt2 : x < next₂ :=
        Nat.lt_of_lt_of_le he.2 (Nat.le_trans (needEvalCost_next_le h₁) hfr_le)
      have hnr_sub : ¬ ExprReaches Δ (substVar body' y x) target := by
        rintro ⟨u, hu, hr⟩
        rcases mem_freeVars_substVar_subset hu with ⟨hux, _⟩ | ⟨hub', huy⟩
        · subst hux
          exact hnr_x (himp₁ u hr)
        · have hub : u ∈ body.freeVars := (hfr_fv u).mp hub'
          have hulam : u ∈ (LExpr.lam y body).freeVars := by
            simp [LExpr.freeVars, hub, huy]
          exact hnr_lam ⟨u, hulam, hr⟩
      have ht_lt2 : target < next₂ :=
        Nat.lt_of_lt_of_le ht_lt (Nat.le_trans (needEvalCost_next_le h₁) hfr_le)
      obtain ⟨ht₂, hz₂, himp₂⟩ := ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt2)
        ht_lt2 ht₁ hnr_sub
      exact ⟨ht₂, hz₂, fun u hr => himp₁ u (himp₂ u hr)⟩
  | @var Γ Δ next next' x e z c hlook h₁ ih =>
      have hxt : x ≠ target := fun h => by
        subst h; rw [ht_none] at hlook; cases hlook
      have hnr_x : ¬ HeapReach Γ x target := fun hr => ht_nr ⟨x, List.mem_singleton_self _, hr⟩
      have hnr_e : ¬ ExprReaches (heapRemove Γ x) e target := by
        rintro ⟨u, hu, hr⟩
        exact hnr_x (Relation.ReflTransGen.head ⟨e, hlook, hu⟩ (heapReach_remove_imp hr))
      have he_lt := (hΓ x e (mem_of_heapLookup_eq_some hlook)).2
      have ht_none' : heapLookup (heapRemove Γ x) target = none := by
        rw [heapLookup_remove_ne Γ (Ne.symm hxt), ht_none]
      obtain ⟨ht₁, hz₁, himp₁⟩ := ih (hΓ.remove x) he_lt ht_lt ht_none' hnr_e
      refine ⟨?_, ?_, ?_⟩
      · rw [heapLookup_update_ne Δ z (Ne.symm hxt), ht₁]
      · rintro ⟨u, hu, hr⟩
        exact hz₁ ⟨u, hu, heapReach_update_imp hz₁ hxt hr⟩
      · intro u hr
        exact heapReach_remove_imp (himp₁ u (heapReach_update_imp hz₁ hxt hr))
  | @letE Γ Δ next next' y e₁ e₂ z c h₁ ih =>
      have hp_ne : next ≠ target := Nat.ne_of_gt ht_lt
      have hΓ₁_lt : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _))
                   (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂'_lt : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have ht_none₁ : heapLookup ((next, substVar e₁ y next) :: Γ) target = none := by
        rw [heapLookup_cons_ne Γ _ hp_ne, ht_none]
      have himp_let : ∀ u, HeapReach ((next, substVar e₁ y next) :: Γ) u target →
          HeapReach Γ u target := by
        suffices h : ∀ a b, HeapReach ((next, substVar e₁ y next) :: Γ) a b → b = target →
            a ≠ next ∧ HeapReach Γ a target from fun u hr => (h u target hr rfl).2
        intro a b hab hbt
        subst hbt
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨hp_ne.symm, .refl⟩
        | @head a d hdep _ ih' =>
            obtain ⟨hd_ne, hdt⟩ := ih'
            rcases hdep with ⟨e', hl, hd⟩
            by_cases han : a = next
            · subst han
              simp only [heapLookup_cons_self, Option.some.injEq] at hl
              subst hl
              rcases mem_freeVars_substVar_subset hd with ⟨rfl, _⟩ | ⟨hd1, hdy⟩
              · exact absurd rfl hd_ne
              · exfalso
                have hmem : d ∈ (LExpr.letE y e₁ e₂).freeVars := by
                  simp [LExpr.freeVars, hd1, hdy]
                exact ht_nr ⟨d, hmem, hdt⟩
            · rw [heapLookup_cons_ne Γ _ (Ne.symm han)] at hl
              exact ⟨han, Relation.ReflTransGen.head ⟨e', hl, hd⟩ hdt⟩
      have hnr₂ : ¬ ExprReaches ((next, substVar e₁ y next) :: Γ) (substVar e₂ y next) target := by
        rintro ⟨u, hu, hr⟩
        have hrΓ := himp_let u hr
        rcases mem_freeVars_substVar_subset hu with ⟨hun, _⟩ | ⟨hu2, huy⟩
        · rw [hun] at hrΓ
          have : next = target ∨ ∃ v, HeapDep Γ next v := by
            cases hrΓ using Relation.ReflTransGen.head_induction_on with
            | refl => exact Or.inl rfl
            | head hdep _ => exact Or.inr ⟨_, hdep⟩
          rcases this with heq | ⟨v, e', hl, _⟩
          · exact hp_ne heq
          · rw [heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)] at hl; cases hl
        · have hmem : u ∈ (LExpr.letE y e₁ e₂).freeVars := by
            simp [LExpr.freeVars, hu2, huy]
          exact ht_nr ⟨u, hmem, hrΓ⟩
      obtain ⟨ht', hz', himp'⟩ := ih hΓ₁_lt he₂'_lt (Nat.lt_succ_of_lt ht_lt) ht_none₁ hnr₂
      exact ⟨ht', hz', fun u hr => himp_let u (himp' u hr)⟩

/-- **Acyclicity Preservation Theorem:** For non-recursive expressions and fresh acyclic heaps,
`NeedEvalCost` always produces an acyclic heap `Δ`. -/
theorem needEvalCost_preserves_acyclicHeap {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic)
    (hac : AcyclicHeap Γ) : AcyclicHeap Δ := by
  induction h with
  | lam => exact hac
  | lit => exact hac
  | add h₁ _ ih₁ ih₂ =>
      obtain ⟨hΔ₁, _⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ₁, _⟩ := needEvalCost_acyclicExprs h₁ hΓ he.1 haΓ hae.1
      exact ih₂ hΔ₁ (he.2.mono (needEvalCost_next_le h₁)) haΔ₁ hae.2
        (ih₁ hΓ he.1 haΓ hae.1 hac)
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ h₁ hf _ ih₁ ih₂ =>
      obtain ⟨hΔ, hlam⟩ := needEvalCost_allVarsLt h₁ hΓ he.1
      obtain ⟨haΔ, ha_lam⟩ := needEvalCost_acyclicExprs h₁ hΓ he.1 haΓ hae
      have hacΔ := ih₁ hΓ he.1 haΓ hae hac
      have hfr_le := freshenBinders_le body next₁
      have hfr_lt := freshenBinders_allVarsLt body next₁ hlam.2
      have hfr_ge := freshenBinders_bindersGe body next₁
      have hfr_ac := freshenBinders_acyclic body next₁ hlam.2 ha_lam
      rw [hf] at hfr_le hfr_lt hfr_ge hfr_ac
      have hx_lt1 : x < next₁ := Nat.lt_of_lt_of_le he.2 (needEvalCost_next_le h₁)
      have hx_lt2 : x < next₂ := Nat.lt_of_lt_of_le hx_lt1 hfr_le
      exact ih₂ (hΔ.mono hfr_le) (substVar_allVarsLt hfr_lt hx_lt2)
        haΔ (substVar_acyclic hfr_ac (Or.inr ⟨next₁, hfr_ge, hx_lt1⟩)) hacΔ
  | @var Γ Δ next next' x e z c hlook h₁ ih =>
      have hmem := mem_of_heapLookup_eq_some hlook
      have ⟨hx_lt, he_lt⟩ := hΓ x e hmem
      have hacΔ := ih (hΓ.remove x) he_lt (haΓ.remove x) (haΓ x e hmem) (hac.remove x)
      have hnr_self := hac.not_exprReaches_self hlook
      obtain ⟨hx_none, hz_nr, _⟩ :=
        needEvalCost_preserves_notReach h₁ (hΓ.remove x) he_lt hx_lt
          (heapLookup_remove_self Γ x) hnr_self
      exact acyclicHeap_update_of_not_reaches hacΔ hx_none hz_nr
  | @letE Γ Δ next next' y e₁ e₂ z c _ ih =>
      have hΓ₁ : HeapAllVarsLt (next + 1) ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self _,
                 substVar_allVarsLt (he.2.1.mono (Nat.le_succ _))
                   (Nat.lt_succ_self _)⟩
        · exact hΓ.mono (Nat.le_succ next) k e' htail
      have he₂' : (substVar e₂ y next).allVarsLt (next + 1) :=
        substVar_allVarsLt (he.2.2.mono (Nat.le_succ next)) (Nat.lt_succ_self next)
      have ha₁' : (substVar e₁ y next).acyclic := substVar_acyclic hae.2.1 (Or.inl he.2.1)
      have ha₂' : (substVar e₂ y next).acyclic := substVar_acyclic hae.2.2 (Or.inl he.2.2)
      have haΓ₁ : HeapAcyclicExprs ((next, substVar e₁ y next) :: Γ) := by
        intro k e' hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩; exact ha₁'
        · exact haΓ k e' htail
      have hnone : heapLookup Γ next = none := heapLookup_eq_none_of_ge hΓ (Nat.le_refl next)
      have hnr : ¬ ExprReaches Γ (substVar e₁ y next) next := by
        rintro ⟨u, hu, hr⟩
        have hult : u < next := by
          rcases mem_freeVars_substVar_subset hu with ⟨rfl, hy1⟩ | ⟨hu1, _⟩
          · exact absurd hy1 hae.1
          · exact e₁.mem_freeVars_lt he.2.1 hu1
        have hnot : ∀ w, HeapReach Γ w next → w < next → False := by
          intro w hru hlt
          induction hru using Relation.ReflTransGen.head_induction_on with
          | refl => exact Nat.lt_irrefl next hlt
          | @head a b hdep _ ih' =>
              rcases hdep with ⟨e', hl, hb⟩
              have he'lt := (hΓ a e' (mem_of_heapLookup_eq_some hl)).2
              exact ih' (e'.mem_freeVars_lt he'lt hb)
        exact hnot u hr hult
      have hupd_eq : heapUpdate Γ next (substVar e₁ y next) = (next, substVar e₁ y next) :: Γ := by
        simp [heapUpdate, heapRemove_of_lookup_none hnone]
      have hac₁ : AcyclicHeap ((next, substVar e₁ y next) :: Γ) := by
        rw [← hupd_eq]
        exact acyclicHeap_update_of_not_reaches hac hnone hnr
      exact ih hΓ₁ he₂' haΓ₁ ha₂' hac₁

/-! ## Computable Fuel-Bounded Call-by-Need Evaluator -/

/-- Executable fuel-bounded call-by-need evaluator returning `(Δ, next', z, steps)` on success,
or `none` on black-hole/stuck variable lookup, type error, or fuel exhaustion. -/
def evalNeedFuel : Nat → Heap → Nat → LExpr → Option (Heap × Nat × LExpr × Nat)
  | 0, _, _, _ => none
  | _ + 1, Γ, next, .lam y body => some (Γ, next, .lam y body, 1)
  | _ + 1, Γ, next, .natLit n => some (Γ, next, .natLit n, 1)
  | fuel + 1, Γ, next, .add e₁ e₂ =>
      match evalNeedFuel fuel Γ next e₁ with
      | some (Δ₁, next₁, .natLit n₁, c₁) =>
          match evalNeedFuel fuel Δ₁ next₁ e₂ with
          | some (Δ₂, next₂, .natLit n₂, c₂) =>
              some (Δ₂, next₂, .natLit (n₁ + n₂), 1 + c₁ + c₂)
          | _ => none
      | _ => none
  | fuel + 1, Γ, next, .app e x =>
      match evalNeedFuel fuel Γ next e with
      | some (Δ, next₁, .lam y body, c₁) =>
          let (body', next₂) := freshenBinders body next₁
          match evalNeedFuel fuel Δ next₂ (substVar body' y x) with
          | some (Θ, next₃, z, c₂) => some (Θ, next₃, z, 1 + c₁ + c₂)
          | none => none
      | _ => none
  | fuel + 1, Γ, next, .var x =>
      match heapLookup Γ x with
      | some e =>
          match evalNeedFuel fuel (heapRemove Γ x) next e with
          | some (Δ, next', z, c) => some (heapUpdate Δ x z, next', z, 1 + c)
          | none => none
      | none => none
  | fuel + 1, Γ, next, .letE y e₁ e₂ =>
      match evalNeedFuel fuel ((next, substVar e₁ y next) :: Γ) (next + 1)
          (substVar e₂ y next) with
      | some (Δ, next', z, c) => some (Δ, next', z, 1 + c)
      | none => none

/-- Soundness of the executable fuel-bounded evaluator w.r.t. `NeedEvalCost`. -/
theorem evalNeedFuel_sound :
    ∀ {fuel : Nat} {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr},
      evalNeedFuel fuel Γ next e = some (Δ, next', z, c) →
      NeedEvalCost Γ next e Δ next' z c
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, Γ, Δ, next, next', c, e, z, h => by
      cases e with
      | lam y body =>
          simp only [evalNeedFuel, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact .lam Γ next y body
      | natLit n =>
          simp only [evalNeedFuel, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact .lit Γ next n
      | add e₁ e₂ =>
          simp only [evalNeedFuel] at h
          cases h₁ : evalNeedFuel fuel Γ next e₁ with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, v₁, c₁⟩
              cases v₁ with
              | natLit n₁ =>
                  simp only [h₁] at h
                  cases h₂ : evalNeedFuel fuel Δ₁ next₁ e₂ with
                  | none => simp [h₂] at h
                  | some r₂ =>
                      rcases r₂ with ⟨Δ₂, next₂, v₂, c₂⟩
                      cases v₂ with
                      | natLit n₂ =>
                          simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          exact .add (evalNeedFuel_sound h₁) (evalNeedFuel_sound h₂)
                      | _ => simp [h₂] at h
              | _ => simp [h₁] at h
      | app e x =>
          simp only [evalNeedFuel] at h
          cases h₁ : evalNeedFuel fuel Γ next e with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, v₁, c₁⟩
              cases v₁ with
              | lam y body =>
                  simp only [h₁] at h
                  cases hf : freshenBinders body next₁ with
                  | mk body' next₂ =>
                      simp only [hf] at h
                      cases h₂ : evalNeedFuel fuel Δ₁ next₂ (substVar body' y x) with
                      | none => simp [h₂] at h
                      | some r₂ =>
                          rcases r₂ with ⟨Θ, next₃, z₂, c₂⟩
                          simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          exact .app (evalNeedFuel_sound h₁) hf (evalNeedFuel_sound h₂)
              | _ => simp [h₁] at h
      | var x =>
          simp only [evalNeedFuel] at h
          cases hl : heapLookup Γ x with
          | none => simp [hl] at h
          | some rhs =>
              simp only [hl] at h
              cases h₁ : evalNeedFuel fuel (heapRemove Γ x) next rhs with
              | none => simp [h₁] at h
              | some r₁ =>
                  rcases r₁ with ⟨Δ₁, next₁, z₁, c₁⟩
                  simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  exact .var hl (evalNeedFuel_sound h₁)
      | letE y e₁ e₂ =>
          simp only [evalNeedFuel] at h
          cases h₁ : evalNeedFuel fuel ((next, substVar e₁ y next) :: Γ) (next + 1)
              (substVar e₂ y next) with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, z₁, c₁⟩
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact .letE (evalNeedFuel_sound h₁)

/-- Fuel monotonicity: increasing fuel preserves any successful `evalNeedFuel` result. -/
theorem evalNeedFuel_mono :
    ∀ {f₁ f₂ : Nat} {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr},
      f₁ ≤ f₂ →
      evalNeedFuel f₁ Γ next e = some (Δ, next', z, c) →
      evalNeedFuel f₂ Γ next e = some (Δ, next', z, c)
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | f₁ + 1, 0, _, _, _, _, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, Γ, Δ, next, next', c, e, z, hle, h => by
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      cases e with
      | lam y body => exact h
      | natLit n => exact h
      | add e₁ e₂ =>
          simp only [evalNeedFuel] at h ⊢
          cases h₁ : evalNeedFuel f₁ Γ next e₁ with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, v₁, c₁⟩
              rw [evalNeedFuel_mono hle' h₁]
              cases v₁ with
              | natLit n₁ =>
                  dsimp only
                  simp only [h₁] at h
                  cases h₂ : evalNeedFuel f₁ Δ₁ next₁ e₂ with
                  | none => simp [h₂] at h
                  | some r₂ =>
                      rcases r₂ with ⟨Δ₂, next₂, v₂, c₂⟩
                      rw [evalNeedFuel_mono hle' h₂]
                      simp only [h₂] at h
                      exact h
              | _ => simp [h₁] at h
      | app e x =>
          simp only [evalNeedFuel] at h ⊢
          cases h₁ : evalNeedFuel f₁ Γ next e with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, v₁, c₁⟩
              rw [evalNeedFuel_mono hle' h₁]
              cases v₁ with
              | lam y body =>
                  simp only [h₁] at h
                  cases hf : freshenBinders body next₁ with
                  | mk body' next₂ =>
                      simp only [hf] at h ⊢
                      cases h₂ : evalNeedFuel f₁ Δ₁ next₂ (substVar body' y x) with
                      | none => simp [h₂] at h
                      | some r₂ =>
                          rcases r₂ with ⟨Θ, next₃, z₂, c₂⟩
                          rw [evalNeedFuel_mono hle' h₂]
                          simp only [h₂] at h
                          exact h
              | _ => simp [h₁] at h
      | var x =>
          simp only [evalNeedFuel] at h ⊢
          cases hl : heapLookup Γ x with
          | none => simp [hl] at h
          | some rhs =>
              simp only [hl] at h ⊢
              cases h₁ : evalNeedFuel f₁ (heapRemove Γ x) next rhs with
              | none => simp [h₁] at h
              | some r₁ =>
                  rcases r₁ with ⟨Δ₁, next₁, z₁, c₁⟩
                  rw [evalNeedFuel_mono hle' h₁]
                  simp only [h₁] at h
                  exact h
      | letE y e₁ e₂ =>
          simp only [evalNeedFuel] at h ⊢
          cases h₁ : evalNeedFuel f₁ ((next, substVar e₁ y next) :: Γ) (next + 1)
              (substVar e₂ y next) with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨Δ₁, next₁, z₁, c₁⟩
              rw [evalNeedFuel_mono hle' h₁]
              simp only [h₁] at h
              exact h

/-- Completeness of `evalNeedFuel`: every `NeedEvalCost` derivation succeeds with fuel `c`. -/
theorem evalNeedFuel_complete {Γ Δ : Heap} {next next' c : Nat} {e z : LExpr}
    (h : NeedEvalCost Γ next e Δ next' z c) :
    evalNeedFuel c Γ next e = some (Δ, next', z, c) := by
  induction h with
  | lam => rfl
  | lit => rfl
  | @add Γ Δ₁ Δ₂ next next₁ next₂ e₁ e₂ n₁ n₂ c₁ c₂ _ _ ih₁ ih₂ =>
      have heq : 1 + c₁ + c₂ = (c₁ + c₂) + 1 := by omega
      rw [heq]
      simp only [evalNeedFuel,
        evalNeedFuel_mono (Nat.le_add_right c₁ c₂) ih₁,
        evalNeedFuel_mono (Nat.le_add_left c₂ c₁) ih₂,
        Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  | @app Γ Δ Θ next next₁ next₂ next₃ e body body' z y x c₁ c₂ _ hf _ ih₁ ih₂ =>
      have heq : 1 + c₁ + c₂ = (c₁ + c₂) + 1 := by omega
      rw [heq]
      simp only [evalNeedFuel,
        evalNeedFuel_mono (Nat.le_add_right c₁ c₂) ih₁,
        hf,
        evalNeedFuel_mono (Nat.le_add_left c₂ c₁) ih₂,
        Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  | @var Γ Δ next next' x e z c hlook _ ih =>
      have heq : 1 + c = c + 1 := by omega
      rw [heq]
      simp only [evalNeedFuel, hlook, ih, Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  | @letE Γ Δ next next' y e₁ e₂ z c _ ih =>
      have heq : 1 + c = c + 1 := by omega
      rw [heq]
      simp only [evalNeedFuel, ih, Option.some.injEq, Prod.mk.injEq, true_and]
      omega

end PNP.Launchbury93HeapLazyCore
