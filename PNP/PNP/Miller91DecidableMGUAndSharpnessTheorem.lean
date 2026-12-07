/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Miller91PruningRaisingMGUCore

/-!
# Miller (1991) Decidable Higher-Order Pattern Unification, Unitary MGU & Boundary Sharpness

This module constructs the executable higher-order pattern unification algorithm
`unifyPattern : Eqs → Option PSubst` for Dale Miller's `L_λ` fragment and establishes the two
flagship theorems of the four-module development:

- **Dale Miller**, *"A Logic Programming Language with Lambda-Abstraction, Function Variables,
  and Simple Unification"*, *Journal of Logic and Computation* **1**(4):497–536 (July 1991),
  `doi:10.1093/logcom/1.4.497`.

## Flagship Theorems

1. **Flagship Theorem 1 — Miller's Decidability & Unitary MGU Theorem
   (`miller91_pattern_unification_decidable_mgu`):**
   For every pattern equation system `E : Eqs` satisfying `IsPatternEqs E` and `HasArityEqs ar E`:
   - **Soundness (`unifyPattern_sound`):** `unifyPattern E = some σ` implies `σ` is a valid
     pattern substitution unifying every equation of `E`.
   - **Completeness & Unitary MGU (`unifyPattern_complete_mgu`):** Every valid unifier `θ` of
     `E` implies `unifyPattern E = some σ` for some `σ` and factors as `θ = δ ∘ σ` via an
     explicit valid pattern substitution `δ` (both pointwise via `applyVar` on every `F ∈ fmvEqs E`
     and extensionally on all `L_λ` pattern terms over `fmvEqs E`).
   - **Exact Decidability (`unifyPattern_none_iff_no_unifier`):**
     `unifyPattern E = none ↔ ¬ ∃ arOut θ, ValidSubst ar arOut θ ∧ IsUnifier θ E`.
2. **Flagship Theorem 2 — Sharpness at the Pattern Boundary (`miller91_pattern_boundary_sharpness`):**
   - **(a) Repeated-Variable Non-Pattern (`λx. F(x, x) =?= λx. x`):** Breaks `args.Nodup`,
     admits two incomparable closed ground unifiers (`λu v. u` and `λu v. v`), and admits
     **no single MGU** (every valid unifier must equal one of the two projections).
   - **(b) Constant-Argument Non-Pattern (`F(a) =?= g(a, a)`):** Breaks the bound-variable-only
     restriction, admits four pairwise incomparable closed ground unifiers (`λu. g(u, u)`,
     `λu. g(u, a)`, `λu. g(a, u)`, `λu. g(a, a)`), and admits **no single MGU**.
   - **(c) Scope-Escape Failure & Concrete `rfl` Traces:** Proves `λx. F() =?= λx. x` has zero
     unifiers and is rejected (`unifyPattern = none`), alongside kernel-checked `rfl` traces for
     `λx y. F(x, y) =?= λx y. g(y, x)`, flex–flex same-head intersection, flex–flex distinct-head
     intersection, single-step flex–rigid pruning, and multi-occurrence pruning
     (`λx y. F(x) =?= λx y. g(G(x, y), G(y, x))`).

## Prior Art & Credit

Higher-order pattern unification (`L_λ`) was introduced by Dale Miller (1991 JLC, 1992).
Functional algorithms and mechanized proofs include Tobias Nipkow (LICS 1993; Isabelle
`Pattern`), Zhenyu Qian (1996 linear-time pattern unification), and Andreas Abel & Brigitte
Pientka (2011).
-/

namespace PNP.Miller91DecidableMGUAndSharpnessTheorem

open PNP.Miller91PatternSyntaxCore
open PNP.Miller91PruningRaisingMGUCore

/-! ### Canonical Arity Extraction & Computable Well-Formedness Checks -/

/-- Find the first observed argument count of meta-variable `F` inside term `t`. -/
def findArityTerm (F : MVarId) : PTerm → Option Nat
  | .lam body => findArityTerm F body
  | .rigid _ args => findArityList F args
  | .mvar mv args => if mv == F then some args.length else findArityList F args
where
  -- Helper scanning a spine argument list for `F`.
  findArityList (F : MVarId) : List PTerm → Option Nat
    | [] => none
    | a :: as =>
      match findArityTerm F a with
      | some n => some n
      | none => findArityList F as

/-- Find the first observed argument count of meta-variable `F` inside equation list `E`. -/
def findArityEqs (F : MVarId) : Eqs → Option Nat
  | [] => none
  | (s, t) :: rest =>
    match findArityTerm F s with
    | some n => some n
    | none =>
      match findArityTerm F t with
      | some n => some n
      | none => findArityEqs F rest

/-- Canonical arity assignment inferred syntactically from equation list `E`. -/
def inferArity (E : Eqs) (F : MVarId) : Nat :=
  (findArityEqs F E).getD 0

/-- Canonical meta-variable termination weight computed solely from `E`. -/
def canonWeight (E : Eqs) : Nat :=
  mvarWeight (inferArity E) E

/-- If `F ∉ fmv s`, then `findArityTerm F s = none`. -/
theorem findArityTerm_none_of_not_mem {F : MVarId} {s : PTerm} (hnot : F ∉ fmv s) :
    findArityTerm F s = none := by
  match s with
  | .lam body => exact findArityTerm_none_of_not_mem (s := body) hnot
  | .rigid _ args =>
    simp only [fmv, mem_fmvList_iff, not_exists, not_and] at hnot
    simp only [findArityTerm]
    exact list_none F args (fun a ha => findArityTerm_none_of_not_mem (s := a) (hnot a ha))
  | .mvar mv args =>
    simp only [fmv, List.mem_cons, mem_fmvList_iff, not_or, not_exists, not_and] at hnot
    have hne : mv ≠ F := fun h => hnot.1 h.symm
    simp only [findArityTerm, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact list_none F args (fun a ha => findArityTerm_none_of_not_mem (s := a) (hnot.2 a ha))
termination_by sizeOf s
where
  -- Helper: `findArityList` returns `none` when every element returns `none`.
  list_none (F : MVarId) (args : List PTerm) (ih : ∀ a ∈ args, findArityTerm F a = none) :
      findArityTerm.findArityList F args = none := by
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [findArityTerm.findArityList, ih a List.mem_cons_self]
      exact ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))

/-- If `HasArity ar t` and `F ∈ fmv t`, then `findArityTerm F t = some (ar F)`. -/
theorem findArityTerm_eq_some_of_mem {ar : MVarId → Nat} {F : MVarId} {t : PTerm}
    (ha : HasArity ar t) (hF : F ∈ fmv t) :
    findArityTerm F t = some (ar F) := by
  match t with
  | .lam body =>
    exact findArityTerm_eq_some_of_mem (t := body) ha hF
  | .rigid _ args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [fmv, mem_fmvList_iff] at hF
    simp only [findArityTerm]
    exact list_find ar F args ha (fun a hma => findArityTerm_eq_some_of_mem (t := a) (ha a hma)) hF
  | .mvar mv args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [findArityTerm]
    by_cases hmv : mv = F
    · subst hmv
      simp [ha.1]
    · simp only [beq_false_of_ne hmv, Bool.false_eq_true, ↓reduceIte]
      simp only [fmv, List.mem_cons, Ne.symm hmv, false_or, mem_fmvList_iff] at hF
      exact list_find ar F args ha.2
        (fun a hma => findArityTerm_eq_some_of_mem (t := a) (ha.2 a hma)) hF
termination_by sizeOf t
where
  -- Helper lifting `findArityTerm = some (ar F)` across an argument list.
  list_find (ar : MVarId → Nat) (F : MVarId) (args : List PTerm)
      (ha : ∀ a ∈ args, HasArity ar a)
      (ih : ∀ a ∈ args, F ∈ fmv a → findArityTerm F a = some (ar F))
      (hex : ∃ a ∈ args, F ∈ fmv a) :
      findArityTerm.findArityList F args = some (ar F) := by
    induction args with
    | nil => rcases hex with ⟨_, h, _⟩; cases h
    | cons a as ihas =>
      simp only [findArityTerm.findArityList]
      by_cases hFa : F ∈ fmv a
      · rw [ih a List.mem_cons_self hFa]
      · have hnone : findArityTerm F a = none := findArityTerm_none_of_not_mem hFa
        rw [hnone]
        rcases hex with ⟨b, hb, hFb⟩
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact absurd hFb hFa
        · exact ihas (fun c hc => ha c (List.mem_cons_of_mem a hc))
            (fun c hc => ih c (List.mem_cons_of_mem a hc)) ⟨b, hmem, hFb⟩

/-- If `HasArityEqs ar E` and `F ∈ fmvEqs E`, then `inferArity E F = ar F`. -/
theorem inferArity_eq_of_mem {ar : MVarId → Nat} {E : Eqs}
    (ha : HasArityEqs ar E) {F : MVarId} (hF : F ∈ fmvEqs E) :
    inferArity E F = ar F := by
  unfold inferArity
  suffices h : findArityEqs F E = some (ar F) by rw [h]; rfl
  induction E with
  | nil => simp [fmvEqs] at hF
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    have hst := ha (s, t) List.mem_cons_self
    have hrest : HasArityEqs ar rest := fun q hq => ha q (List.mem_cons_of_mem _ hq)
    simp only [findArityEqs]
    by_cases hFs : F ∈ fmv s
    · rw [findArityTerm_eq_some_of_mem hst.1 hFs]
    · rw [findArityTerm_none_of_not_mem hFs]
      by_cases hFt : F ∈ fmv t
      · rw [findArityTerm_eq_some_of_mem hst.2 hFt]
      · rw [findArityTerm_none_of_not_mem hFt]
        simp only [fmvEqs, List.mem_append, hFs, hFt, false_or] at hF
        exact ih hrest hF

/-- Under `HasArityEqs ar E`, the computable `canonWeight E` equals `mvarWeight ar E`. -/
theorem canonWeight_eq_mvarWeight {ar : MVarId → Nat} {E : Eqs} (ha : HasArityEqs ar E) :
    canonWeight E = mvarWeight ar E := by
  unfold canonWeight mvarWeight
  refine Finset.sum_congr rfl (fun F hF => ?_)
  rw [inferArity_eq_of_mem ha (mem_fmvEqsFinset_iff.mp hF)]

/-- Maximum meta-variable identifier occurring in a list (`0` if empty). -/
def maxMVarList : List MVarId → Nat
  | [] => 0
  | F :: Fs => max F (maxMVarList Fs)

/-- Every element of `l` is at most `maxMVarList l`. -/
theorem le_maxMVarList {F : MVarId} {l : List MVarId} (h : F ∈ l) : F ≤ maxMVarList l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [maxMVarList]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Canonical initial fresh meta-variable watermark `1 + max (fmvEqs E)`. -/
def freshStart (E : Eqs) : Nat :=
  maxMVarList (fmvEqs E) + 1

/-- Every meta-variable in `E` is strictly below `freshStart E`. -/
theorem allMVarsLtEqs_freshStart (E : Eqs) : AllMVarsLtEqs (freshStart E) E := by
  intro F hF
  have := le_maxMVarList hF
  unfold freshStart
  dsimp only [MVarId] at F this ⊢
  omega

/-- Computable checker for `IsPatternEqs E`. -/
def isPatternEqsB : Eqs → Bool
  | [] => true
  | (s, t) :: rest => isPatternB s && isPatternB t && isPatternEqsB rest

/-- `isPatternEqsB E = true` iff `IsPatternEqs E`. -/
theorem isPatternEqsB_eq_true_iff (E : Eqs) : isPatternEqsB E = true ↔ IsPatternEqs E := by
  induction E with
  | nil => simp [isPatternEqsB, IsPatternEqs]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [isPatternEqsB, Bool.and_eq_true, isPatternB_eq_true_iff, ih, IsPatternEqs,
      List.mem_cons, forall_eq_or_imp]

/-- Computable checker for `HasArity ar t`. -/
def hasArityB (ar : MVarId → Nat) : PTerm → Bool
  | .lam body => hasArityB ar body
  | .rigid _ args => hasArityListB ar args
  | .mvar mv args => decide (args.length = ar mv) && hasArityListB ar args
where
  -- Helper checking `HasArity` across an argument list.
  hasArityListB (ar : MVarId → Nat) : List PTerm → Bool
    | [] => true
    | a :: as => hasArityB ar a && hasArityListB ar as

/-- `hasArityB ar t = true` iff `HasArity ar t`. -/
theorem hasArityB_eq_true_iff (ar : MVarId → Nat) (t : PTerm) :
    hasArityB ar t = true ↔ HasArity ar t := by
  match t with
  | .lam body => exact hasArityB_eq_true_iff ar body
  | .rigid _ args =>
    simp only [hasArityB, HasArity, hasArityList_iff]
    exact list_iff ar args (fun a _ => hasArityB_eq_true_iff ar a)
  | .mvar mv args =>
    simp only [hasArityB, HasArity, hasArityList_iff, Bool.and_eq_true, decide_eq_true_eq]
    rw [list_iff ar args (fun a _ => hasArityB_eq_true_iff ar a)]
termination_by sizeOf t
where
  -- Helper lifting `hasArityB_eq_true_iff` across an argument list.
  list_iff (ar : MVarId → Nat) (args : List PTerm)
      (ih : ∀ a ∈ args, hasArityB ar a = true ↔ HasArity ar a) :
      hasArityB.hasArityListB ar args = true ↔ ∀ a ∈ args, HasArity ar a := by
    induction args with
    | nil => simp [hasArityB.hasArityListB]
    | cons a as ihas =>
      simp only [hasArityB.hasArityListB, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      rw [ih a List.mem_cons_self, ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))]

/-- Computable checker for `HasArityEqs ar E`. -/
def hasArityEqsB (ar : MVarId → Nat) : Eqs → Bool
  | [] => true
  | (s, t) :: rest => hasArityB ar s && hasArityB ar t && hasArityEqsB ar rest

/-- `hasArityEqsB ar E = true` iff `HasArityEqs ar E`. -/
theorem hasArityEqsB_eq_true_iff (ar : MVarId → Nat) (E : Eqs) :
    hasArityEqsB ar E = true ↔ HasArityEqs ar E := by
  induction E with
  | nil => simp [hasArityEqsB, HasArityEqs]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [hasArityEqsB, Bool.and_eq_true, hasArityB_eq_true_iff, ih, HasArityEqs,
      List.mem_cons, forall_eq_or_imp]

/-- Computable checker for `AllMVarsLtEqs bound E`. -/
def allMVarsLtEqsB (bound : Nat) (E : Eqs) : Bool :=
  (fmvEqs E).all (fun F => decide (F < bound))

/-- `allMVarsLtEqsB bound E = true` iff `AllMVarsLtEqs bound E`. -/
theorem allMVarsLtEqsB_eq_true_iff (bound : Nat) (E : Eqs) :
    allMVarsLtEqsB bound E = true ↔ AllMVarsLtEqs bound E := by
  simp [allMVarsLtEqsB, AllMVarsLtEqs]

/-- Combined computable well-formedness check for `unifyPatternLoop`. -/
def isWellFormedB (nextId : Nat) (E : Eqs) : Bool :=
  isPatternEqsB E && hasArityEqsB (inferArity E) E && allMVarsLtEqsB nextId E

/-- If `HasArityEqs ar E`, then `HasArityEqs (inferArity E) E`. -/
theorem hasArityEqs_inferArity {ar : MVarId → Nat} {E : Eqs} (ha : HasArityEqs ar E) :
    HasArityEqs (inferArity E) E := by
  intro p hp
  have h1 : ∀ F ∈ fmv p.1, ar F = inferArity E F := fun F hF =>
    (inferArity_eq_of_mem ha (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inl hF⟩)).symm
  have h2 : ∀ F ∈ fmv p.2, ar F = inferArity E F := fun F hF =>
    (inferArity_eq_of_mem ha (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inr hF⟩)).symm
  exact ⟨(hasArity_congr h1).mp (ha p hp).1, (hasArity_congr h2).mp (ha p hp).2⟩

/-- If `ar₂` agrees with `ar₁` on all `v < bound` and `AllMVarsLtEqs bound E`, then
`HasArityEqs ar₁ E` implies `HasArityEqs ar₂ E`. -/
theorem hasArityEqs_of_agree_lt {ar₁ ar₂ : MVarId → Nat} {bound : Nat} {E : Eqs}
    (hagree : ∀ v < bound, ar₂ v = ar₁ v) (hlt : AllMVarsLtEqs bound E)
    (ha : HasArityEqs ar₁ E) : HasArityEqs ar₂ E := by
  intro p hp
  have h1 : ∀ v ∈ fmv p.1, ar₁ v = ar₂ v := fun v hv =>
    (hagree v (hlt v (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inl hv⟩))).symm
  have h2 : ∀ v ∈ fmv p.2, ar₁ v = ar₂ v := fun v hv =>
    (hagree v (hlt v (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inr hv⟩))).symm
  exact ⟨(hasArity_congr h1).mp (ha p hp).1, (hasArity_congr h2).mp (ha p hp).2⟩

/-! ### Single-Step Pattern Unification Transition (`unifyStep`) -/

/-- Outcome of a single atomic step of Miller's pattern unification algorithm. -/
inductive StepResult : Type
  | done
  | fail
  | step (nextId' : Nat) (σ : PSubst) (E' : Eqs)
  deriving DecidableEq, Repr

/-- Helper implementing the Flex–Rigid branch `F(args) =?= t` (for non-`mvar` `t`). -/
def flexRigidStep (nextId : Nat) (F : MVarId) (args : List PTerm) (t : PTerm) (rest : Eqs) :
    StepResult :=
  match asBVarList args with
  | none => .fail
  | some xs =>
    if (fmv t).contains F then
      .fail
    else
      match scanPrune 0 xs t with
      | .rigidEscape _ _ => .fail
      | .needPrune G ys d' =>
        let σ := pruneSingleSubst G ys d' xs nextId
        .step (nextId + 1) σ (psubstEqs σ ((.mvar F args, t) :: rest))
      | .ok =>
        match abstractOver 0 xs t with
        | some body =>
          let σ := flexRigidSolveSubst F xs body
          .step nextId σ (psubstEqs σ rest)
        | none => .fail

/-- One atomic transition of Dale Miller's `L_λ` pattern unification algorithm:
- `lam`/`lam` peels matching `λ`-binders;
- `rigid`/`rigid` checks head & arity match and decomposes spines;
- `mvar`/`mvar` applies `flexSameSubst` (same head) or `flexDiffSubst` (distinct heads);
- `mvar`/non-`mvar` (both orientations) runs `flexRigidStep` (occurs check, pruning, or solve);
- `lam`/`rigid` (either orientation) fails immediately. -/
def unifyStep (nextId : Nat) : Eqs → StepResult
  | [] => .done
  | (s, t) :: rest =>
    match s, t with
    | .lam b₁, .lam b₂ => .step nextId idSubst ((b₁, b₂) :: rest)
    | .rigid h₁ args₁, .rigid h₂ args₂ =>
      if h₁ == h₂ && args₁.length == args₂.length then
        .step nextId idSubst (args₁.zip args₂ ++ rest)
      else
        .fail
    | .mvar F args₁, .mvar G args₂ =>
      match asBVarList args₁, asBVarList args₂ with
      | some xs, some ys =>
        if F == G then
          if xs.length != ys.length then
            .fail
          else if xs == ys then
            .step nextId idSubst rest
          else
            let σ := flexSameSubst F xs ys nextId
            .step (nextId + 1) σ (psubstEqs σ rest)
        else
          let σ := flexDiffSubst F xs G ys nextId
          .step (nextId + 1) σ (psubstEqs σ rest)
      | _, _ => .fail
    | .mvar F args, .lam b => flexRigidStep nextId F args (.lam b) rest
    | .mvar F args, .rigid h rargs => flexRigidStep nextId F args (.rigid h rargs) rest
    | .lam b, .mvar F args => flexRigidStep nextId F args (.lam b) rest
    | .rigid h rargs, .mvar F args => flexRigidStep nextId F args (.rigid h rargs) rest
    | .lam _, .rigid _ _ => .fail
    | .rigid _ _, .lam _ => .fail

/-- Helper: `fmvEqs (args₁.zip args₂)` is a subset of `fmvList args₁ ++ fmvList args₂`. -/
private theorem mem_fmvEqs_zip {F : MVarId} {args₁ args₂ : List PTerm}
    (h : F ∈ fmvEqs (args₁.zip args₂)) :
    F ∈ fmv.fmvList args₁ ∨ F ∈ fmv.fmvList args₂ := by
  induction args₁ generalizing args₂ with
  | nil => simp [fmvEqs] at h
  | cons a as ih =>
    cases args₂ with
    | nil => simp [fmvEqs] at h
    | cons b bs =>
      simp only [List.zip_cons_cons, fmvEqs, List.mem_append, fmv.fmvList] at h ⊢
      rcases h with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · rcases ih h3 with h4 | h5
        · exact Or.inl (Or.inr h4)
        · exact Or.inr (Or.inr h5)

/-- Helper: `args₁.zip args₂` inherits `IsPatternEqs` from both argument lists. -/
private theorem isPatternEqs_zip {args₁ args₂ : List PTerm}
    (h1 : ∀ a ∈ args₁, IsPattern a) (h2 : ∀ b ∈ args₂, IsPattern b) :
    IsPatternEqs (args₁.zip args₂) := by
  intro p hp
  have hm := List.of_mem_zip hp
  exact ⟨h1 p.1 hm.1, h2 p.2 hm.2⟩

/-- Helper: `args₁.zip args₂` inherits `HasArityEqs ar` from both argument lists. -/
private theorem hasArityEqs_zip {ar : MVarId → Nat} {args₁ args₂ : List PTerm}
    (h1 : ∀ a ∈ args₁, HasArity ar a) (h2 : ∀ b ∈ args₂, HasArity ar b) :
    HasArityEqs ar (args₁.zip args₂) := by
  intro p hp
  have hm := List.of_mem_zip hp
  exact ⟨h1 p.1 hm.1, h2 p.2 hm.2⟩

/-- Helper: `IsUnifier θ (args₁.zip args₂)` iff `args₁.map (psubst θ) = args₂.map (psubst θ)`
when `args₁.length = args₂.length`. -/
private theorem isUnifier_zip_iff {θ : PSubst} {args₁ args₂ : List PTerm}
    (hlen : args₁.length = args₂.length) :
    IsUnifier θ (args₁.zip args₂) ↔ args₁.map (psubst θ) = args₂.map (psubst θ) := by
  induction args₁ generalizing args₂ with
  | nil =>
    cases args₂ with
    | nil => simp [IsUnifier]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases args₂ with
    | nil => simp at hlen
    | cons b bs =>
      have ih' := ih (by simpa using hlen)
      simp only [IsUnifier] at ih'
      simp only [List.zip_cons_cons, IsUnifier, List.mem_cons, forall_eq_or_imp,
        List.map_cons, List.cons.injEq, ih']

/-- Complete specification of `flexRigidStep`: covers fail impossibility, valid transition
invariants, domain/codomain watermark bounds, strict weight drop, soundness lifting across
any arity extension `ar₂`, and MGU factoring. -/
theorem flexRigidStep_spec {ar : MVarId → Nat} {nextId : Nat}
    {F : MVarId} {args : List PTerm} {t : PTerm} {rest : Eqs}
    (hnon : ∀ mv rargs, t ≠ .mvar mv rargs)
    (ha : HasArityEqs ar ((.mvar F args, t) :: rest))
    (hp : IsPatternEqs ((.mvar F args, t) :: rest))
    (hlt : AllMVarsLtEqs nextId ((.mvar F args, t) :: rest)) :
    let E := (.mvar F args, t) :: rest
    match flexRigidStep nextId F args t rest with
    | .done => False
    | .fail => ∀ arOut θ, ValidSubst ar arOut θ → ¬ IsUnifier θ E
    | .step nextId' σ E' =>
      ∃ ar' : MVarId → Nat,
        nextId ≤ nextId' ∧
        (∀ v < nextId, ar' v = ar v) ∧
        (∀ K u, lookupSubst σ K = some u → K < nextId' ∧ AllMVarsLt nextId' u) ∧
        ValidSubst ar' ar' σ ∧
        HasArityEqs ar' E' ∧
        IsPatternEqs E' ∧
        AllMVarsLtEqs nextId' E' ∧
        mvarWeight ar' E' < mvarWeight ar E ∧
        (∀ ar₂ arOut δ, (∀ v < nextId', ar₂ v = ar' v) →
          ValidSubst ar₂ ar₂ σ → ValidSubst ar₂ arOut δ →
          IsUnifier δ E' → IsUnifier (compSubst δ σ) E) ∧
        (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
          ∃ δ, ValidSubst ar' arOut δ ∧ IsUnifier δ E' ∧
            (∀ v < nextId, applyVar (compSubst δ σ) ar' v = applyVar θ ar v)) := by
  intro E
  have hheadP := hp (.mvar F args, t) List.mem_cons_self
  have hheadA := ha (.mvar F args, t) List.mem_cons_self
  have hrestP : IsPatternEqs rest := fun q hq => hp q (List.mem_cons_of_mem _ hq)
  have hrestA : HasArityEqs ar rest := fun q hq => ha q (List.mem_cons_of_mem _ hq)
  rcases hheadP.1 with ⟨xs, rfl, hxs⟩
  have harF : xs.length = ar F := by simpa using hheadA.1.1
  have hFinE : F ∈ fmvEqsFinset E := by
    rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
    exact ⟨(.mvar F (xs.map PTerm.bvar), t), List.mem_cons_self, Or.inl (by simp [fmv])⟩
  have hFlt : F < nextId := hlt F (mem_fmvEqsFinset_iff.mp hFinE)
  unfold flexRigidStep
  simp only [asBVarList_map_bvar]
  by_cases hocc : (fmv t).contains F = true
  · simp only [hocc, ↓reduceIte]
    intro arOut θ hθ hunif
    have hmemF : F ∈ fmv t := by simpa using hocc
    exact occurs_no_unifier hθ harF hheadA.2 hheadP.2 hmemF hnon
      (hunif _ List.mem_cons_self)
  · simp only [hocc, Bool.false_eq_true, ↓reduceIte]
    have hnotF : F ∉ fmv t := fun h => hocc (by simp [h])
    cases hscan : scanPrune 0 xs t with
    | rigidEscape v d' =>
      intro arOut θ hθ hunif
      exact rigidEscape_no_unifier hθ harF hscan (hunif _ List.mem_cons_self)
    | needPrune G ys d' =>
      obtain ⟨hGt, harG, _, hfail, _⟩ :=
        scanPrune_needPrune_spec (arOut := ar) hheadA.2 hheadP.2 hscan
      have hGinE : G ∈ fmvEqsFinset E := by
        rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
        exact ⟨(.mvar F (xs.map PTerm.bvar), t), List.mem_cons_self, Or.inr hGt⟩
      have hGlt : G < nextId := hlt G (mem_fmvEqsFinset_iff.mp hGinE)
      let kp := keptPrunePosRev d' xs ys
      let ar' := Function.update ar nextId kp.length
      let σ := pruneSingleSubst G ys d' xs nextId
      let E' := psubstEqs σ E
      have hσ : ValidSubst ar' ar' σ := pruneSingleSubst_valid harG (Nat.ne_of_gt hGlt)
      have haE'0 : HasArityEqs ar' E := hasArityEqs_update_fresh hlt ha
      have haE' : HasArityEqs ar' E' := hasArityEqs_psubstEqs hσ haE'0 hp
      have hpE' : IsPatternEqs E' := isPatternEqs_psubstEqs hσ haE'0 hp
      have hsubFin : fmvEqsFinset E' ⊆ insert nextId ((fmvEqsFinset E).erase G) := by
        intro K hK
        rw [mem_fmvEqsFinset_iff] at hK
        rcases mem_fmvEqs_psubstEqs hσ haE'0 hp hK with ⟨hKE, hnone⟩ | ⟨M, _, u, hlook, hKu⟩
        · have hKG : K ≠ G := fun h => by
            subst h; simp [σ, pruneSingleSubst] at hnone
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hKG, mem_fmvEqsFinset_iff.mpr hKE⟩)
        · simp only [σ, pruneSingleSubst, lookupSubst_single] at hlook
          split_ifs at hlook with hMG
          · injection hlook with hEq; subst hEq
            simp only [fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hKu
            subst hKu
            exact Finset.mem_insert_self _ _
      have hltE' : AllMVarsLtEqs (nextId + 1) E' := by
        intro K hK
        have hmem := hsubFin (mem_fmvEqsFinset_iff.mpr hK)
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · dsimp only [MVarId]; omega
        · have := hlt K (mem_fmvEqsFinset_iff.mp (Finset.mem_of_mem_erase hmem'))
          dsimp only [MVarId] at K this ⊢; omega
      have hHnot : nextId ∉ fmvEqsFinset E := fun h =>
        Nat.lt_irrefl nextId (hlt nextId (mem_fmvEqsFinset_iff.mp h))
      have hwt : mvarWeight ar' E' < mvarWeight ar E :=
        mvarWeight_lt_of_shrink_one hGinE hHnot
          (fun v hv => Function.update_of_ne hv _ ar)
          (by simp only [ar', Function.update_self, ← harG]; exact keptPrunePosRev_length_lt hfail)
          hsubFin
      have hdom : ∀ K u, lookupSubst σ K = some u → K < nextId + 1 ∧ AllMVarsLt (nextId + 1) u := by
        intro K u hlook
        simp only [σ, pruneSingleSubst, lookupSubst_single] at hlook
        split_ifs at hlook with hKG
        · injection hlook with hEq; subst hEq; rw [hKG]
          refine ⟨by dsimp only [MVarId] at G hGlt ⊢; omega, fun v hv => ?_⟩
          simp only [fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hv
          subst hv; dsimp only [MVarId]; omega
      refine ⟨ar', by omega, fun v hv => Function.update_of_ne (Nat.ne_of_lt hv) _ ar,
        hdom, hσ, haE', hpE', hltE', hwt, ?_, ?_⟩
      · intro ar₂ arOut δ har₂ hσ₂ hδ hunif'
        have haE₂ : HasArityEqs ar₂ E :=
          hasArityEqs_of_agree_lt (bound := nextId + 1) har₂
            (fun v hv => by have := hlt v hv; dsimp only [MVarId] at v this ⊢; omega) haE'0
        exact (isUnifier_psubstEqs_iff hσ₂ hδ haE₂ hp).mp hunif'
      · intro arOut θ hθ hunif
        obtain ⟨δ, hδ, happ_eq, hpt_eq⟩ :=
          pruneSingleSubst_mgu hθ harF hheadA.2 hheadP.2 hscan hGlt (hunif _ List.mem_cons_self)
        refine ⟨δ, hδ, ?_, happ_eq⟩
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hpE, rfl⟩
        dsimp only
        have h1lt : AllMVarsLt nextId p.1 := fun v hv => hlt v (mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inl hv⟩)
        have h2lt : AllMVarsLt nextId p.2 := fun v hv => hlt v (mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inr hv⟩)
        rw [hpt_eq p.1 h1lt (ha p hpE).1 (hp p hpE).1,
            hpt_eq p.2 h2lt (ha p hpE).2 (hp p hpE).2]
        exact hunif p hpE
    | ok =>
      have hfb : FreeBVarsIn 0 xs t := scanPrune_ok_imp_freeBVarsIn hheadP.2 hscan
      obtain ⟨body, habs⟩ := exists_abstractOver_of_freeBVarsIn hfb
      rw [habs]
      dsimp only
      let σ := flexRigidSolveSubst F xs body
      let E' := psubstEqs σ rest
      have hσ : ValidSubst ar ar σ := flexRigidSolveSubst_valid harF hheadA.2 hheadP.2 habs
      have haE' : HasArityEqs ar E' := hasArityEqs_psubstEqs hσ hrestA hrestP
      have hpE' : IsPatternEqs E' := isPatternEqs_psubstEqs hσ hrestA hrestP
      have hfmvB : fmv body = fmv t := (abstractOver_spec habs).2.2
      have hsubFin : fmvEqsFinset E' ⊆ (fmvEqsFinset E).erase F := by
        intro K hK
        rw [mem_fmvEqsFinset_iff] at hK
        rcases mem_fmvEqs_psubstEqs hσ hrestA hrestP hK with ⟨hKR, hnone⟩ | ⟨M, _, u, hlook, hKu⟩
        · have hKF : K ≠ F := fun h => by
            subst h; simp [σ, flexRigidSolveSubst] at hnone
          have hKE : K ∈ fmvEqsFinset E := by
            rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
            rcases mem_fmvEqs_iff.mp hKR with ⟨q, hqR, hKq⟩
            exact ⟨q, List.mem_cons_of_mem _ hqR, hKq⟩
          exact Finset.mem_erase.mpr ⟨hKF, hKE⟩
        · simp only [σ, flexRigidSolveSubst, lookupSubst_single] at hlook
          split_ifs at hlook with hMF
          · injection hlook with hEq; subst hEq
            rw [fmv_lams, hfmvB] at hKu
            have hKF : K ≠ F := fun h => hnotF (h ▸ hKu)
            have hKE : K ∈ fmvEqsFinset E := by
              rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
              exact ⟨(.mvar F (xs.map PTerm.bvar), t), List.mem_cons_self, Or.inr hKu⟩
            exact Finset.mem_erase.mpr ⟨hKF, hKE⟩
      have hltE' : AllMVarsLtEqs nextId E' := fun K hK =>
        hlt K (mem_fmvEqsFinset_iff.mp (Finset.mem_of_mem_erase (hsubFin (mem_fmvEqsFinset_iff.mpr hK))))
      have hwt : mvarWeight ar E' < mvarWeight ar E :=
        (mvarWeight_lt_of_elim_one hFinE hsubFin).1
      have hdom : ∀ K u, lookupSubst σ K = some u → K < nextId ∧ AllMVarsLt nextId u := by
        intro K u hlook
        simp only [σ, flexRigidSolveSubst, lookupSubst_single] at hlook
        split_ifs at hlook with hKF
        · injection hlook with hEq; subst hEq; subst hKF
          refine ⟨hFlt, fun v hv => ?_⟩
          rw [fmv_lams, hfmvB] at hv
          exact hlt v (mem_fmvEqs_iff.mpr ⟨(.mvar K (xs.map PTerm.bvar), t), List.mem_cons_self, Or.inr hv⟩)
      refine ⟨ar, Nat.le_refl _, fun _ _ => rfl, hdom, hσ, haE', hpE', hltE', hwt, ?_, ?_⟩
      · intro ar₂ arOut δ har₂ hσ₂ hδ hunif' p hpE
        have haE₂ : HasArityEqs ar₂ E := hasArityEqs_of_agree_lt har₂ hlt ha
        have hrestA₂ : HasArityEqs ar₂ rest := fun q hq => haE₂ q (List.mem_cons_of_mem _ hq)
        rcases List.mem_cons.mp hpE with rfl | hpR
        · rw [← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).1 ⟨xs, rfl, hxs⟩,
              ← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).2 hheadP.2,
              flexRigidSolveSubst_sound hnotF habs]
        · exact (isUnifier_psubstEqs_iff hσ₂ hδ hrestA₂ hrestP).mp hunif' p hpR
      · intro arOut θ hθ hunif
        obtain ⟨happ_eq, hpt_eq⟩ :=
          flexRigidSolveSubst_mgu hθ hxs harF hheadA.2 hheadP.2 habs (hunif _ List.mem_cons_self)
        refine ⟨θ, hθ, ?_, fun v _ => happ_eq v⟩
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hpR, rfl⟩
        dsimp only
        rw [hpt_eq p.1 (hrestA p hpR).1 (hrestP p hpR).1,
            hpt_eq p.2 (hrestA p hpR).2 (hrestP p hpR).2]
        exact hunif p (List.mem_cons_of_mem _ hpR)

/-- Symmetric helper lifting `flexRigidStep_spec` to `(u, .mvar F args) :: rest`. -/
private theorem flexRigidStep_spec_swap {ar : MVarId → Nat} {nextId : Nat}
    {F : MVarId} {args : List PTerm} {u : PTerm} {rest : Eqs}
    (hnon : ∀ mv rargs, u ≠ .mvar mv rargs)
    (ha : HasArityEqs ar ((u, .mvar F args) :: rest))
    (hp : IsPatternEqs ((u, .mvar F args) :: rest))
    (hlt : AllMVarsLtEqs nextId ((u, .mvar F args) :: rest)) :
    let E := (u, .mvar F args) :: rest
    match flexRigidStep nextId F args u rest with
    | .done => False
    | .fail => ∀ arOut θ, ValidSubst ar arOut θ → ¬ IsUnifier θ E
    | .step nextId' σ E' =>
      ∃ ar' : MVarId → Nat,
        nextId ≤ nextId' ∧
        (∀ v < nextId, ar' v = ar v) ∧
        (∀ K w, lookupSubst σ K = some w → K < nextId' ∧ AllMVarsLt nextId' w) ∧
        ValidSubst ar' ar' σ ∧
        HasArityEqs ar' E' ∧
        IsPatternEqs E' ∧
        AllMVarsLtEqs nextId' E' ∧
        (mvarWeight ar' E' < mvarWeight ar E ∨
          (mvarWeight ar' E' = mvarWeight ar E ∧ eqsSize E' < eqsSize E)) ∧
        (∀ ar₂ arOut δ, (∀ v < nextId', ar₂ v = ar' v) →
          ValidSubst ar₂ ar₂ σ → ValidSubst ar₂ arOut δ →
          IsUnifier δ E' → IsUnifier (compSubst δ σ) E) ∧
        (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
          ∃ δ, ValidSubst ar' arOut δ ∧ IsUnifier δ E' ∧
            (∀ v < nextId, applyVar (compSubst δ σ) ar' v = applyVar θ ar v)) := by
  intro E
  have hheadP := hp (u, .mvar F args) List.mem_cons_self
  have hheadA := ha (u, .mvar F args) List.mem_cons_self
  have hrestP : IsPatternEqs rest := fun q hq => hp q (List.mem_cons_of_mem _ hq)
  have hrestA : HasArityEqs ar rest := fun q hq => ha q (List.mem_cons_of_mem _ hq)
  have ha' : HasArityEqs ar ((.mvar F args, u) :: rest) := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hqR
    · exact ⟨hheadA.2, hheadA.1⟩
    · exact hrestA q hqR
  have hp' : IsPatternEqs ((.mvar F args, u) :: rest) := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hqR
    · exact ⟨hheadP.2, hheadP.1⟩
    · exact hrestP q hqR
  have hlt' : AllMVarsLtEqs nextId ((.mvar F args, u) :: rest) := fun v hv => by
    apply hlt v
    simp only [fmvEqs, List.mem_append] at hv ⊢
    tauto
  have hfinEq : fmvEqsFinset ((.mvar F args, u) :: rest) = fmvEqsFinset E := by
    ext v; simp only [mem_fmvEqsFinset_iff, E, fmvEqs, List.mem_append]; tauto
  have hspec := flexRigidStep_spec hnon ha' hp' hlt'
  cases hres : flexRigidStep nextId F args u rest with
  | done => rw [hres] at hspec; exact hspec
  | fail =>
    rw [hres] at hspec
    intro arOut θ hθ hunif
    refine hspec arOut θ hθ (fun q hq => ?_)
    rcases List.mem_cons.mp hq with rfl | hqR
    · exact (hunif _ List.mem_cons_self).symm
    · exact hunif q (List.mem_cons_of_mem _ hqR)
  | step nextId' σ E' =>
    rw [hres] at hspec
    obtain ⟨ar', hle, har', hdom, hσ, haE', hpE', hltE', hwt, hsound, hmgu⟩ := hspec
    have hwt' : mvarWeight ar' E' < mvarWeight ar E := by
      unfold mvarWeight at hwt ⊢; rwa [hfinEq] at hwt
    refine ⟨ar', hle, har', hdom, hσ, haE', hpE', hltE', Or.inl hwt', ?_, ?_⟩
    · intro ar₂ arOut δ har₂ hσ₂ hδ hunif' q hq
      have hu := hsound ar₂ arOut δ har₂ hσ₂ hδ hunif'
      rcases List.mem_cons.mp hq with rfl | hqR
      · exact (hu _ List.mem_cons_self).symm
      · exact hu q (List.mem_cons_of_mem _ hqR)
    · intro arOut θ hθ hunif
      refine hmgu arOut θ hθ (fun q hq => ?_)
      rcases List.mem_cons.mp hq with rfl | hqR
      · exact (hunif _ List.mem_cons_self).symm
      · exact hunif q (List.mem_cons_of_mem _ hqR)

/-- **Master One-Step Specification (`unifyStep_spec`):**
Every call `unifyStep nextId E` on a well-formed pattern equation system `E`:
- terminates (`done`) iff `E = []`,
- fails (`fail`) iff NO valid unifier exists for `E`, or
- transitions (`step nextId' σ E'`) preserving `HasArityEqs`, `IsPatternEqs`, and `AllMVarsLtEqs`,
  strictly decreasing the lexicographic measure `(mvarWeight ar E, eqsSize E)`, lifting
  unifiers soundly via `compSubst δ σ`, and factoring EVERY valid unifier `θ` of `E`. -/
theorem unifyStep_spec {ar : MVarId → Nat} {nextId : Nat} {E : Eqs}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E) (hlt : AllMVarsLtEqs nextId E) :
    match unifyStep nextId E with
    | .done => E = []
    | .fail => ∀ arOut θ, ValidSubst ar arOut θ → ¬ IsUnifier θ E
    | .step nextId' σ E' =>
      ∃ ar' : MVarId → Nat,
        nextId ≤ nextId' ∧
        (∀ v < nextId, ar' v = ar v) ∧
        (∀ K u, lookupSubst σ K = some u → K < nextId' ∧ AllMVarsLt nextId' u) ∧
        ValidSubst ar' ar' σ ∧
        HasArityEqs ar' E' ∧
        IsPatternEqs E' ∧
        AllMVarsLtEqs nextId' E' ∧
        (mvarWeight ar' E' < mvarWeight ar E ∨
          (mvarWeight ar' E' = mvarWeight ar E ∧ eqsSize E' < eqsSize E)) ∧
        (∀ ar₂ arOut δ, (∀ v < nextId', ar₂ v = ar' v) →
          ValidSubst ar₂ ar₂ σ → ValidSubst ar₂ arOut δ →
          IsUnifier δ E' → IsUnifier (compSubst δ σ) E) ∧
        (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
          ∃ δ, ValidSubst ar' arOut δ ∧ IsUnifier δ E' ∧
            (∀ v < nextId, applyVar (compSubst δ σ) ar' v = applyVar θ ar v)) := by
  cases E with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨s, t⟩
    have hheadP := hp (s, t) List.mem_cons_self
    have hheadA := ha (s, t) List.mem_cons_self
    have hrestP : IsPatternEqs rest := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hrestA : HasArityEqs ar rest := fun q hq => ha q (List.mem_cons_of_mem _ hq)
    cases s with
    | lam b₁ =>
      cases t with
      | lam b₂ =>
        simp only [unifyStep]
        have hfinEq : fmvEqsFinset ((b₁, b₂) :: rest) = fmvEqsFinset ((.lam b₁, .lam b₂) :: rest) := by
          ext v; simp [fmvEqs, fmv]
        refine ⟨ar, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => by simp at h, validSubst_id ar,
          fun q hq => by rcases List.mem_cons.mp hq with rfl | hR; exact hheadA; exact hrestA q hR,
          fun q hq => by rcases List.mem_cons.mp hq with rfl | hR; exact hheadP; exact hrestP q hR,
          fun v hv => hlt v (by simpa [fmvEqs, fmv] using hv),
          Or.inr ⟨by unfold mvarWeight; rw [hfinEq], by simp [eqsSize, termSize]; omega⟩,
          ?_, ?_⟩
        · intro _ _ δ _ _ _ hunif' q hq
          rcases List.mem_cons.mp hq with rfl | hR
          · simp only [compSubst_id_right, psubst]
            exact congrArg PTerm.lam (hunif' _ List.mem_cons_self)
          · simpa [compSubst_id_right] using hunif' q (List.mem_cons_of_mem _ hR)
        · intro arOut θ hθ hunif
          refine ⟨θ, hθ, fun q hq => ?_, fun _ _ => by simp⟩
          rcases List.mem_cons.mp hq with rfl | hR
          · have h1 := hunif _ List.mem_cons_self
            simp only [psubst, PTerm.lam.injEq] at h1
            exact h1
          · exact hunif q (List.mem_cons_of_mem _ hR)
      | rigid h₂ args₂ =>
        simp only [unifyStep]
        intro arOut θ _ hunif
        have h1 := hunif _ List.mem_cons_self
        simp [psubst] at h1
      | mvar F args =>
        simp only [unifyStep]
        have hspec := flexRigidStep_spec_swap (fun _ _ h => by cases h) ha hp hlt
        cases hres : flexRigidStep nextId F args (.lam b₁) rest with
        | done => rw [hres] at hspec; exact False.elim hspec
        | fail => rw [hres] at hspec; exact hspec
        | step nextId' σ E' => rw [hres] at hspec; exact hspec
    | rigid h₁ args₁ =>
      cases t with
      | lam b₂ =>
        simp only [unifyStep]
        intro arOut θ _ hunif
        have h1 := hunif _ List.mem_cons_self
        simp [psubst] at h1
      | rigid h₂ args₂ =>
        simp only [unifyStep]
        by_cases hcond : (h₁ == h₂ && args₁.length == args₂.length) = true
        · simp only [hcond, ↓reduceIte]
          have h12 : h₁ = h₂ := eq_of_beq ((Bool.and_eq_true _ _).mp hcond).1
          have hlen : args₁.length = args₂.length :=
            eq_of_beq ((Bool.and_eq_true _ _).mp hcond).2
          subst h12
          simp only [HasArity, hasArityList_iff] at hheadA
          simp only [IsPattern, isPatternList_iff] at hheadP
          let E' := args₁.zip args₂ ++ rest
          have hsub : fmvEqsFinset E' ⊆ fmvEqsFinset ((.rigid h₁ args₁, .rigid h₁ args₂) :: rest) := by
            intro v hv
            rw [mem_fmvEqsFinset_iff, fmvEqs_append, List.mem_append] at hv
            rw [mem_fmvEqsFinset_iff, fmvEqs, fmv, fmv]
            rcases hv with hzip | hR
            · rcases mem_fmvEqs_zip hzip with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_left _ h1)
              · exact List.mem_append_left _ (List.mem_append_right _ h2)
            · exact List.mem_append_right _ hR
          have hwt_le : mvarWeight ar E' ≤ mvarWeight ar ((.rigid h₁ args₁, .rigid h₁ args₂) :: rest) :=
            mvarWeight_le_of_subset hsub
          have hsize : eqsSize E' < eqsSize ((.rigid h₁ args₁, .rigid h₁ args₂) :: rest) := by
            dsimp only [E']
            rw [eqsSize_append]
            have hz := eqsSize_zip_le args₁ args₂
            simp only [eqsSize, termSize]
            omega
          refine ⟨ar, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => by simp at h, validSubst_id ar,
            fun q hq => by
              rcases List.mem_append.mp hq with h1 | h2
              · exact hasArityEqs_zip hheadA.1 hheadA.2 q h1
              · exact hrestA q h2,
            fun q hq => by
              rcases List.mem_append.mp hq with h1 | h2
              · exact isPatternEqs_zip hheadP.1 hheadP.2 q h1
              · exact hrestP q h2,
            fun v hv => hlt v (mem_fmvEqsFinset_iff.mp (hsub (mem_fmvEqsFinset_iff.mpr hv))),
            by
              rcases Nat.lt_or_eq_of_le hwt_le with hltw | heqw
              · exact Or.inl hltw
              · exact Or.inr ⟨heqw, hsize⟩,
            ?_, ?_⟩
          · intro _ _ δ _ _ _ hunif' q hq
            rcases List.mem_cons.mp hq with rfl | hR
            · simp only [compSubst_id_right, psubst, psubstList_eq_map, PTerm.rigid.injEq,
                true_and]
              exact (isUnifier_zip_iff hlen).mp (fun z hz => hunif' z (List.mem_append_left _ hz))
            · simpa [compSubst_id_right] using hunif' q (List.mem_append_right _ hR)
          · intro arOut θ hθ hunif
            refine ⟨θ, hθ, fun q hq => ?_, fun _ _ => by simp⟩
            rcases List.mem_append.mp hq with hzip | hR
            · have h1 := hunif _ List.mem_cons_self
              simp only [psubst, psubstList_eq_map, PTerm.rigid.injEq, true_and] at h1
              exact (isUnifier_zip_iff hlen).mpr h1 q hzip
            · exact hunif q (List.mem_cons_of_mem _ hR)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          intro arOut θ _ hunif
          have h1 := hunif _ List.mem_cons_self
          simp only [psubst, psubstList_eq_map, PTerm.rigid.injEq] at h1
          have hlen : args₁.length = args₂.length := by
            have := congrArg List.length h1.2
            simpa using this
          have htrue : (h₁ == h₂ && args₁.length == args₂.length) = true := by
            simp [h1.1, hlen]
          exact hcond htrue
      | mvar F args =>
        simp only [unifyStep]
        have hspec := flexRigidStep_spec_swap (fun _ _ h => by cases h) ha hp hlt
        cases hres : flexRigidStep nextId F args (.rigid h₁ args₁) rest with
        | done => rw [hres] at hspec; exact False.elim hspec
        | fail => rw [hres] at hspec; exact hspec
        | step nextId' σ E' => rw [hres] at hspec; exact hspec
    | mvar F args₁ =>
      cases t with
      | lam b₂ =>
        simp only [unifyStep]
        have hspec := flexRigidStep_spec (fun _ _ h => by cases h) ha hp hlt
        cases hres : flexRigidStep nextId F args₁ (.lam b₂) rest with
        | done => rw [hres] at hspec; exact False.elim hspec
        | fail => rw [hres] at hspec; exact hspec
        | step nextId' σ E' =>
          rw [hres] at hspec
          obtain ⟨ar', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hspec
          exact ⟨ar', h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10⟩
      | rigid h₂ args₂ =>
        simp only [unifyStep]
        have hspec := flexRigidStep_spec (fun _ _ h => by cases h) ha hp hlt
        cases hres : flexRigidStep nextId F args₁ (.rigid h₂ args₂) rest with
        | done => rw [hres] at hspec; exact False.elim hspec
        | fail => rw [hres] at hspec; exact hspec
        | step nextId' σ E' =>
          rw [hres] at hspec
          obtain ⟨ar', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hspec
          exact ⟨ar', h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10⟩
      | mvar G args₂ =>
        rcases hheadP.1 with ⟨xs, rfl, hxs⟩
        rcases hheadP.2 with ⟨ys, rfl, hys⟩
        have harF : xs.length = ar F := by simpa using hheadA.1.1
        have harG : ys.length = ar G := by simpa using hheadA.2.1
        simp only [unifyStep, asBVarList_map_bvar]
        by_cases hFG : F = G
        · subst hFG
          have hlen : xs.length = ys.length := harF.trans harG.symm
          have hne_len : (xs.length != ys.length) = false := by simp [hlen]
          simp only [beq_self_eq_true, ↓reduceIte, hne_len, Bool.false_eq_true]
          by_cases hxy : xs = ys
          · subst hxy
            simp only [beq_self_eq_true, ↓reduceIte]
            have hsub : fmvEqsFinset rest ⊆
                fmvEqsFinset ((.mvar F (xs.map PTerm.bvar), .mvar F (xs.map PTerm.bvar)) :: rest) := by
              intro v hv
              rw [mem_fmvEqsFinset_iff] at hv ⊢
              exact List.mem_append_right _ hv
            have hwt_le := mvarWeight_le_of_subset (ar := ar) hsub
            have hsize : eqsSize rest <
                eqsSize ((.mvar F (xs.map PTerm.bvar), .mvar F (xs.map PTerm.bvar)) :: rest) := by
              simp only [eqsSize]
              have := termSize_pos (.mvar F (xs.map PTerm.bvar))
              omega
            refine ⟨ar, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => by simp at h, validSubst_id ar,
              hrestA, hrestP,
              fun v hv => hlt v (mem_fmvEqsFinset_iff.mp (hsub (mem_fmvEqsFinset_iff.mpr hv))),
              by
                rcases Nat.lt_or_eq_of_le hwt_le with hltw | heqw
                · exact Or.inl hltw
                · exact Or.inr ⟨heqw, hsize⟩,
              fun _ _ _ _ _ _ hunif' q hq => by
                rcases List.mem_cons.mp hq with rfl | hR
                · rfl
                · simpa [compSubst_id_right] using hunif' q hR,
              fun _ θ hθ hunif => ⟨θ, hθ, fun q hq => hunif q (List.mem_cons_of_mem _ hq),
                fun _ _ => by simp⟩⟩
          · have hbeq_xy : (xs == ys) = false := beq_false_of_ne hxy
            simp only [hbeq_xy, Bool.false_eq_true, ↓reduceIte]
            let sp := samePosRev xs ys
            let ar' := Function.update ar nextId sp.length
            let σ := flexSameSubst F xs ys nextId
            let E := (.mvar F (xs.map PTerm.bvar), .mvar F (ys.map PTerm.bvar)) :: rest
            let E' := psubstEqs σ rest
            have hFinE : F ∈ fmvEqsFinset E := by
              rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
              exact ⟨_, List.mem_cons_self, Or.inl (by simp [fmv])⟩
            have hFlt : F < nextId := hlt F (mem_fmvEqsFinset_iff.mp hFinE)
            have hσ : ValidSubst ar' ar' σ := flexSameSubst_valid harF (Nat.ne_of_gt hFlt)
            have hrestA' : HasArityEqs ar' rest := fun q hq =>
              hasArityEqs_update_fresh hlt ha q (List.mem_cons_of_mem _ hq)
            have haE' : HasArityEqs ar' E' := hasArityEqs_psubstEqs hσ hrestA' hrestP
            have hpE' : IsPatternEqs E' := isPatternEqs_psubstEqs hσ hrestA' hrestP
            have hsubFin : fmvEqsFinset E' ⊆ insert nextId ((fmvEqsFinset E).erase F) := by
              intro K hK
              rw [mem_fmvEqsFinset_iff] at hK
              rcases mem_fmvEqs_psubstEqs hσ hrestA' hrestP hK with
                ⟨hKR, hnone⟩ | ⟨M, _, u, hlook, hKu⟩
              · have hKF : K ≠ F := fun h => by
                  subst h; simp [σ, flexSameSubst] at hnone
                have hKE : K ∈ fmvEqsFinset E := by
                  rw [mem_fmvEqsFinset_iff]; exact List.mem_append_right _ hKR
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hKF, hKE⟩)
              · simp only [σ, flexSameSubst, lookupSubst_single] at hlook
                split_ifs at hlook with hMF
                · injection hlook with hEq; subst hEq
                  simp only [fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hKu
                  subst hKu; exact Finset.mem_insert_self _ _
            have hltE' : AllMVarsLtEqs (nextId + 1) E' := by
              intro K hK
              rcases Finset.mem_insert.mp (hsubFin (mem_fmvEqsFinset_iff.mpr hK)) with rfl | hmem'
              · dsimp only [MVarId]; omega
              · have := hlt K (mem_fmvEqsFinset_iff.mp (Finset.mem_of_mem_erase hmem'))
                dsimp only [MVarId] at K this ⊢; omega
            have hHnot : nextId ∉ fmvEqsFinset E := fun h =>
              Nat.lt_irrefl nextId (hlt nextId (mem_fmvEqsFinset_iff.mp h))
            have hwt : mvarWeight ar' E' < mvarWeight ar E :=
              mvarWeight_lt_of_shrink_one hFinE hHnot
                (fun v hv => Function.update_of_ne hv _ ar)
                (by simp only [ar', Function.update_self, ← harF]; exact samePosRev_length_lt hlen hxy)
                hsubFin
            have hdom : ∀ K u, lookupSubst σ K = some u → K < nextId + 1 ∧ AllMVarsLt (nextId + 1) u := by
              intro K u hlook
              simp only [σ, flexSameSubst, lookupSubst_single] at hlook
              split_ifs at hlook with hKF
              · injection hlook with hEq; subst hEq; rw [hKF]
                refine ⟨by dsimp only [MVarId] at F hFlt ⊢; omega, fun v hv => ?_⟩
                simp only [fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hv
                subst hv; dsimp only [MVarId]; omega
            refine ⟨ar', by omega, fun v hv => Function.update_of_ne (Nat.ne_of_lt hv) _ ar,
              hdom, hσ, haE', hpE', hltE', Or.inl hwt, ?_, ?_⟩
            · intro ar₂ arOut δ har₂ hσ₂ hδ hunif' q hq
              have haE0' : HasArityEqs ar' E := hasArityEqs_update_fresh hlt ha
              have haE₂ : HasArityEqs ar₂ E :=
                hasArityEqs_of_agree_lt (bound := nextId + 1) har₂
                  (fun v hv => by have := hlt v hv; dsimp only [MVarId] at v this ⊢; omega) haE0'
              have hrestA₂ : HasArityEqs ar₂ rest := fun r hr => haE₂ r (List.mem_cons_of_mem _ hr)
              rcases List.mem_cons.mp hq with rfl | hR
              · rw [← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).1 ⟨xs, rfl, hxs⟩,
                    ← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).2 ⟨ys, rfl, hys⟩,
                    flexSameSubst_sound F nextId hlen]
              · exact (isUnifier_psubstEqs_iff hσ₂ hδ hrestA₂ hrestP).mp hunif' q hR
            · intro arOut θ hθ hunif
              obtain ⟨δ, hδ, happ_eq, hpt_eq⟩ :=
                flexSameSubst_mgu hθ harF hlen hFlt (hunif _ List.mem_cons_self)
              refine ⟨δ, hδ, ?_, happ_eq⟩
              intro q hq
              rcases List.mem_map.mp hq with ⟨r, hrR, rfl⟩
              dsimp only
              have h1lt : AllMVarsLt nextId r.1 := fun v hv =>
                hlt v (mem_fmvEqs_iff.mpr ⟨r, List.mem_cons_of_mem _ hrR, Or.inl hv⟩)
              have h2lt : AllMVarsLt nextId r.2 := fun v hv =>
                hlt v (mem_fmvEqs_iff.mpr ⟨r, List.mem_cons_of_mem _ hrR, Or.inr hv⟩)
              rw [hpt_eq r.1 h1lt (hrestA r hrR).1 (hrestP r hrR).1,
                  hpt_eq r.2 h2lt (hrestA r hrR).2 (hrestP r hrR).2]
              exact hunif r (List.mem_cons_of_mem _ hrR)
        · have hbeq_FG : (F == G) = false := beq_false_of_ne hFG
          simp only [hbeq_FG, Bool.false_eq_true, ↓reduceIte]
          let cs := commonBVars xs ys
          let ar' := Function.update ar nextId cs.length
          let σ := flexDiffSubst F xs G ys nextId
          let E := (.mvar F (xs.map PTerm.bvar), .mvar G (ys.map PTerm.bvar)) :: rest
          let E' := psubstEqs σ rest
          have hFinE : F ∈ fmvEqsFinset E := by
            rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
            exact ⟨_, List.mem_cons_self, Or.inl (by simp [fmv])⟩
          have hGinE : G ∈ fmvEqsFinset E := by
            rw [mem_fmvEqsFinset_iff, mem_fmvEqs_iff]
            exact ⟨_, List.mem_cons_self, Or.inr (by simp [fmv])⟩
          have hFlt : F < nextId := hlt F (mem_fmvEqsFinset_iff.mp hFinE)
          have hGlt : G < nextId := hlt G (mem_fmvEqsFinset_iff.mp hGinE)
          have hσ : ValidSubst ar' ar' σ :=
            flexDiffSubst_valid hxs harF harG (Nat.ne_of_gt hFlt) (Nat.ne_of_gt hGlt)
          have hrestA' : HasArityEqs ar' rest := fun q hq =>
            hasArityEqs_update_fresh hlt ha q (List.mem_cons_of_mem _ hq)
          have haE' : HasArityEqs ar' E' := hasArityEqs_psubstEqs hσ hrestA' hrestP
          have hpE' : IsPatternEqs E' := isPatternEqs_psubstEqs hσ hrestA' hrestP
          have hsubFin : fmvEqsFinset E' ⊆ insert nextId (((fmvEqsFinset E).erase F).erase G) := by
            intro K hK
            rw [mem_fmvEqsFinset_iff] at hK
            rcases mem_fmvEqs_psubstEqs hσ hrestA' hrestP hK with
              ⟨hKR, hnone⟩ | ⟨M, _, u, hlook, hKu⟩
            · have hKF : K ≠ F := fun h => by rw [h] at hnone; simp [σ, flexDiffSubst] at hnone
              have hGF : G ≠ F := Ne.symm hFG
              have hKG : K ≠ G := fun h => by
                rw [h] at hnone; simp [σ, flexDiffSubst, hGF] at hnone
              have hKE : K ∈ fmvEqsFinset E := by
                rw [mem_fmvEqsFinset_iff]; exact List.mem_append_right _ hKR
              exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hKG, Finset.mem_erase.mpr ⟨hKF, hKE⟩⟩)
            · simp only [σ, flexDiffSubst, lookupSubst_cons] at hlook
              by_cases hMF : M = F
              · simp only [hMF, ↓reduceIte, Option.some.injEq] at hlook
                subst hlook
                have hmvL : fmv.fmvList ((commonBVars xs ys).map (fun x => PTerm.bvar (posInRev xs x))) = [] := by
                  have hrew : (commonBVars xs ys).map (fun x => PTerm.bvar (posInRev xs x)) =
                      ((commonBVars xs ys).map (posInRev xs)).map PTerm.bvar := by
                    rw [List.map_map]; rfl
                  rw [hrew, fmvList_map_bvar]
                simp only [fmv_lams, fmv, hmvL, List.mem_singleton] at hKu
                subst hKu; exact Finset.mem_insert_self _ _
              · simp only [hMF, ↓reduceIte] at hlook
                by_cases hMG : M = G
                · simp only [hMG, ↓reduceIte, Option.some.injEq] at hlook
                  subst hlook
                  have hmvL : fmv.fmvList ((commonBVars xs ys).map (fun x => PTerm.bvar (posInRev ys x))) = [] := by
                    have hrew : (commonBVars xs ys).map (fun x => PTerm.bvar (posInRev ys x)) =
                        ((commonBVars xs ys).map (posInRev ys)).map PTerm.bvar := by
                      rw [List.map_map]; rfl
                    rw [hrew, fmvList_map_bvar]
                  simp only [fmv_lams, fmv, hmvL, List.mem_singleton] at hKu
                  subst hKu; exact Finset.mem_insert_self _ _
                · simp [hMG, lookupSubst] at hlook
          have hltE' : AllMVarsLtEqs (nextId + 1) E' := by
            intro K hK
            rcases Finset.mem_insert.mp (hsubFin (mem_fmvEqsFinset_iff.mpr hK)) with rfl | hmem'
            · dsimp only [MVarId]; omega
            · have := hlt K (mem_fmvEqsFinset_iff.mp
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem')))
              dsimp only [MVarId] at K this ⊢; omega
          have hHnot : nextId ∉ fmvEqsFinset E := fun h =>
            Nat.lt_irrefl nextId (hlt nextId (mem_fmvEqsFinset_iff.mp h))
          have hwt : mvarWeight ar' E' < mvarWeight ar E :=
            (mvarWeight_lt_of_merge_two hFinE hGinE hFG hHnot
              (fun v hv => Function.update_of_ne hv _ ar)
              (by simp only [Function.update_self, ← harF]; exact commonBVars_length_le xs ys)
              hsubFin).1
          have hdom : ∀ K u, lookupSubst σ K = some u → K < nextId + 1 ∧ AllMVarsLt (nextId + 1) u := by
            intro K u hlook
            simp only [σ, flexDiffSubst, lookupSubst_cons] at hlook
            by_cases hKF : K = F
            · simp only [hKF, ↓reduceIte, Option.some.injEq] at hlook
              subst hlook; rw [hKF]
              refine ⟨by dsimp only [MVarId] at F hFlt ⊢; omega, fun v hv => ?_⟩
              have hmvL : fmv.fmvList ((commonBVars xs ys).map (fun x => PTerm.bvar (posInRev xs x))) = [] := by
                have hrew : (commonBVars xs ys).map (fun x => PTerm.bvar (posInRev xs x)) =
                    ((commonBVars xs ys).map (posInRev xs)).map PTerm.bvar := by
                  rw [List.map_map]; rfl
                rw [hrew, fmvList_map_bvar]
              simp only [fmv_lams, fmv, hmvL, List.mem_singleton] at hv
              subst hv; dsimp only [MVarId]; omega
            · simp only [hKF, ↓reduceIte] at hlook
              by_cases hKG : K = G
              · simp only [hKG, ↓reduceIte, Option.some.injEq] at hlook
                subst hlook; rw [hKG]
                refine ⟨by dsimp only [MVarId] at G hGlt ⊢; omega, fun v hv => ?_⟩
                have hmvL : fmv.fmvList ((commonBVars xs ys).map (fun x => PTerm.bvar (posInRev ys x))) = [] := by
                  have hrew : (commonBVars xs ys).map (fun x => PTerm.bvar (posInRev ys x)) =
                      ((commonBVars xs ys).map (posInRev ys)).map PTerm.bvar := by
                    rw [List.map_map]; rfl
                  rw [hrew, fmvList_map_bvar]
                simp only [fmv_lams, fmv, hmvL, List.mem_singleton] at hv
                subst hv; dsimp only [MVarId]; omega
              · simp [hKG, lookupSubst] at hlook
          refine ⟨ar', by omega, fun v hv => Function.update_of_ne (Nat.ne_of_lt hv) _ ar,
            hdom, hσ, haE', hpE', hltE', Or.inl hwt, ?_, ?_⟩
          · intro ar₂ arOut δ har₂ hσ₂ hδ hunif' q hq
            have haE0' : HasArityEqs ar' E := hasArityEqs_update_fresh hlt ha
            have haE₂ : HasArityEqs ar₂ E :=
              hasArityEqs_of_agree_lt (bound := nextId + 1) har₂
                (fun v hv => by have := hlt v hv; dsimp only [MVarId] at v this ⊢; omega) haE0'
            have hrestA₂ : HasArityEqs ar₂ rest := fun r hr => haE₂ r (List.mem_cons_of_mem _ hr)
            rcases List.mem_cons.mp hq with rfl | hR
            · rw [← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).1 ⟨xs, rfl, hxs⟩,
                  ← psubst_comp hσ₂ hδ (haE₂ _ List.mem_cons_self).2 ⟨ys, rfl, hys⟩,
                  flexDiffSubst_sound hFG xs ys]
            · exact (isUnifier_psubstEqs_iff hσ₂ hδ hrestA₂ hrestP).mp hunif' q hR
          · intro arOut θ hθ hunif
            obtain ⟨δ, hδ, happ_eq, hpt_eq⟩ :=
              flexDiffSubst_mgu hθ hxs hys harF harG hFG hFlt hGlt (hunif _ List.mem_cons_self)
            refine ⟨δ, hδ, ?_, happ_eq⟩
            intro q hq
            rcases List.mem_map.mp hq with ⟨r, hrR, rfl⟩
            dsimp only
            have h1lt : AllMVarsLt nextId r.1 := fun v hv =>
              hlt v (mem_fmvEqs_iff.mpr ⟨r, List.mem_cons_of_mem _ hrR, Or.inl hv⟩)
            have h2lt : AllMVarsLt nextId r.2 := fun v hv =>
              hlt v (mem_fmvEqs_iff.mpr ⟨r, List.mem_cons_of_mem _ hrR, Or.inr hv⟩)
            rw [hpt_eq r.1 h1lt (hrestA r hrR).1 (hrestP r hrR).1,
                hpt_eq r.2 h2lt (hrestA r hrR).2 (hrestP r hrR).2]
            exact hunif r (List.mem_cons_of_mem _ hrR)

/-! ### Executable Pattern Unifier (`unifyPattern`, `unifyPatternFuel`) & Flagship Theorem 1 -/

/-- Lexicographic termination helper for `unifyPatternLoop`. -/
private theorem unifyStep_decreases_lex {nextId nextId' : Nat} {σ : PSubst} {E E' : Eqs}
    (hwf : isWellFormedB nextId E = true)
    (hstep : unifyStep nextId E = .step nextId' σ E') :
    Prod.Lex (· < ·) (· < ·) (canonWeight E', eqsSize E') (canonWeight E, eqsSize E) := by
  have hp : IsPatternEqs E := (isPatternEqsB_eq_true_iff E).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).1
  have ha : HasArityEqs (inferArity E) E := (hasArityEqsB_eq_true_iff _ E).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).2
  have hlt : AllMVarsLtEqs nextId E := (allMVarsLtEqsB_eq_true_iff nextId E).mp
    ((Bool.and_eq_true _ _).mp hwf).2
  have hspec := unifyStep_spec ha hp hlt
  rw [hstep] at hspec
  obtain ⟨ar', _, _, _, _, haE', _, _, hdec, _, _⟩ := hspec
  rw [canonWeight_eq_mvarWeight haE', canonWeight_eq_mvarWeight ha]
  rcases hdec with hltw | ⟨heqw, hlts⟩
  · exact Prod.Lex.left _ _ hltw
  · rw [heqw]; exact Prod.Lex.right _ hlts

/-- Total, fuel-free well-founded unification loop over `(nextId, E)`, terminating on the
lexicographic measure `(canonWeight E, eqsSize E)`. -/
def unifyPatternLoop (nextId : Nat) (E : Eqs) : Option PSubst :=
  if _hwf : isWellFormedB nextId E = true then
    match _hstep : unifyStep nextId E with
    | .done => some idSubst
    | .fail => none
    | .step nextId' σ E' =>
      match unifyPatternLoop nextId' E' with
      | some σ' => some (compSubst σ' σ)
      | none => none
  else
    none
termination_by (canonWeight E, eqsSize E)
decreasing_by
  exact unifyStep_decreases_lex _hwf _hstep

/-- One-step unfolding of `unifyPatternLoop` when `isWellFormedB nextId E = true`. -/
private theorem unifyPatternLoop_unfold {nextId : Nat} {E : Eqs}
    (hwf : isWellFormedB nextId E = true) :
    unifyPatternLoop nextId E =
      match unifyStep nextId E with
      | .done => some idSubst
      | .fail => none
      | .step nextId' σ E' =>
        match unifyPatternLoop nextId' E' with
        | some σ' => some (compSubst σ' σ)
        | none => none := by
  conv_lhs => rw [unifyPatternLoop]
  simp only [hwf, ↓reduceDIte]
  split <;> simp only [*]

/-- **Miller's Executable Higher-Order Pattern Unifier (`unifyPattern`):**
Given a finite list of pattern equations `E`, computes a Most General Unifier `some σ` or
rejects unsolvable systems with `none`. -/
def unifyPattern (E : Eqs) : Option PSubst :=
  unifyPatternLoop (freshStart E) E

/-- Result type for fuel-bounded kernel evaluation of `unifyPattern` (`rfl`/`decide` traces). -/
inductive FuelResult : Type
  | ok (σ : PSubst)
  | fail
  | outOfFuel
  deriving DecidableEq, Repr

/-- Primitive-recursive fuel-bounded mirror of `unifyPatternLoop` for instant kernel reduction. -/
def unifyPatternFuel : Nat → Nat → Eqs → FuelResult
  | 0, _, _ => .outOfFuel
  | fuel + 1, nextId, E =>
    match unifyStep nextId E with
    | .done => .ok idSubst
    | .fail => .fail
    | .step nextId' σ E' =>
      match unifyPatternFuel fuel nextId' E' with
      | .ok σ' => .ok (compSubst σ' σ)
      | .fail => .fail
      | .outOfFuel => .outOfFuel

/-- Whenever `unifyPatternFuel` terminates with `.ok σ` or `.fail` on a well-formed pattern
problem, it agrees identically with the total well-founded `unifyPatternLoop`. -/
theorem unifyPatternFuel_agrees (fuel : Nat) :
    ∀ {ar : MVarId → Nat} {nextId : Nat} {E : Eqs},
      HasArityEqs ar E → IsPatternEqs E → AllMVarsLtEqs nextId E →
      (∀ σ, unifyPatternFuel fuel nextId E = .ok σ → unifyPatternLoop nextId E = some σ) ∧
      (unifyPatternFuel fuel nextId E = .fail → unifyPatternLoop nextId E = none) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨fun _ h => (by cases h), fun h => (by cases h)⟩
  | succ fuel ih =>
    intro ar nextId E ha hp hlt
    have hwf : isWellFormedB nextId E = true := by
      simp only [isWellFormedB, Bool.and_eq_true]
      exact ⟨⟨(isPatternEqsB_eq_true_iff E).mpr hp,
              (hasArityEqsB_eq_true_iff _ E).mpr (hasArityEqs_inferArity ha)⟩,
             (allMVarsLtEqsB_eq_true_iff nextId E).mpr hlt⟩
    have hspec := unifyStep_spec ha hp hlt
    cases hstep : unifyStep nextId E with
    | done =>
      constructor
      · intro σ hok
        simp only [unifyPatternFuel, hstep, FuelResult.ok.injEq] at hok
        subst hok
        rw [unifyPatternLoop_unfold hwf, hstep]
      · intro hfail
        simp [unifyPatternFuel, hstep] at hfail
    | fail =>
      constructor
      · intro σ hok
        simp [unifyPatternFuel, hstep] at hok
      · intro _
        rw [unifyPatternLoop_unfold hwf, hstep]
    | step nextId' σ₁ E' =>
      rw [hstep] at hspec
      obtain ⟨ar', _, _, _, _, haE', hpE', hltE', _, _, _⟩ := hspec
      obtain ⟨ihOk, ihFail⟩ := ih haE' hpE' hltE'
      constructor
      · intro σ hok
        simp only [unifyPatternFuel, hstep] at hok
        cases hrec : unifyPatternFuel fuel nextId' E' with
        | ok σ₂ =>
          rw [hrec] at hok; injection hok with hEq; subst hEq
          rw [unifyPatternLoop_unfold hwf, hstep]
          dsimp only
          rw [ihOk σ₂ hrec]
        | fail => rw [hrec] at hok; cases hok
        | outOfFuel => rw [hrec] at hok; cases hok
      · intro hfail
        simp only [unifyPatternFuel, hstep] at hfail
        cases hrec : unifyPatternFuel fuel nextId' E' with
        | ok _ => rw [hrec] at hfail; cases hfail
        | outOfFuel => rw [hrec] at hfail; cases hfail
        | fail =>
          rw [unifyPatternLoop_unfold hwf, hstep]
          dsimp only
          rw [ihFail hrec]

/-- **Core Inductive Theorem for `unifyPatternLoop`:**
Proves soundness, completeness, unitary MGU factoring, and exact unsolvability simultaneously
by well-founded induction on `(canonWeight E, eqsSize E)`. -/
theorem unifyPatternLoop_spec {ar : MVarId → Nat} {nextId : Nat} {E : Eqs}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E) (hlt : AllMVarsLtEqs nextId E) :
    (∀ σ, unifyPatternLoop nextId E = some σ →
      ∃ ar' : MVarId → Nat,
        (∀ v < nextId, ar' v = ar v) ∧
        ValidSubst ar' ar' σ ∧
        IsUnifier σ E ∧
        (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
          ∃ δ, ValidSubst ar' arOut δ ∧
            ∀ v < nextId, applyVar (compSubst δ σ) ar' v = applyVar θ ar v)) ∧
    (unifyPatternLoop nextId E = none →
      ∀ arOut θ, ValidSubst ar arOut θ → ¬ IsUnifier θ E) := by
  have hwf : isWellFormedB nextId E = true := by
    simp only [isWellFormedB, Bool.and_eq_true]
    exact ⟨⟨(isPatternEqsB_eq_true_iff E).mpr hp,
            (hasArityEqsB_eq_true_iff _ E).mpr (hasArityEqs_inferArity ha)⟩,
           (allMVarsLtEqsB_eq_true_iff nextId E).mpr hlt⟩
  have hspec := unifyStep_spec ha hp hlt
  cases hstep : unifyStep nextId E with
  | done =>
    rw [hstep] at hspec; subst hspec
    have hunfold : unifyPatternLoop nextId [] = some idSubst := by
      rw [unifyPatternLoop_unfold hwf, hstep]
    refine ⟨fun σ hσ => ?_, fun hnone => (by rw [hunfold] at hnone; cases hnone)⟩
    rw [hunfold] at hσ; injection hσ with hEq; subst hEq
    exact ⟨ar, fun _ _ => rfl, validSubst_id ar, fun _ h => (by cases h),
      fun arOut θ hθ _ => ⟨θ, hθ, fun _ _ => (by simp)⟩⟩
  | fail =>
    rw [hstep] at hspec
    have hunfold : unifyPatternLoop nextId E = none := by
      rw [unifyPatternLoop_unfold hwf, hstep]
    exact ⟨fun _ h => (by rw [hunfold] at h; cases h), fun _ => hspec⟩
  | step nextId' σ₁ E' =>
    rw [hstep] at hspec
    obtain ⟨ar₁, hle1, har1, hσ₁_dom, hσ1, haE', hpE', hltE', _, hsound1, hmgu1⟩ := hspec
    obtain ⟨ihSome, ihNone⟩ := unifyPatternLoop_spec haE' hpE' hltE'
    have hunfold : unifyPatternLoop nextId E =
        match unifyPatternLoop nextId' E' with
        | some σ₂ => some (compSubst σ₂ σ₁)
        | none => none := by
      rw [unifyPatternLoop_unfold hwf, hstep]
    cases hrec : unifyPatternLoop nextId' E' with
    | none =>
      rw [hrec] at hunfold
      refine ⟨fun _ h => (by rw [hunfold] at h; cases h), fun _ arOut θ hθ hunif => ?_⟩
      obtain ⟨δ₁, hδ₁, hunif', _⟩ := hmgu1 arOut θ hθ hunif
      exact ihNone hrec arOut δ₁ hδ₁ hunif'
    | some σ₂ =>
      rw [hrec] at hunfold
      obtain ⟨ar₂, har2, hσ₂, hunif₂, hmgu₂⟩ := ihSome σ₂ hrec
      have hσ₁_ar₂ : ValidSubst ar₂ ar₂ σ₁ := by
        refine ⟨fun F u hlook => ?_, fun _ _ => rfl⟩
        obtain ⟨hFlt', hult'⟩ := hσ₁_dom F u hlook
        obtain ⟨hc, hpU, haU, hlam⟩ := hσ1.bound_ok F u hlook
        refine ⟨hc, hpU, ?_, ?_⟩
        · exact (hasArity_congr (fun K hK => (har2 K (hult' K hK)).symm)).mp haU
        · rwa [har2 F hFlt']
      have hcomp_valid : ValidSubst ar₂ ar₂ (compSubst σ₂ σ₁) := validSubst_comp hσ₁_ar₂ hσ₂
      have hunif_comp : IsUnifier (compSubst σ₂ σ₁) E :=
        hsound1 ar₂ ar₂ σ₂ har2 hσ₁_ar₂ hσ₂ hunif₂
      refine ⟨fun σ hσ => ?_, fun hnone => (by rw [hunfold] at hnone; cases hnone)⟩
      rw [hunfold] at hσ; injection hσ with hEq; subst hEq
      refine ⟨ar₂, fun v hv => (har2 v (Nat.lt_of_lt_of_le hv hle1)).trans (har1 v hv),
        hcomp_valid, hunif_comp, fun arOut θ hθ hunif => ?_⟩
      obtain ⟨δ₁, hδ₁, hunif', happ1⟩ := hmgu1 arOut θ hθ hunif
      obtain ⟨δ₂, hδ₂, happ2⟩ := hmgu₂ arOut δ₁ hδ₁ hunif'
      refine ⟨δ₂, hδ₂, fun v hv => ?_⟩
      have hv' : v < nextId' := Nat.lt_of_lt_of_le hv hle1
      rw [← psubst_applyVar_eq_comp hcomp_valid hδ₂ v,
          ← psubst_applyVar_eq_comp hσ₁_ar₂ hσ₂ v,
          psubst_comp hσ₂ hδ₂ (applyVar_valid hσ₁_ar₂ v).2.2.1 (applyVar_valid hσ₁_ar₂ v).2.1]
      have hfmv_av : AllMVarsLt nextId' (applyVar σ₁ ar₂ v) := by
        unfold applyVar
        cases hlook : lookupSubst σ₁ v with
        | some u => exact (hσ₁_dom v u hlook).2
        | none =>
          intro K hK
          simp only [fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hK
          subst hK; exact hv'
      have hha1 : HasArity ar₁ (applyVar σ₁ ar₂ v) :=
        (hasArity_congr (fun K hK => har2 K (hfmv_av K hK))).mp (applyVar_valid hσ₁_ar₂ v).2.2.1
      have heq_sub : psubst (compSubst δ₂ σ₂) (applyVar σ₁ ar₂ v) = psubst δ₁ (applyVar σ₁ ar₂ v) :=
        psubst_eq_of_applyVar_eq_across (validSubst_comp hσ₂ hδ₂) hδ₁
          (applyVar_valid hσ₁_ar₂ v).2.2.1 hha1 (applyVar_valid hσ₁_ar₂ v).2.1
          (fun K hK => happ2 K (hfmv_av K hK))
      rw [heq_sub]
      have har_eq : applyVar σ₁ ar₂ v = applyVar σ₁ ar₁ v := by
        simp only [applyVar, har2 v hv']
      rw [har_eq, psubst_applyVar_eq_comp hσ1 hδ₁ v]
      exact happ1 v hv
termination_by (canonWeight E, eqsSize E)
decreasing_by
  exact unifyStep_decreases_lex hwf hstep

/-- **Soundness of `unifyPattern` (`unifyPattern_sound`):**
Whenever `unifyPattern E = some σ` on a well-formed pattern problem `E`, `σ` is a valid
pattern substitution unifying every equation in `E`. -/
theorem unifyPattern_sound {ar : MVarId → Nat} {E : Eqs} {σ : PSubst}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E)
    (hres : unifyPattern E = some σ) :
    ∃ ar' : MVarId → Nat,
      (∀ v < freshStart E, ar' v = ar v) ∧ ValidSubst ar' ar' σ ∧ IsUnifier σ E := by
  obtain ⟨hSome, _⟩ := unifyPatternLoop_spec ha hp (allMVarsLtEqs_freshStart E)
  obtain ⟨ar', har', hσ, hunif, _⟩ := hSome σ hres
  exact ⟨ar', har', hσ, hunif⟩

/-- **Completeness & Unitary MGU of `unifyPattern` (`unifyPattern_complete_mgu`):**
For ANY valid unifier `θ` of a well-formed pattern problem `E`, `unifyPattern E` succeeds with
`some σ` and `θ` factors as `δ ∘ σ` (both pointwise via `applyVar` on every `v ∈ fmvEqs E`
and extensionally on every pattern term over `freshStart E`). -/
theorem unifyPattern_complete_mgu {ar arOut : MVarId → Nat} {E : Eqs} {θ : PSubst}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E)
    (hθ : ValidSubst ar arOut θ) (hunif : IsUnifier θ E) :
    ∃ (σ : PSubst) (ar' : MVarId → Nat) (δ : PSubst),
      unifyPattern E = some σ ∧
      (∀ v < freshStart E, ar' v = ar v) ∧
      ValidSubst ar' ar' σ ∧
      ValidSubst ar' arOut δ ∧
      IsUnifier σ E ∧
      (∀ v ∈ fmvEqs E, applyVar (compSubst δ σ) ar' v = applyVar θ ar v) ∧
      (∀ t, AllMVarsLt (freshStart E) t → HasArity ar t → IsPattern t →
        psubst δ (psubst σ t) = psubst θ t) := by
  obtain ⟨hSome, hNone⟩ := unifyPatternLoop_spec ha hp (allMVarsLtEqs_freshStart E)
  cases hres : unifyPattern E with
  | none =>
    exact absurd hunif (hNone hres arOut θ hθ)
  | some σ =>
    obtain ⟨ar', har', hσ, hunifσ, hmgu⟩ := hSome σ hres
    obtain ⟨δ, hδ, happ⟩ := hmgu arOut θ hθ hunif
    refine ⟨σ, ar', δ, rfl, har', hσ, hδ, hunifσ,
      fun v hv => happ v (allMVarsLtEqs_freshStart E v hv), fun t hlt hat hpt => ?_⟩
    have hat' : HasArity ar' t := (hasArity_congr (fun v hv => (har' v (hlt v hv)).symm)).mp hat
    rw [psubst_comp hσ hδ hat' hpt]
    exact psubst_eq_of_applyVar_eq_across (validSubst_comp hσ hδ) hθ hat' hat hpt
      (fun v hv => happ v (hlt v hv))

/-- Helper: lookup in `l.map (fun v => (v, f v))` returns `some (f K)` iff `K ∈ l`. -/
private theorem lookupSubst_map_fn (l : List MVarId) (f : MVarId → PTerm) (K : MVarId) :
    lookupSubst (l.map (fun v => (v, f v))) K = if K ∈ l then some (f K) else none := by
  induction l with
  | nil => simp [lookupSubst]
  | cons a as ih =>
    simp only [List.map_cons, lookupSubst_cons, List.mem_cons]
    by_cases hKa : K = a
    · subst hKa; simp
    · simp [hKa, ih]

/-- **Exact Decidability of `unifyPattern` (`unifyPattern_none_iff_no_unifier`):**
`unifyPattern E = none` iff `E` admits NO valid unifier. -/
theorem unifyPattern_none_iff_no_unifier {ar : MVarId → Nat} {E : Eqs}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E) :
    unifyPattern E = none ↔ ¬ ∃ (arOut : MVarId → Nat) (θ : PSubst),
      ValidSubst ar arOut θ ∧ IsUnifier θ E := by
  obtain ⟨_, hNone⟩ := unifyPatternLoop_spec ha hp (allMVarsLtEqs_freshStart E)
  constructor
  · rintro hnone ⟨arOut, θ, hθ, hunif⟩
    exact hNone hnone arOut θ hθ hunif
  · intro hno
    cases hres : unifyPattern E with
    | none => rfl
    | some σ =>
      obtain ⟨ar', har', hσ, hunif⟩ := unifyPattern_sound ha hp hres
      let rhsMVars : List MVarId := (fmvEqs E).flatMap (fun v => fmv (applyVar σ ar' v))
      let arOut : MVarId → Nat := fun v => if v ∈ rhsMVars then ar' v else ar v
      let σE : PSubst := (fmvEqs E).map (fun v => (v, applyVar σ ar' v))
      let σR : PSubst := rhsMVars.map (fun v => (v, PTerm.lams (ar v) (PTerm.const 0)))
      let θ : PSubst := σE ++ σR
      have hθ : ValidSubst ar arOut θ := by
        refine ⟨fun K u hlook => ?_, fun K hnone => ?_⟩
        · rw [lookupSubst_append, lookupSubst_map_fn] at hlook
          by_cases hKE : K ∈ fmvEqs E
          · simp only [hKE, ↓reduceIte, Option.some.injEq] at hlook
            subst hlook
            obtain ⟨hc, hpK, haK, hlamK⟩ := applyVar_valid hσ K
            have harEq : ar' K = ar K := har' K (allMVarsLtEqs_freshStart E K hKE)
            refine ⟨hc, hpK, ?_, harEq ▸ hlamK⟩
            refine (hasArity_congr (fun M hM => ?_)).mp haK
            have hMR : M ∈ rhsMVars := List.mem_flatMap.mpr ⟨K, hKE, hM⟩
            dsimp only [arOut]
            simp only [hMR, ↓reduceIte]
          · simp only [hKE, ↓reduceIte, σR, lookupSubst_map_fn] at hlook
            by_cases hKR : K ∈ rhsMVars
            · simp only [hKR, ↓reduceIte, Option.some.injEq] at hlook
              subst hlook
              exact ⟨by rw [closedAt_lams, Nat.zero_add]; simp [PTerm.const, ClosedAt,
                       ClosedAt.ClosedAtList],
                     by rw [isPattern_lams]; exact isPattern_const 0,
                     by rw [hasArity_lams]; exact hasArity_const arOut 0,
                     by rw [leadingLams_lams]; omega⟩
            · simp only [hKR, ↓reduceIte] at hlook; cases hlook
        · rw [lookupSubst_append, lookupSubst_map_fn] at hnone
          by_cases hKE : K ∈ fmvEqs E
          · simp only [hKE, ↓reduceIte] at hnone; cases hnone
          · simp only [hKE, ↓reduceIte, σR, lookupSubst_map_fn] at hnone
            by_cases hKR : K ∈ rhsMVars
            · simp only [hKR, ↓reduceIte] at hnone; cases hnone
            · dsimp only [arOut]
              simp only [hKR, ↓reduceIte]
      have hunifθ : IsUnifier θ E := by
        have hEqTerm : ∀ t, AllMVarsLt (freshStart E) t → (∀ v ∈ fmv t, v ∈ fmvEqs E) →
            HasArity ar t → IsPattern t → psubst θ t = psubst σ t := by
          intro t hlt hsub hat hpt
          have hat' : HasArity ar' t :=
            (hasArity_congr (fun v hv => (har' v (hlt v hv)).symm)).mp hat
          refine psubst_eq_of_applyVar_eq_across hθ hσ hat hat' hpt (fun v hv => ?_)
          have hvE : v ∈ fmvEqs E := hsub v hv
          simp only [applyVar, θ, σE, lookupSubst_append, lookupSubst_map_fn, hvE, ↓reduceIte]
        intro p hpE
        have h1lt : AllMVarsLt (freshStart E) p.1 := fun v hv =>
          allMVarsLtEqs_freshStart E v (mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inl hv⟩)
        have h2lt : AllMVarsLt (freshStart E) p.2 := fun v hv =>
          allMVarsLtEqs_freshStart E v (mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inr hv⟩)
        rw [hEqTerm p.1 h1lt (fun v hv => mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inl hv⟩) (ha p hpE).1 (hp p hpE).1,
            hEqTerm p.2 h2lt (fun v hv => mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inr hv⟩) (ha p hpE).2 (hp p hpE).2]
        exact hunif p hpE
      exact absurd ⟨arOut, θ, hθ, hunifθ⟩ hno

/-- **Flagship Theorem 1 — Miller's (1991) Decidability & Unitary MGU Theorem for `L_λ`:**
For every well-formed higher-order pattern equation system `E` (`IsPatternEqs E`, `HasArityEqs ar E`),
the executable algorithm `unifyPattern E` is sound, complete with a unique-up-to-renaming
Most General Unifier (`MGU`), and decides unifiability exactly. -/
theorem miller91_pattern_unification_decidable_mgu {ar : MVarId → Nat} {E : Eqs}
    (ha : HasArityEqs ar E) (hp : IsPatternEqs E) :
    (∀ σ, unifyPattern E = some σ →
      ∃ ar', (∀ v < freshStart E, ar' v = ar v) ∧ ValidSubst ar' ar' σ ∧ IsUnifier σ E) ∧
    (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
      ∃ σ ar' δ,
        unifyPattern E = some σ ∧
        (∀ v < freshStart E, ar' v = ar v) ∧
        ValidSubst ar' ar' σ ∧ ValidSubst ar' arOut δ ∧ IsUnifier σ E ∧
        (∀ v ∈ fmvEqs E, applyVar (compSubst δ σ) ar' v = applyVar θ ar v) ∧
        (∀ t, AllMVarsLt (freshStart E) t → HasArity ar t → IsPattern t →
          psubst δ (psubst σ t) = psubst θ t)) ∧
    (unifyPattern E = none ↔ ¬ ∃ arOut θ, ValidSubst ar arOut θ ∧ IsUnifier θ E) :=
  ⟨fun _ h => unifyPattern_sound ha hp h,
   fun _ _ hθ hu => unifyPattern_complete_mgu ha hp hθ hu,
   unifyPattern_none_iff_no_unifier ha hp⟩

/-! ### Flagship Theorem 2 — Sharpness at the Pattern Boundary & Concrete `rfl` Traces -/

/-- Repeated-variable non-pattern equation `λx. F(x, x) =?= λx. x` (breaks `args.Nodup`). -/
def eqRepeat : Eqs :=
  [(.lam (.mvar 0 [PTerm.bvar 0, PTerm.bvar 0]), .lam (PTerm.bvar 0))]

/-- Arity map for `eqRepeat`: `F` (`0`) has arity `2`. -/
def arRepeat : MVarId → Nat
  | 0 => 2
  | _ => 0

/-- First projection unifier `θ_proj1 : F ↦ λu v. u` for `λx. F(x, x) =?= λx. x`. -/
def thetaProj1 : PSubst :=
  singleSubst 0 (PTerm.lams 2 (PTerm.bvar 1))

/-- Second projection unifier `θ_proj2 : F ↦ λu v. v` for `λx. F(x, x) =?= λx. x`. -/
def thetaProj2 : PSubst :=
  singleSubst 0 (PTerm.lams 2 (PTerm.bvar 0))

/-- Helper: `eqRepeat` violates Miller's distinct-bound-variable pattern condition `IsPatternEqs`. -/
theorem eqRepeat_not_pattern : ¬ IsPatternEqs eqRepeat := by
  intro hp
  have h1 := (hp _ List.mem_cons_self).1
  simp only [IsPattern] at h1
  rcases h1 with ⟨xs, hxs, hnd⟩
  have h0 : xs = [0, 0] := by
    have hmap : xs.map PTerm.bvar = [0, 0].map PTerm.bvar := hxs.symm
    exact List.map_injective_iff.mpr bvar_injective hmap
  subst h0
  simp at hnd

/-- **Sharpness (a) — Repeated-Variable Non-Pattern (`λx. F(x, x) =?= λx. x`) Breaks Unitary MGU:**
1. `eqRepeat` is NOT a pattern (`¬ IsPatternEqs eqRepeat`).
2. `thetaProj1` (`λu v. u`) and `thetaProj2` (`λu v. v`) are both valid unifiers of `eqRepeat`.
3. Every valid unifier `σ` of `eqRepeat` maps `F` to either `λu v. u` or `λu v. v`.
4. `thetaProj1` and `thetaProj2` are incomparable, and **NO single valid unifier `σ` can
   subsume both** (no single MGU exists!). -/
theorem sharpness_repeated_var_no_mgu :
    ¬ IsPatternEqs eqRepeat ∧
    (ValidSubst arRepeat arRepeat thetaProj1 ∧ IsUnifier thetaProj1 eqRepeat) ∧
    (ValidSubst arRepeat arRepeat thetaProj2 ∧ IsUnifier thetaProj2 eqRepeat) ∧
    (∀ arOut σ, ValidSubst arRepeat arOut σ → IsUnifier σ eqRepeat →
      applyVar σ arRepeat 0 = PTerm.lams 2 (PTerm.bvar 1) ∨
      applyVar σ arRepeat 0 = PTerm.lams 2 (PTerm.bvar 0)) ∧
    (¬ ∃ δ : PSubst, applyVar (compSubst δ thetaProj1) arRepeat 0 = applyVar thetaProj2 arRepeat 0) ∧
    (¬ ∃ δ : PSubst, applyVar (compSubst δ thetaProj2) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
    (¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
      ValidSubst arRepeat arOut σ ∧ IsUnifier σ eqRepeat ∧
      (∃ δ₁, applyVar (compSubst δ₁ σ) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
      (∃ δ₂, applyVar (compSubst δ₂ σ) arRepeat 0 = applyVar thetaProj2 arRepeat 0)) := by
  have hv1 : ValidSubst arRepeat arRepeat thetaProj1 := by
    refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
    simp only [thetaProj1, lookupSubst_single] at hlook
    split_ifs at hlook with hK
    · injection hlook with hEq; subst hEq; rw [hK]
      exact ⟨by simp [ClosedAt, ClosedAt.ClosedAtList, PTerm.lams, PTerm.bvar],
             by decide,
             by simp [HasArity, HasArity.HasArityList, PTerm.lams, PTerm.bvar],
             by simp [leadingLams_lams, arRepeat]⟩
  have hv2 : ValidSubst arRepeat arRepeat thetaProj2 := by
    refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
    simp only [thetaProj2, lookupSubst_single] at hlook
    split_ifs at hlook with hK
    · injection hlook with hEq; subst hEq; rw [hK]
      exact ⟨by simp [ClosedAt, ClosedAt.ClosedAtList, PTerm.lams, PTerm.bvar],
             by decide,
             by simp [HasArity, HasArity.HasArityList, PTerm.lams, PTerm.bvar],
             by simp [leadingLams_lams, arRepeat]⟩
  have hu1 : IsUnifier thetaProj1 eqRepeat := by
    intro p hp; simp only [eqRepeat, List.mem_singleton] at hp; subst hp; decide
  have hu2 : IsUnifier thetaProj2 eqRepeat := by
    intro p hp; simp only [eqRepeat, List.mem_singleton] at hp; subst hp; decide
  have hclass : ∀ arOut σ, ValidSubst arRepeat arOut σ → IsUnifier σ eqRepeat →
      applyVar σ arRepeat 0 = PTerm.lams 2 (PTerm.bvar 1) ∨
      applyVar σ arRepeat 0 = PTerm.lams 2 (PTerm.bvar 0) := by
    intro arOut σ hσ hunif
    obtain ⟨hc, _, _, hlam⟩ := applyVar_valid hσ 0
    have hlam2 : 2 ≤ leadingLams (applyVar σ arRepeat 0) := by simpa [arRepeat] using hlam
    obtain ⟨body, hbody, _⟩ := exists_lams_of_le_leadingLams hlam2
    have hEq := hunif _ List.mem_cons_self
    dsimp only [eqRepeat] at hEq
    simp only [psubst, psubst.psubstList, PTerm.lam.injEq] at hEq
    have h0eq : psubst σ (.mvar 0 [PTerm.bvar 0, PTerm.bvar 0]) =
        substEnv 0 [PTerm.bvar 0, PTerm.bvar 0] body := by
      have hm := psubst_mvar_eq_applySpine_applyVar (ar := arRepeat) σ 0 (xs := [0, 0]) rfl
      simp only [List.map_cons, List.map_nil, hbody] at hm
      rw [hm]
      simpa using applySpine_lams body [PTerm.bvar 0, PTerm.bvar 0]
    have hEq2 : psubst σ (.mvar 0 [PTerm.bvar 0, PTerm.bvar 0]) = PTerm.bvar 0 := by
      simpa [psubst, psubst.psubstList, PTerm.bvar] using hEq
    rw [h0eq] at hEq2
    rw [hbody, closedAt_lams, Nat.zero_add] at hc
    cases body with
    | lam b => simp [substEnv, PTerm.bvar] at hEq2
    | mvar mv args => simp [substEnv, PTerm.bvar] at hEq2
    | rigid hd args =>
      cases hd with
      | const c => simp [substEnv, PTerm.bvar] at hEq2
      | bvar i =>
        simp only [ClosedAt, closedAtList_iff] at hc
        dsimp only [BVarId] at i hc
        have hi : i < 2 := hc.1
        have hargs_nil : args = [] := by
          cases args with
          | nil => rfl
          | cons a as =>
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl <;>
              simp [substEnv, substEnvList_eq_map, shift, applyHead, PTerm.bvar] at hEq2
        subst hargs_nil
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inr hbody
        · exact Or.inl hbody
  have hincomp1 : ¬ ∃ δ : PSubst,
      applyVar (compSubst δ thetaProj1) arRepeat 0 = applyVar thetaProj2 arRepeat 0 := by
    rintro ⟨δ, hδ⟩
    simp only [applyVar, lookupSubst_comp, thetaProj1, thetaProj2, lookupSubst_single,
      ↓reduceIte, psubst_lams, psubst_bvar] at hδ
    cases hδ
  have hincomp2 : ¬ ∃ δ : PSubst,
      applyVar (compSubst δ thetaProj2) arRepeat 0 = applyVar thetaProj1 arRepeat 0 := by
    rintro ⟨δ, hδ⟩
    simp only [applyVar, lookupSubst_comp, thetaProj1, thetaProj2, lookupSubst_single,
      ↓reduceIte, psubst_lams, psubst_bvar] at hδ
    cases hδ
  have hnomgu : ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
      ValidSubst arRepeat arOut σ ∧ IsUnifier σ eqRepeat ∧
      (∃ δ₁, applyVar (compSubst δ₁ σ) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
      (∃ δ₂, applyVar (compSubst δ₂ σ) arRepeat 0 = applyVar thetaProj2 arRepeat 0) := by
    rintro ⟨arOut, σ, hσ, hu, ⟨δ₁, h1⟩, ⟨δ₂, h2⟩⟩
    have hval := hclass arOut σ hσ hu
    cases hlook : lookupSubst σ 0 with
    | none =>
      simp only [applyVar, hlook, arRepeat, PTerm.lams] at hval
      rcases hval with h | h <;> cases h
    | some u =>
      simp only [applyVar, hlook] at hval
      simp only [applyVar, lookupSubst_comp, hlook, thetaProj1, thetaProj2, lookupSubst_single,
        ↓reduceIte] at h1 h2
      rcases hval with rfl | rfl
      · simp only [psubst_lams, psubst_bvar] at h2; cases h2
      · simp only [psubst_lams, psubst_bvar] at h1; cases h1
  exact ⟨eqRepeat_not_pattern, ⟨hv1, hu1⟩, ⟨hv2, hu2⟩, hclass, hincomp1, hincomp2, hnomgu⟩

/-- Constant `a` (`0`) and binary constant `g` (`1`) for the constant-argument sharpness witness. -/
def constA : ConstId := 0
/-- Binary constant `g` (`1`) for `F(a) =?= g(a, a)`. -/
def constG : ConstId := 1

/-- Constant-argument non-pattern equation `F(a) =?= g(a, a)` (breaks bound-variable-only args). -/
def eqConstArg : Eqs :=
  [(.mvar 0 [PTerm.const constA], PTerm.appConst constG [PTerm.const constA, PTerm.const constA])]

/-- Arity map for `eqConstArg`: `F` (`0`) has arity `1`. -/
def arConstArg : MVarId → Nat
  | 0 => 1
  | _ => 0

/-- Four closed ground unifiers of `F(a) =?= g(a, a)`:
`λu. g(u, u)`, `λu. g(u, a)`, `λu. g(a, u)`, `λu. g(a, a)`. -/
def thetaConstTerm (b₁ b₂ : Bool) : PTerm :=
  .lam (PTerm.appConst constG
    [if b₁ then PTerm.bvar 0 else PTerm.const constA,
     if b₂ then PTerm.bvar 0 else PTerm.const constA])

/-- Substitution `[F ↦ thetaConstTerm b₁ b₂]` for `F(a) =?= g(a, a)`. -/
def thetaConst (b₁ b₂ : Bool) : PSubst :=
  singleSubst 0 (thetaConstTerm b₁ b₂)

/-- `eqConstArg` violates Miller's pattern condition (argument `const a` is not a bound variable). -/
theorem eqConstArg_not_pattern : ¬ IsPatternEqs eqConstArg := by
  intro hp
  have h1 := (hp _ List.mem_cons_self).1
  simp only [IsPattern] at h1
  rcases h1 with ⟨xs, hxs, _⟩
  cases xs with
  | nil => simp at hxs
  | cons x xs =>
    simp only [List.map_cons, List.cons.injEq, PTerm.const, PTerm.bvar] at hxs
    cases hxs.1

/-- **Sharpness (b) — Constant-Argument Non-Pattern (`F(a) =?= g(a, a)`) Breaks Unitary MGU:**
1. `eqConstArg` is NOT a pattern (`¬ IsPatternEqs eqConstArg`).
2. All 4 substitutions `thetaConst b₁ b₂` (`b₁, b₂ ∈ {false, true}`) are valid unifiers.
3. Every valid unifier `σ` of `eqConstArg` must map `F` to one of those exact 4 ground terms.
4. All 4 unifiers are pairwise incomparable (`(b₁, b₂) ≠ (c₁, c₂) → ¬ ∃ δ, δ ∘ θ_{b} = θ_{c}`),
   and **NO single valid unifier `σ` can subsume any two distinct unifiers among the 4**! -/
theorem sharpness_const_arg_no_mgu :
    ¬ IsPatternEqs eqConstArg ∧
    (∀ b₁ b₂ : Bool, ValidSubst arConstArg arConstArg (thetaConst b₁ b₂) ∧
      IsUnifier (thetaConst b₁ b₂) eqConstArg) ∧
    (∀ arOut σ, ValidSubst arConstArg arOut σ → IsUnifier σ eqConstArg →
      ∃ b₁ b₂ : Bool, applyVar σ arConstArg 0 = thetaConstTerm b₁ b₂) ∧
    (∀ b₁ b₂ c₁ c₂ : Bool, (b₁, b₂) ≠ (c₁, c₂) →
      ¬ ∃ δ : PSubst,
        applyVar (compSubst δ (thetaConst b₁ b₂)) arConstArg 0 =
        applyVar (thetaConst c₁ c₂) arConstArg 0) ∧
    (¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
      ValidSubst arConstArg arOut σ ∧ IsUnifier σ eqConstArg ∧
      ∀ b₁ b₂ : Bool, ∃ δ : PSubst,
        applyVar (compSubst δ σ) arConstArg 0 = applyVar (thetaConst b₁ b₂) arConstArg 0) := by
  have hall_valid : ∀ b₁ b₂ : Bool, ValidSubst arConstArg arConstArg (thetaConst b₁ b₂) ∧
      IsUnifier (thetaConst b₁ b₂) eqConstArg := by
    intro b₁ b₂
    constructor
    · refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
      simp only [thetaConst, lookupSubst_single] at hlook
      split_ifs at hlook with hK
      · injection hlook with hEq; subst hEq; rw [hK]
        cases b₁ <;> cases b₂ <;>
          exact ⟨by simp [thetaConstTerm, PTerm.appConst, PTerm.bvar, PTerm.const, ClosedAt,
                          ClosedAt.ClosedAtList],
                 by decide,
                 by simp [thetaConstTerm, PTerm.appConst, PTerm.bvar, PTerm.const, HasArity,
                          HasArity.HasArityList],
                 by simp [thetaConstTerm, leadingLams, arConstArg]⟩
    · intro p hp
      simp only [eqConstArg, List.mem_singleton] at hp; subst hp
      cases b₁ <;> cases b₂ <;> decide
  have hatom : ∀ s : PTerm, ClosedAt 1 s →
      substEnv 0 [PTerm.const constA] s = PTerm.const constA →
      s = PTerm.bvar 0 ∨ s = PTerm.const constA := by
    intro s hc hsub
    cases s with
    | lam _ => simp [substEnv, PTerm.const] at hsub
    | mvar _ _ => simp [substEnv, PTerm.const] at hsub
    | rigid hd args =>
      cases hd with
      | const c =>
        simp only [substEnv, substEnvList_eq_map, PTerm.const, PTerm.rigid.injEq,
          Head.const.injEq, List.map_eq_nil_iff] at hsub
        rcases hsub with ⟨rfl, rfl⟩
        exact Or.inr rfl
      | bvar i =>
        simp only [ClosedAt] at hc
        dsimp only [BVarId] at i hc
        have hi : i = 0 := by omega
        subst hi
        cases args with
        | nil => exact Or.inl rfl
        | cons a as =>
          simp [substEnv, substEnvList_eq_map, shift, applyHead, PTerm.const] at hsub
  have hclass : ∀ arOut σ, ValidSubst arConstArg arOut σ → IsUnifier σ eqConstArg →
      ∃ b₁ b₂ : Bool, applyVar σ arConstArg 0 = thetaConstTerm b₁ b₂ := by
    intro arOut σ hσ hunif
    have hEq := hunif _ List.mem_cons_self
    dsimp only [eqConstArg] at hEq
    simp only [psubst, psubst.psubstList, PTerm.appConst, psubst_const] at hEq
    cases hlook : lookupSubst σ 0 with
    | none =>
      rw [hlook] at hEq; cases hEq
    | some u =>
      rw [hlook] at hEq
      dsimp only at hEq
      obtain ⟨hcu, _, _, hlam⟩ := hσ.bound_ok 0 u hlook
      have hlam1 : 1 ≤ leadingLams u := by simpa [arConstArg] using hlam
      obtain ⟨body, rfl, _⟩ := exists_lams_of_le_leadingLams hlam1
      have happ1 : applySpine (PTerm.lams 1 body) [PTerm.const constA] =
          substEnv 0 [PTerm.const constA] body := by
        simpa using applySpine_lams body [PTerm.const constA]
      rw [happ1] at hEq
      rw [closedAt_lams, Nat.zero_add] at hcu
      cases body with
      | lam _ => simp [substEnv] at hEq
      | mvar _ _ => simp [substEnv] at hEq
      | rigid hd args =>
        cases hd with
        | bvar i =>
          simp only [ClosedAt] at hcu
          dsimp only [BVarId] at i hcu
          have hi : i = 0 := by omega
          subst hi
          simp only [substEnv, substEnvList_eq_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
            List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero,
            shift_const, applyHead_const, PTerm.rigid.injEq, Head.const.injEq] at hEq
          exact absurd hEq.1 (by decide)
        | const c =>
          simp only [substEnv, substEnvList_eq_map, PTerm.rigid.injEq, Head.const.injEq] at hEq
          rcases hEq with ⟨rfl, hargs⟩
          cases args with
          | nil => simp at hargs
          | cons t₁ rest1 =>
            cases rest1 with
            | nil => simp at hargs
            | cons t₂ rest2 =>
              cases rest2 with
              | cons _ _ => simp at hargs
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
                simp only [ClosedAt, ClosedAt.ClosedAtList] at hcu
                rcases hatom t₁ hcu.1 hargs.1 with rfl | rfl <;>
                rcases hatom t₂ hcu.2.1 hargs.2 with rfl | rfl
                · exact ⟨true, true, by
                    simp [applyVar, hlook, PTerm.lams, thetaConstTerm, PTerm.appConst]⟩
                · exact ⟨true, false, by
                    simp [applyVar, hlook, PTerm.lams, thetaConstTerm, PTerm.appConst]⟩
                · exact ⟨false, true, by
                    simp [applyVar, hlook, PTerm.lams, thetaConstTerm, PTerm.appConst]⟩
                · exact ⟨false, false, by
                    simp [applyVar, hlook, PTerm.lams, thetaConstTerm, PTerm.appConst]⟩
  have hpsubst_ground : ∀ (δ : PSubst) (b₁ b₂ : Bool),
      psubst δ (thetaConstTerm b₁ b₂) = thetaConstTerm b₁ b₂ := by
    intro δ b₁ b₂
    cases b₁ <;> cases b₂ <;> rfl
  have hincomp : ∀ b₁ b₂ c₁ c₂ : Bool, (b₁, b₂) ≠ (c₁, c₂) →
      ¬ ∃ δ : PSubst,
        applyVar (compSubst δ (thetaConst b₁ b₂)) arConstArg 0 =
        applyVar (thetaConst c₁ c₂) arConstArg 0 := by
    rintro b₁ b₂ c₁ c₂ hne ⟨δ, hδ⟩
    simp only [applyVar, lookupSubst_comp, thetaConst, lookupSubst_single, ↓reduceIte,
      hpsubst_ground] at hδ
    apply hne
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> first | rfl | cases hδ
  have hnomgu : ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
      ValidSubst arConstArg arOut σ ∧ IsUnifier σ eqConstArg ∧
      ∀ b₁ b₂ : Bool, ∃ δ : PSubst,
        applyVar (compSubst δ σ) arConstArg 0 = applyVar (thetaConst b₁ b₂) arConstArg 0 := by
    rintro ⟨arOut, σ, hσ, hu, hgen⟩
    obtain ⟨b₁, b₂, hσb⟩ := hclass arOut σ hσ hu
    cases hlook : lookupSubst σ 0 with
    | none =>
      simp only [applyVar, hlook, arConstArg, PTerm.lams, thetaConstTerm] at hσb
      cases hσb
    | some u =>
      simp only [applyVar, hlook] at hσb
      subst hσb
      obtain ⟨δ, hδ⟩ := hgen (!b₁) b₂
      simp only [applyVar, lookupSubst_comp, hlook, hpsubst_ground, thetaConst,
        lookupSubst_single, ↓reduceIte] at hδ
      cases b₁ <;> cases b₂ <;> cases hδ
  exact ⟨eqConstArg_not_pattern, hall_valid, hclass, hincomp, hnomgu⟩

/-! ### Sharpness (c) — Scope-Escape Impossibility & Kernel-Checked `unifyPattern` Traces -/

/-- Scope-escape pattern equation `λx. F() =?= λx. x` (valid `L_λ` pattern with ZERO unifiers). -/
def eqScopeEscape : Eqs :=
  [(.lam (.mvar 0 []), .lam (PTerm.bvar 0))]

/-- Arity map for `eqScopeEscape`: `F` (`0`) has arity `0`. -/
def arScopeEscape : MVarId → Nat := fun _ => 0

/-- Kernel `rfl` witness that `unifyPatternFuel` rejects `λx. F() =?= λx. x`. -/
theorem trace_scope_escape_fuel :
    unifyPatternFuel 10 (freshStart eqScopeEscape) eqScopeEscape = .fail := rfl

/-- **Sharpness (c) — Scope-Escape Failure (`λx. F() =?= λx. x`):**
Valid `L_λ` pattern equation cleanly rejected by `unifyPattern` (`none`) with ZERO valid unifiers. -/
theorem sharpness_scope_escape_unsolvable :
    IsPatternEqs eqScopeEscape ∧
    unifyPattern eqScopeEscape = none ∧
    ¬ ∃ (arOut : MVarId → Nat) (θ : PSubst),
      ValidSubst arScopeEscape arOut θ ∧ IsUnifier θ eqScopeEscape := by
  have hp : IsPatternEqs eqScopeEscape := by
    intro p h; simp only [eqScopeEscape, List.mem_singleton] at h; subst h
    exact ⟨⟨[], rfl, List.nodup_nil⟩, isPattern_bvar 0⟩
  have ha : HasArityEqs arScopeEscape eqScopeEscape := by
    intro p h; simp only [eqScopeEscape, List.mem_singleton] at h; subst h
    exact ⟨⟨rfl, trivial⟩, hasArity_bvar _ 0⟩
  have hnone : unifyPattern eqScopeEscape = none :=
    (unifyPatternFuel_agrees 10 ha hp (allMVarsLtEqs_freshStart eqScopeEscape)).2
      trace_scope_escape_fuel
  exact ⟨hp, hnone, (unifyPattern_none_iff_no_unifier ha hp).mp hnone⟩

/-- Concrete trace 1: `λx y. F(x, y) =?= λx y. g(y, x)` solves to `F ↦ λx y. g(y, x)`. -/
def eqSwapArgs : Eqs :=
  [(.lam (.lam (.mvar 0 [PTerm.bvar 1, PTerm.bvar 0])),
    .lam (.lam (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1])))]

/-- Kernel `rfl` trace for `λx y. F(x, y) =?= λx y. g(y, x)`. -/
theorem trace_swap_args_fuel :
    unifyPatternFuel 10 (freshStart eqSwapArgs) eqSwapArgs =
      .ok [(0, PTerm.lams 2 (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1]))] := rfl

/-- Total `unifyPattern` witness for `λx y. F(x, y) =?= λx y. g(y, x)`. -/
theorem trace_swap_args :
    unifyPattern eqSwapArgs =
      some [(0, PTerm.lams 2 (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1]))] := by
  have ha : HasArityEqs (fun _ => 2) eqSwapArgs := by
    intro p h; simp only [eqSwapArgs, List.mem_singleton] at h; subst h
    simp [HasArity, HasArity.HasArityList, PTerm.bvar, PTerm.appConst]
  have hp : IsPatternEqs eqSwapArgs := (isPatternEqsB_eq_true_iff eqSwapArgs).mp rfl
  exact (unifyPatternFuel_agrees 10 ha hp (allMVarsLtEqs_freshStart eqSwapArgs)).1 _
    trace_swap_args_fuel

/-- Concrete trace 2 (Flex–Flex Same Head): `λx y z. F(x, y) =?= λx y z. F(x, z)`. -/
def eqFlexSameTrace : Eqs :=
  [(.lam (.lam (.lam (.mvar 0 [PTerm.bvar 2, PTerm.bvar 1]))),
    .lam (.lam (.lam (.mvar 0 [PTerm.bvar 2, PTerm.bvar 0]))))]

/-- Kernel `rfl` trace for flex–flex same-head intersection (`F ↦ λu v. H₁(u)`). -/
theorem trace_flex_same_fuel :
    unifyPatternFuel 10 (freshStart eqFlexSameTrace) eqFlexSameTrace =
      .ok [(0, PTerm.lams 2 (.mvar 1 [PTerm.bvar 1]))] := rfl

/-- Total `unifyPattern` witness for flex–flex same-head intersection. -/
theorem trace_flex_same :
    unifyPattern eqFlexSameTrace =
      some [(0, PTerm.lams 2 (.mvar 1 [PTerm.bvar 1]))] := by
  have ha : HasArityEqs (fun _ => 2) eqFlexSameTrace := by
    intro p h; simp only [eqFlexSameTrace, List.mem_singleton] at h; subst h
    simp [HasArity, HasArity.HasArityList, PTerm.bvar]
  have hp : IsPatternEqs eqFlexSameTrace := (isPatternEqsB_eq_true_iff eqFlexSameTrace).mp rfl
  exact (unifyPatternFuel_agrees 10 ha hp (allMVarsLtEqs_freshStart eqFlexSameTrace)).1 _
    trace_flex_same_fuel

/-- Concrete trace 3 (Flex–Flex Distinct Heads): `λx y z. F(x, y) =?= λx y z. G(y, z)`. -/
def eqFlexDiffTrace : Eqs :=
  [(.lam (.lam (.lam (.mvar 0 [PTerm.bvar 2, PTerm.bvar 1]))),
    .lam (.lam (.lam (.mvar 1 [PTerm.bvar 1, PTerm.bvar 0]))))]

/-- Kernel `rfl` trace for flex–flex distinct-head intersection (`F ↦ λu v. H₂(v), G ↦ λu v. H₂(u)`). -/
theorem trace_flex_diff_fuel :
    unifyPatternFuel 10 (freshStart eqFlexDiffTrace) eqFlexDiffTrace =
      .ok [(0, PTerm.lams 2 (.mvar 2 [PTerm.bvar 0])),
           (1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1]))] := rfl

/-- Total `unifyPattern` witness for flex–flex distinct-head intersection. -/
theorem trace_flex_diff :
    unifyPattern eqFlexDiffTrace =
      some [(0, PTerm.lams 2 (.mvar 2 [PTerm.bvar 0])),
            (1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1]))] := by
  have ha : HasArityEqs (fun _ => 2) eqFlexDiffTrace := by
    intro p h; simp only [eqFlexDiffTrace, List.mem_singleton] at h; subst h
    simp [HasArity, HasArity.HasArityList, PTerm.bvar]
  have hp : IsPatternEqs eqFlexDiffTrace := (isPatternEqsB_eq_true_iff eqFlexDiffTrace).mp rfl
  exact (unifyPatternFuel_agrees 10 ha hp (allMVarsLtEqs_freshStart eqFlexDiffTrace)).1 _
    trace_flex_diff_fuel

/-- Concrete trace 4 (Flex–Rigid Pruning): `λx y. F(x) =?= λx y. g(G(x, y), x)`. -/
def eqPruneTrace : Eqs :=
  [(.lam (.lam (.mvar 0 [PTerm.bvar 1])),
    .lam (.lam (PTerm.appConst 1 [.mvar 1 [PTerm.bvar 1, PTerm.bvar 0], PTerm.bvar 1])))]

/-- Kernel `rfl` trace for flex–rigid pruning (`G ↦ λu v. H₂(u), F ↦ λu. g(H₂(u), u)`). -/
theorem trace_prune_fuel :
    unifyPatternFuel 10 (freshStart eqPruneTrace) eqPruneTrace =
      .ok [(1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1])),
           (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 2 [PTerm.bvar 0], PTerm.bvar 0]))] := rfl

/-- Total `unifyPattern` witness for flex–rigid pruning. -/
theorem trace_prune :
    unifyPattern eqPruneTrace =
      some [(1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1])),
            (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 2 [PTerm.bvar 0], PTerm.bvar 0]))] := by
  have ha : HasArityEqs (fun v => if v = 0 then 1 else 2) eqPruneTrace := by
    intro p h; simp only [eqPruneTrace, List.mem_singleton] at h; subst h
    simp [HasArity, HasArity.HasArityList, PTerm.bvar, PTerm.appConst]
  have hp : IsPatternEqs eqPruneTrace := (isPatternEqsB_eq_true_iff eqPruneTrace).mp rfl
  exact (unifyPatternFuel_agrees 10 ha hp (allMVarsLtEqs_freshStart eqPruneTrace)).1 _
    trace_prune_fuel

/-- Concrete trace 5 (Multi-Occurrence Iterative Pruning):
`λx y. F(x) =?= λx y. g(G(x, y), G(y, x))` prunes BOTH arguments of `G` across two steps. -/
def eqPruneMultiTrace : Eqs :=
  [(.lam (.lam (.mvar 0 [PTerm.bvar 1])),
    .lam (.lam (PTerm.appConst 1 [.mvar 1 [PTerm.bvar 1, PTerm.bvar 0],
                                  .mvar 1 [PTerm.bvar 0, PTerm.bvar 1]])))]

/-- Kernel `rfl` trace confirming multi-occurrence pruning reduces `G ↦ λu v. H₃()` and
`F ↦ λu. g(H₃(), H₃())`. -/
theorem trace_prune_multi_fuel :
    unifyPatternFuel 15 (freshStart eqPruneMultiTrace) eqPruneMultiTrace =
      .ok [(1, PTerm.lams 2 (.mvar 3 [])),
           (2, PTerm.lams 1 (.mvar 3 [])),
           (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 3 [], .mvar 3 []]))] := rfl

/-- Total `unifyPattern` witness for multi-occurrence iterative pruning. -/
theorem trace_prune_multi :
    unifyPattern eqPruneMultiTrace =
      some [(1, PTerm.lams 2 (.mvar 3 [])),
            (2, PTerm.lams 1 (.mvar 3 [])),
            (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 3 [], .mvar 3 []]))] := by
  have ha : HasArityEqs (fun v => if v = 0 then 1 else 2) eqPruneMultiTrace := by
    intro p h; simp only [eqPruneMultiTrace, List.mem_singleton] at h; subst h
    simp [HasArity, HasArity.HasArityList, PTerm.bvar, PTerm.appConst]
  have hp : IsPatternEqs eqPruneMultiTrace := (isPatternEqsB_eq_true_iff eqPruneMultiTrace).mp rfl
  exact (unifyPatternFuel_agrees 15 ha hp (allMVarsLtEqs_freshStart eqPruneMultiTrace)).1 _
    trace_prune_multi_fuel

/-- **Flagship Theorem 2 — Sharpness at Miller's `L_λ` Pattern Boundary:**
Unites all three boundary witnesses:
- (a) repeated bound variable `λx. F(x, x) =?= λx. x` breaks `Nodup` and has no single MGU;
- (b) constant argument `F(a) =?= g(a, a)` breaks bound-variable-only args and has 4 pairwise
  incomparable unifiers with no single MGU;
- (c) scope-escape `λx. F() =?= λx. x` has zero unifiers (`unifyPattern = none`), alongside
  all five concrete `rfl`-certified MGU traces. -/
theorem miller91_pattern_boundary_sharpness :
    (¬ IsPatternEqs eqRepeat ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arRepeat arOut σ ∧ IsUnifier σ eqRepeat ∧
        (∃ δ₁, applyVar (compSubst δ₁ σ) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
        (∃ δ₂, applyVar (compSubst δ₂ σ) arRepeat 0 = applyVar thetaProj2 arRepeat 0)) ∧
    (¬ IsPatternEqs eqConstArg ∧
      (∀ b₁ b₂ c₁ c₂ : Bool, (b₁, b₂) ≠ (c₁, c₂) →
        ¬ ∃ δ : PSubst,
          applyVar (compSubst δ (thetaConst b₁ b₂)) arConstArg 0 =
          applyVar (thetaConst c₁ c₂) arConstArg 0) ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arConstArg arOut σ ∧ IsUnifier σ eqConstArg ∧
        ∀ b₁ b₂ : Bool, ∃ δ : PSubst,
          applyVar (compSubst δ σ) arConstArg 0 = applyVar (thetaConst b₁ b₂) arConstArg 0) ∧
    (unifyPattern eqScopeEscape = none ∧
      (¬ ∃ (arOut : MVarId → Nat) (θ : PSubst),
        ValidSubst arScopeEscape arOut θ ∧ IsUnifier θ eqScopeEscape) ∧
      unifyPattern eqSwapArgs =
        some [(0, PTerm.lams 2 (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1]))] ∧
      unifyPattern eqFlexSameTrace =
        some [(0, PTerm.lams 2 (.mvar 1 [PTerm.bvar 1]))] ∧
      unifyPattern eqFlexDiffTrace =
        some [(0, PTerm.lams 2 (.mvar 2 [PTerm.bvar 0])),
              (1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1]))] ∧
      unifyPattern eqPruneTrace =
        some [(1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1])),
              (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 2 [PTerm.bvar 0], PTerm.bvar 0]))] ∧
      unifyPattern eqPruneMultiTrace =
        some [(1, PTerm.lams 2 (.mvar 3 [])),
              (2, PTerm.lams 1 (.mvar 3 [])),
              (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 3 [], .mvar 3 []]))]) :=
  ⟨⟨sharpness_repeated_var_no_mgu.1, sharpness_repeated_var_no_mgu.2.2.2.2.2.2⟩,
   ⟨sharpness_const_arg_no_mgu.1, sharpness_const_arg_no_mgu.2.2.2.1,
    sharpness_const_arg_no_mgu.2.2.2.2⟩,
   ⟨sharpness_scope_escape_unsolvable.2.1, sharpness_scope_escape_unsolvable.2.2,
    trace_swap_args, trace_flex_same, trace_flex_diff, trace_prune, trace_prune_multi⟩⟩

end PNP.Miller91DecidableMGUAndSharpnessTheorem

