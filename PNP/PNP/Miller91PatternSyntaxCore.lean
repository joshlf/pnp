/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card

/-!
# Miller (1991) Higher-Order Pattern Syntax, Substitutions & Abstraction Core

This module formalizes the syntax, pattern predicate, hereditary pattern substitution,
composition laws, and bound-variable abstraction/inversion lemmas for Dale Miller's higher-order
pattern fragment `L_λ`:

- **Dale Miller**, *"A Logic Programming Language with Lambda-Abstraction, Function Variables,
  and Simple Unification"*, *Journal of Logic and Computation* **1**(4):497–536 (July 1991),
  `doi:10.1093/logcom/1.4.497`.

## Architecture & Key Results

1. **Spine `β`-Normal Forms (`Head`, `PTerm`):**
   - De Bruijn indexed terms with `λ`-abstractions (`PTerm.lam`), rigid spine applications
     (`PTerm.rigid hd args` for bound variables and constants), and meta-variable applications
     (`PTerm.mvar id args`), with computable `DecidableEq PTerm`.
   - Exact pattern predicate `IsPattern` requiring every meta-variable `mvar F args` to be
     applied strictly to a list of distinct bound variables (`args = xs.map PTerm.bvar ∧
     xs.Nodup`), with computable decidability (`isPatternB`, `instDecidableIsPattern`).
2. **Closure, Scope, Arity, and Meta-Variable Tracking:**
   - Bound-variable closure (`ClosedAt`), scope confinement (`FreeBVarsIn`), free meta-variables
     (`fmv`, `AllMVarsLt`), arity consistency (`HasArity`), and structural size (`termSize`).
3. **Hereditary Pattern Substitution (`substEnv`, `applySpine`, `psubst`, `compSubst`):**
   - Simultaneous parameter instantiation `substEnv` and finite substitution maps
     `PSubst := List (MVarId × PTerm)` with composition `compSubst`.
   - **Closure of Patterns Under Pattern Substitution (`isPattern_psubst`):** Applying a valid
     pattern substitution to a pattern yields a pattern (via injectivity of distinct bound-variable
     renamings).
   - **Substitution Composition (`psubst_comp`):** `psubst δ (psubst σ t) = psubst (compSubst δ σ) t`
     for all valid pattern substitutions `σ, δ` and patterns `t`.
4. **Computable Bound-Variable Abstraction (`abstractOver`):**
   - Exact forward round-trip (`abstractOver_spec`), backward uniqueness on distinct spines
     (`abstractOver_substEnv_unique`), and exact characterization of success via `FreeBVarsIn`
     (`exists_abstractOver_of_freeBVarsIn`).

## Prior Art & Credit

Higher-order pattern unification (`L_λ`) was introduced by Dale Miller (1991 JLC, 1992).
Functional presentations and mechanizations include Tobias Nipkow (LICS 1993, and Isabelle's
`Pattern` module), Zhenyu Qian (1996 linear-time pattern unification), and Andreas Abel &
Brigitte Pientka (2011). This Lean 4 development provides a self-contained, executable spine
normal-form formalization integrated with this repository's computability and logic library.
-/

namespace PNP.Miller91PatternSyntaxCore

/-- Identifier for existential meta-variables (`F, G, H, ...`). -/
abbrev MVarId := Nat

/-- Identifier for rigid signature constants (`a, c, g, ...`). -/
abbrev ConstId := Nat

/-- De Bruijn index for `λ`-bound variables (`0` is innermost). -/
abbrev BVarId := Nat

/-- Rigid spine head: either a de Bruijn bound variable or a signature constant. -/
inductive Head : Type
  | bvar (idx : BVarId)
  | const (id : ConstId)
  deriving DecidableEq, Repr

/-- Spine `β`-normal form terms for Miller's `L_λ` higher-order pattern calculus and its
non-pattern extensions (used to prove sharpness at the pattern boundary). -/
inductive PTerm : Type
  | lam (body : PTerm)
  | rigid (hd : Head) (args : List PTerm)
  | mvar (id : MVarId) (args : List PTerm)
  deriving Repr

/-- Structural decidable equality for `PTerm` and `List PTerm`. -/
def decEqPTerm : (a b : PTerm) → Decidable (a = b)
  | .lam b₁, .lam b₂ =>
    match decEqPTerm b₁ b₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; injection heq with h1; exact h h1)
  | .rigid hd₁ args₁, .rigid hd₂ args₂ =>
    match decEq hd₁ hd₂, decEqPTermList args₁ args₂ with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro heq; injection heq with h _; exact h1 h)
    | _, isFalse h2 => isFalse (by intro heq; injection heq with _ h; exact h2 h)
  | .mvar id₁ args₁, .mvar id₂ args₂ =>
    match decEq id₁ id₂, decEqPTermList args₁ args₂ with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (by intro heq; injection heq with h _; exact h1 h)
    | _, isFalse h2 => isFalse (by intro heq; injection heq with _ h; exact h2 h)
  | .lam _, .rigid _ _ => isFalse (by intro h; cases h)
  | .lam _, .mvar _ _ => isFalse (by intro h; cases h)
  | .rigid _ _, .lam _ => isFalse (by intro h; cases h)
  | .rigid _ _, .mvar _ _ => isFalse (by intro h; cases h)
  | .mvar _ _, .lam _ => isFalse (by intro h; cases h)
  | .mvar _ _, .rigid _ _ => isFalse (by intro h; cases h)
where
  -- Structural decidable equality for `List PTerm`.
  decEqPTermList : (l₁ l₂ : List PTerm) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (by intro h; cases h)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | a :: as, b :: bs =>
      match decEqPTerm a b, decEqPTermList as bs with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro h; injection h with h' _; exact h1 h')
      | _, isFalse h2 => isFalse (by intro h; injection h with _ h'; exact h2 h')

/-- `DecidableEq` instance for `PTerm`. -/
instance instDecidableEqPTerm : DecidableEq PTerm := decEqPTerm

/-- Standalone bound variable term `bvar i` (rigid head with empty spine). -/
def PTerm.bvar (i : BVarId) : PTerm :=
  PTerm.rigid (Head.bvar i) []

/-- Standalone constant term `const c` (rigid head with empty spine). -/
def PTerm.const (c : ConstId) : PTerm :=
  PTerm.rigid (Head.const c) []

/-- Rigid constant application `c(t₁, ..., t_n)`. -/
def PTerm.appConst (c : ConstId) (args : List PTerm) : PTerm :=
  PTerm.rigid (Head.const c) args

/-- Rigid bound-variable application `x_i(t₁, ..., t_n)`. -/
def PTerm.appBVar (i : BVarId) (args : List PTerm) : PTerm :=
  PTerm.rigid (Head.bvar i) args

/-- Wrap `body` in `n` nested `λ`-abstractions. -/
def PTerm.lams : Nat → PTerm → PTerm
  | 0, body => body
  | n + 1, body => PTerm.lam (PTerm.lams n body)

/-- Peel up to `n` leading `λ`-abstractions, returning `(peeledCount, innerBody)`. -/
def peelLams : Nat → PTerm → Nat × PTerm
  | 0, t => (0, t)
  | n + 1, .lam body =>
    let (k, r) := peelLams n body
    (k + 1, r)
  | _ + 1, t => (0, t)

/-- Count the total number of leading `λ`-abstractions on a term. -/
def leadingLams : PTerm → Nat
  | .lam body => 1 + leadingLams body
  | _ => 0

/-- Peel `n` leading `λ`-abstractions from `lams n body` recovers `(n, body)`. -/
theorem peelLams_lams (n : Nat) (body : PTerm) :
    peelLams n (PTerm.lams n body) = (n, body) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [PTerm.lams, peelLams, ih]

/-- Leading `λ`-count of `lams n body` is `n + leadingLams body`. -/
theorem leadingLams_lams (n : Nat) (body : PTerm) :
    leadingLams (PTerm.lams n body) = n + leadingLams body := by
  induction n with
  | zero => simp [PTerm.lams]
  | succ n ih =>
    simp [PTerm.lams, leadingLams, ih]
    omega

/-- If `n ≤ leadingLams t`, then `t` decomposes as `lams n body` with `peelLams n t = (n, body)`. -/
theorem exists_lams_of_le_leadingLams {n : Nat} {t : PTerm} (h : n ≤ leadingLams t) :
    ∃ body : PTerm, t = PTerm.lams n body ∧ peelLams n t = (n, body) := by
  induction n generalizing t with
  | zero => exact ⟨t, rfl, rfl⟩
  | succ n ih =>
    cases t with
    | lam b =>
      simp only [leadingLams] at h
      obtain ⟨body, hb, hpeel⟩ := ih (t := b) (by omega)
      refine ⟨body, ?_, ?_⟩
      · simp [PTerm.lams, hb]
      · simp [peelLams, hpeel]
    | rigid _ _ => simp [leadingLams] at h
    | mvar _ _ => simp [leadingLams] at h

/-- Structural node count of a `PTerm`, used for termination and occurs-check impossibility. -/
def termSize : PTerm → Nat
  | .lam body => 1 + termSize body
  | .rigid _ args => 1 + termSizeList args
  | .mvar _ args => 1 + termSizeList args
where
  -- Sum of `termSize` across a spine argument list.
  termSizeList : List PTerm → Nat
    | [] => 0
    | a :: as => termSize a + termSizeList as

/-- Every `PTerm` has strictly positive `termSize`. -/
theorem termSize_pos (t : PTerm) : 0 < termSize t := by
  cases t <;> simp [termSize] <;> omega

/-- `termSize` of `lams n body` is `n + termSize body`. -/
theorem termSize_lams (n : Nat) (body : PTerm) :
    termSize (PTerm.lams n body) = n + termSize body := by
  induction n with
  | zero => simp [PTerm.lams]
  | succ n ih =>
    simp [PTerm.lams, termSize, ih]
    omega

/-- Every member of an argument list has `termSize` at most `termSizeList args`. -/
theorem termSize_le_termSizeList {a : PTerm} {args : List PTerm} (h : a ∈ args) :
    termSize a ≤ termSize.termSizeList args := by
  induction args with
  | nil => cases h
  | cons b bs ih =>
    simp only [termSize.termSizeList]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Every argument of a rigid application has strictly smaller `termSize` than the application. -/
theorem termSize_lt_rigid {hd : Head} {a : PTerm} {args : List PTerm} (h : a ∈ args) :
    termSize a < termSize (.rigid hd args) := by
  have := termSize_le_termSizeList h
  simp [termSize]
  omega

/-- Extract a bound-variable index if `t` is a bare `PTerm.bvar i`. -/
def asBVar : PTerm → Option BVarId
  | .rigid (.bvar i) [] => some i
  | _ => none

/-- Extract a list of bound-variable indices if every argument is a bare `PTerm.bvar`. -/
def asBVarList : List PTerm → Option (List BVarId)
  | [] => some []
  | a :: as =>
    match asBVar a, asBVarList as with
    | some i, some is => some (i :: is)
    | _, _ => none

/-- `asBVar t = some i` iff `t = PTerm.bvar i`. -/
theorem asBVar_eq_some_iff (t : PTerm) (i : BVarId) :
    asBVar t = some i ↔ t = PTerm.bvar i := by
  cases t with
  | lam _ => simp [asBVar, PTerm.bvar]
  | rigid hd args =>
    cases hd with
    | bvar j =>
      cases args with
      | nil => simp [asBVar, PTerm.bvar]
      | cons _ _ => simp [asBVar, PTerm.bvar]
    | const _ => simp [asBVar, PTerm.bvar]
  | mvar _ _ => simp [asBVar, PTerm.bvar]

/-- `asBVarList args = some xs` iff `args = xs.map PTerm.bvar`. -/
theorem asBVarList_eq_some_iff (args : List PTerm) (xs : List BVarId) :
    asBVarList args = some xs ↔ args = xs.map PTerm.bvar := by
  induction args generalizing xs with
  | nil =>
    cases xs <;> simp [asBVarList]
  | cons a as ih =>
    constructor
    · intro h
      simp only [asBVarList] at h
      cases h1 : asBVar a with
      | none => simp [h1] at h
      | some i =>
        cases h2 : asBVarList as with
        | none => simp [h1, h2] at h
        | some is =>
          simp [h1, h2] at h
          subst h
          rw [(asBVar_eq_some_iff a i).mp h1, (ih is).mp h2]
          rfl
    · intro h
      cases xs with
      | nil => cases h
      | cons i is =>
        simp only [List.map_cons, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [asBVarList, asBVar, PTerm.bvar, (ih is).mpr rfl]

/-- `asBVarList (xs.map PTerm.bvar) = some xs`. -/
@[simp] theorem asBVarList_map_bvar (xs : List BVarId) :
    asBVarList (xs.map PTerm.bvar) = some xs :=
  (asBVarList_eq_some_iff _ xs).mpr rfl

/-- `PTerm.bvar` is injective. -/
theorem bvar_injective : Function.Injective PTerm.bvar := by
  intro i j h
  injection h with h1 _
  injection h1

/-- Computable Boolean duplicate-free checker for lists of `Nat`. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- `nodupB xs = true` iff `xs.Nodup`. -/
theorem nodupB_eq_true_iff (xs : List Nat) : nodupB xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [nodupB]
  | cons x xs ih =>
    simp [nodupB, List.nodup_cons, ih]

/-- **Miller's `L_λ` Higher-Order Pattern Predicate (`IsPattern`):**
Every meta-variable application `mvar F args` in `t` must have `args` consisting strictly of
distinct bound variables (`args = xs.map PTerm.bvar ∧ xs.Nodup`). -/
def IsPattern : PTerm → Prop
  | .lam body => IsPattern body
  | .rigid _ args => IsPatternList args
  | .mvar _ args => ∃ xs : List BVarId, args = xs.map PTerm.bvar ∧ xs.Nodup
where
  -- Helper pattern predicate over argument lists.
  IsPatternList : List PTerm → Prop
    | [] => True
    | a :: as => IsPattern a ∧ IsPatternList as

/-- `IsPatternList args` iff every argument `a ∈ args` satisfies `IsPattern a`. -/
@[simp] theorem isPatternList_iff {args : List PTerm} :
    IsPattern.IsPatternList args ↔ ∀ a ∈ args, IsPattern a := by
  induction args with
  | nil => simp [IsPattern.IsPatternList]
  | cons a as ih =>
    simp [IsPattern.IsPatternList, ih]

/-- Computable Boolean checker for `IsPattern`. -/
def isPatternB : PTerm → Bool
  | .lam body => isPatternB body
  | .rigid _ args => isPatternListB args
  | .mvar _ args =>
    match asBVarList args with
    | some xs => nodupB xs
    | none => false
where
  -- Helper Boolean pattern checker over argument lists.
  isPatternListB : List PTerm → Bool
    | [] => true
    | a :: as => isPatternB a && isPatternListB as

/-- Helper equivalence for `isPatternListB`. -/
private theorem isPatternListB_eq_true_iff (args : List PTerm)
    (ih : ∀ a ∈ args, isPatternB a = true ↔ IsPattern a) :
    isPatternB.isPatternListB args = true ↔ IsPattern.IsPatternList args := by
  induction args with
  | nil => simp [isPatternB.isPatternListB, IsPattern.IsPatternList]
  | cons a as ihas =>
    simp only [isPatternB.isPatternListB, IsPattern.IsPatternList, Bool.and_eq_true]
    rw [ih a (by simp), ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))]

/-- `isPatternB t = true` iff `IsPattern t`. -/
theorem isPatternB_eq_true_iff (t : PTerm) : isPatternB t = true ↔ IsPattern t := by
  match t with
  | .lam body =>
    exact isPatternB_eq_true_iff body
  | .rigid hd args =>
    exact isPatternListB_eq_true_iff args (fun a _ => isPatternB_eq_true_iff a)
  | .mvar id args =>
    simp only [isPatternB, IsPattern]
    cases h : asBVarList args with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro xs hxs _
      rw [hxs, asBVarList_map_bvar] at h
      cases h
    | some xs =>
      rw [nodupB_eq_true_iff]
      constructor
      · intro hnd
        exact ⟨xs, (asBVarList_eq_some_iff args xs).mp h, hnd⟩
      · rintro ⟨ys, hys, hnd⟩
        rw [hys, asBVarList_map_bvar] at h
        injection h with hEq
        rwa [← hEq]
termination_by sizeOf t

/-- Decidability of `IsPattern`. -/
instance instDecidableIsPattern (t : PTerm) : Decidable (IsPattern t) :=
  decidable_of_iff (isPatternB t = true) (isPatternB_eq_true_iff t)

/-- `IsPattern` commutes with `PTerm.lams`. -/
@[simp] theorem isPattern_lams (n : Nat) (body : PTerm) :
    IsPattern (PTerm.lams n body) ↔ IsPattern body := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PTerm.lams, IsPattern, ih]

/-- Every bare bound variable is a pattern. -/
@[simp] theorem isPattern_bvar (i : BVarId) : IsPattern (PTerm.bvar i) := by
  simp [PTerm.bvar, IsPattern, IsPattern.IsPatternList]

/-- Every bare constant is a pattern. -/
@[simp] theorem isPattern_const (c : ConstId) : IsPattern (PTerm.const c) := by
  simp [PTerm.const, IsPattern, IsPattern.IsPatternList]

/-- Bound-variable closure at binder depth `d`: every de Bruijn index occurring at depth `d`
is strictly less than `d`. -/
def ClosedAt (d : Nat) : PTerm → Prop
  | .lam body => ClosedAt (d + 1) body
  | .rigid (.bvar i) args => i < d ∧ ClosedAtList d args
  | .rigid (.const _) args => ClosedAtList d args
  | .mvar _ args => ClosedAtList d args
where
  -- Helper closure predicate over argument lists.
  ClosedAtList (d : Nat) : List PTerm → Prop
    | [] => True
    | a :: as => ClosedAt d a ∧ ClosedAtList d as

/-- `ClosedAtList d args` iff every `a ∈ args` satisfies `ClosedAt d a`. -/
@[simp] theorem closedAtList_iff {d : Nat} {args : List PTerm} :
    ClosedAt.ClosedAtList d args ↔ ∀ a ∈ args, ClosedAt d a := by
  induction args with
  | nil => simp [ClosedAt.ClosedAtList]
  | cons a as ih => simp [ClosedAt.ClosedAtList, ih]

/-- `ClosedAt` is monotone in the binder depth `d`. -/
theorem closedAt_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {t : PTerm} (hc : ClosedAt d₁ t) :
    ClosedAt d₂ t := by
  match t with
  | .lam body =>
    simp only [ClosedAt] at hc ⊢
    exact closedAt_mono (t := body) (by omega) hc
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc ⊢
    exact ⟨Nat.lt_of_lt_of_le hc.1 h, fun a ha => closedAt_mono (t := a) h (hc.2 a ha)⟩
  | .rigid (.const _) args =>
    simp only [ClosedAt, closedAtList_iff] at hc ⊢
    exact fun a ha => closedAt_mono (t := a) h (hc a ha)
  | .mvar _ args =>
    simp only [ClosedAt, closedAtList_iff] at hc ⊢
    exact fun a ha => closedAt_mono (t := a) h (hc a ha)
termination_by sizeOf t

/-- `ClosedAt d (lams n body)` iff `ClosedAt (d + n) body`. -/
theorem closedAt_lams (d n : Nat) (body : PTerm) :
    ClosedAt d (PTerm.lams n body) ↔ ClosedAt (d + n) body := by
  induction n generalizing d with
  | zero => simp [PTerm.lams]
  | succ n ih =>
    simp only [PTerm.lams, ClosedAt]
    rw [ih (d + 1)]
    have : d + 1 + n = d + (n + 1) := by omega
    rw [this]

/-- Scope confinement: every free bound variable occurring in `t` (at depth `d`, meaning index
`i ≥ d`) has `i - d ∈ xs`. -/
def FreeBVarsIn (d : Nat) (xs : List BVarId) : PTerm → Prop
  | .lam body => FreeBVarsIn (d + 1) xs body
  | .rigid (.bvar i) args => (i < d ∨ i - d ∈ xs) ∧ FreeBVarsInList d xs args
  | .rigid (.const _) args => FreeBVarsInList d xs args
  | .mvar _ args => FreeBVarsInList d xs args
where
  -- Helper scope-confinement predicate over argument lists.
  FreeBVarsInList (d : Nat) (xs : List BVarId) : List PTerm → Prop
    | [] => True
    | a :: as => FreeBVarsIn d xs a ∧ FreeBVarsInList d xs as

/-- `FreeBVarsInList d xs args` iff every `a ∈ args` satisfies `FreeBVarsIn d xs a`. -/
@[simp] theorem freeBVarsInList_iff {d : Nat} {xs : List BVarId} {args : List PTerm} :
    FreeBVarsIn.FreeBVarsInList d xs args ↔ ∀ a ∈ args, FreeBVarsIn d xs a := by
  induction args with
  | nil => simp [FreeBVarsIn.FreeBVarsInList]
  | cons a as ih => simp [FreeBVarsIn.FreeBVarsInList, ih]

/-- Monotonicity of `FreeBVarsIn` under subset inclusion of allowed bound variables. -/
theorem freeBVarsIn_subset {d : Nat} {xs ys : List BVarId} (hsub : ∀ x ∈ xs, x ∈ ys)
    {t : PTerm} (hf : FreeBVarsIn d xs t) : FreeBVarsIn d ys t := by
  match t with
  | .lam body =>
    simp only [FreeBVarsIn] at hf ⊢
    exact freeBVarsIn_subset (t := body) hsub hf
  | .rigid (.bvar i) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    refine ⟨?_, fun a ha => freeBVarsIn_subset (t := a) hsub (hf.2 a ha)⟩
    rcases hf.1 with hi | hmem
    · exact Or.inl hi
    · exact Or.inr (hsub _ hmem)
  | .rigid (.const _) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    exact fun a ha => freeBVarsIn_subset (t := a) hsub (hf a ha)
  | .mvar _ args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    exact fun a ha => freeBVarsIn_subset (t := a) hsub (hf a ha)
termination_by sizeOf t

/-- `ClosedAt d t` implies `FreeBVarsIn d xs t` for any `xs`. -/
theorem closedAt_imp_freeBVarsIn {d : Nat} {xs : List BVarId} {t : PTerm} (hc : ClosedAt d t) :
    FreeBVarsIn d xs t := by
  match t with
  | .lam body =>
    simp only [ClosedAt] at hc
    simp only [FreeBVarsIn]
    exact closedAt_imp_freeBVarsIn (t := body) hc
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    exact ⟨Or.inl hc.1, fun a ha => closedAt_imp_freeBVarsIn (t := a) (hc.2 a ha)⟩
  | .rigid (.const _) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    exact fun a ha => closedAt_imp_freeBVarsIn (t := a) (hc a ha)
  | .mvar _ args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    exact fun a ha => closedAt_imp_freeBVarsIn (t := a) (hc a ha)
termination_by sizeOf t

/-- List of free meta-variable identifiers occurring in `t` (with possible duplicates). -/
def fmv : PTerm → List MVarId
  | .lam body => fmv body
  | .rigid _ args => fmvList args
  | .mvar id args => id :: fmvList args
where
  -- Helper collecting meta-variables across an argument list.
  fmvList : List PTerm → List MVarId
    | [] => []
    | a :: as => fmv a ++ fmvList as

/-- Membership in `fmvList args` iff membership in `fmv a` for some `a ∈ args`. -/
theorem mem_fmvList_iff {F : MVarId} {args : List PTerm} :
    F ∈ fmv.fmvList args ↔ ∃ a ∈ args, F ∈ fmv a := by
  induction args with
  | nil => simp [fmv.fmvList]
  | cons a as ih =>
    simp only [fmv.fmvList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- `fmv` of `lams n body` equals `fmv body`. -/
@[simp] theorem fmv_lams (n : Nat) (body : PTerm) :
    fmv (PTerm.lams n body) = fmv body := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PTerm.lams, fmv, ih]

/-- `fmv` of a bare bound variable is empty. -/
@[simp] theorem fmv_bvar (i : BVarId) : fmv (PTerm.bvar i) = [] := rfl

/-- `fmv` of a bare constant is empty. -/
@[simp] theorem fmv_const (c : ConstId) : fmv (PTerm.const c) = [] := rfl

/-- `fmvList (xs.map PTerm.bvar)` is empty. -/
@[simp] theorem fmvList_map_bvar (xs : List BVarId) :
    fmv.fmvList (xs.map PTerm.bvar) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [fmv.fmvList, fmv_bvar, ih]

/-- Watermark predicate: every meta-variable occurring in `t` is strictly below `bound`. -/
def AllMVarsLt (bound : Nat) (t : PTerm) : Prop :=
  ∀ F ∈ fmv t, F < bound

/-- Monotonicity of `AllMVarsLt` in the watermark `bound`. -/
theorem allMVarsLt_mono {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {t : PTerm} (ha : AllMVarsLt b₁ t) :
    AllMVarsLt b₂ t :=
  fun F hF => Nat.lt_of_lt_of_le (ha F hF) h

/-- Arity consistency against an arity assignment `ar : MVarId → Nat`: every meta-variable
application `mvar F args` in `t` supplies exactly `ar F` arguments. -/
def HasArity (ar : MVarId → Nat) : PTerm → Prop
  | .lam body => HasArity ar body
  | .rigid _ args => HasArityList ar args
  | .mvar id args => args.length = ar id ∧ HasArityList ar args
where
  -- Helper arity predicate over argument lists.
  HasArityList (ar : MVarId → Nat) : List PTerm → Prop
    | [] => True
    | a :: as => HasArity ar a ∧ HasArityList ar as

/-- `HasArityList ar args` iff every `a ∈ args` satisfies `HasArity ar a`. -/
@[simp] theorem hasArityList_iff {ar : MVarId → Nat} {args : List PTerm} :
    HasArity.HasArityList ar args ↔ ∀ a ∈ args, HasArity ar a := by
  induction args with
  | nil => simp [HasArity.HasArityList]
  | cons a as ih => simp [HasArity.HasArityList, ih]

/-- `HasArity` commutes with `PTerm.lams`. -/
@[simp] theorem hasArity_lams (ar : MVarId → Nat) (n : Nat) (body : PTerm) :
    HasArity ar (PTerm.lams n body) ↔ HasArity ar body := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PTerm.lams, HasArity, ih]

/-- Every bare bound variable satisfies `HasArity ar`. -/
@[simp] theorem hasArity_bvar (ar : MVarId → Nat) (i : BVarId) :
    HasArity ar (PTerm.bvar i) := by
  simp [PTerm.bvar, HasArity, HasArity.HasArityList]

/-- Every bare constant satisfies `HasArity ar`. -/
@[simp] theorem hasArity_const (ar : MVarId → Nat) (c : ConstId) :
    HasArity ar (PTerm.const c) := by
  simp [PTerm.const, HasArity, HasArity.HasArityList]

/-- If two arity maps agree on all `F ∈ fmv t`, then `HasArity ar₁ t ↔ HasArity ar₂ t`. -/
theorem hasArity_congr {ar₁ ar₂ : MVarId → Nat} {t : PTerm}
    (h : ∀ F ∈ fmv t, ar₁ F = ar₂ F) :
    HasArity ar₁ t ↔ HasArity ar₂ t := by
  match t with
  | .lam body =>
    simp only [HasArity]
    exact hasArity_congr (t := body) h
  | .rigid _ args =>
    simp only [HasArity, hasArityList_iff]
    constructor
    · intro ha a hmem
      exact (hasArity_congr (t := a)
        (fun F hF => h F (mem_fmvList_iff.mpr ⟨a, hmem, hF⟩))).mp (ha a hmem)
    · intro ha a hmem
      exact (hasArity_congr (t := a)
        (fun F hF => h F (mem_fmvList_iff.mpr ⟨a, hmem, hF⟩))).mpr (ha a hmem)
  | .mvar mv args =>
    simp only [HasArity, hasArityList_iff]
    have hid : ar₁ mv = ar₂ mv := h mv (by simp [fmv])
    constructor
    · rintro ⟨hlen, ha⟩
      refine ⟨hlen.trans hid, fun a hmem => ?_⟩
      exact (hasArity_congr (t := a)
        (fun F hF => h F (List.mem_cons_of_mem mv (mem_fmvList_iff.mpr ⟨a, hmem, hF⟩)))).mp
        (ha a hmem)
    · rintro ⟨hlen, ha⟩
      refine ⟨hlen.trans hid.symm, fun a hmem => ?_⟩
      exact (hasArity_congr (t := a)
        (fun F hF => h F (List.mem_cons_of_mem mv (mem_fmvList_iff.mpr ⟨a, hmem, hF⟩)))).mpr
        (ha a hmem)
termination_by sizeOf t

/-- Shift all de Bruijn indices `≥ cutoff` up by `k`. -/
def shift (k : Nat) (cutoff : Nat) : PTerm → PTerm
  | .lam body => .lam (shift k (cutoff + 1) body)
  | .rigid (.bvar i) args =>
    .rigid (.bvar (if i < cutoff then i else i + k)) (shiftList k cutoff args)
  | .rigid (.const c) args =>
    .rigid (.const c) (shiftList k cutoff args)
  | .mvar id args =>
    .mvar id (shiftList k cutoff args)
where
  -- Helper shifting a list of spine arguments.
  shiftList (k cutoff : Nat) : List PTerm → List PTerm
    | [] => []
    | a :: as => shift k cutoff a :: shiftList k cutoff as

/-- `shiftList` equals `List.map (shift k cutoff)`. -/
theorem shiftList_eq_map (k cutoff : Nat) (args : List PTerm) :
    shift.shiftList k cutoff args = args.map (shift k cutoff) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [shift.shiftList, ih]

/-- Shifting a bare bound variable at cutoff `0` adds `k`. -/
@[simp] theorem shift_bvar_zero (k i : Nat) :
    shift k 0 (PTerm.bvar i) = PTerm.bvar (i + k) := by
  simp [PTerm.bvar, shift, shift.shiftList]

/-- Shifting a bare constant leaves it unchanged. -/
@[simp] theorem shift_const (k c : Nat) (id : ConstId) :
    shift k c (PTerm.const id) = PTerm.const id := by
  simp [PTerm.const, shift, shift.shiftList]

/-- Append spine arguments `extra` to a non-`lam` head term (identity when `extra = []`). -/
def applyHead (val : PTerm) (extra : List PTerm) : PTerm :=
  match extra with
  | [] => val
  | _ :: _ =>
    match val with
    | .rigid hd sp => .rigid hd (sp ++ extra)
    | .mvar id sp => .mvar id (sp ++ extra)
    | .lam body => .lam body

/-- `applyHead val [] = val`. -/
@[simp] theorem applyHead_nil (val : PTerm) : applyHead val [] = val := rfl

/-- Applying `applyHead` to a bare bound variable `bvar i` yields `rigid (bvar i) extra`. -/
@[simp] theorem applyHead_bvar (i : BVarId) (extra : List PTerm) :
    applyHead (PTerm.bvar i) extra = PTerm.rigid (Head.bvar i) extra := by
  cases extra <;> simp [applyHead, PTerm.bvar]

/-- Applying `applyHead` to a bare constant `const c` yields `rigid (const c) extra`. -/
@[simp] theorem applyHead_const (c : ConstId) (extra : List PTerm) :
    applyHead (PTerm.const c) extra = PTerm.rigid (Head.const c) extra := by
  cases extra <;> simp [applyHead, PTerm.const]

/-- Simultaneous parameter instantiation at binder depth `d`: replaces de Bruijn index
`d + j` (`j < env.length`) with `shift d 0 env[j]`, keeps local binders `< d`, and lowers
indices `≥ d + env.length` by `env.length`. -/
def substEnv (d : Nat) (env : List PTerm) : PTerm → PTerm
  | .lam body => .lam (substEnv (d + 1) env body)
  | .rigid (.const c) args => .rigid (.const c) (substEnvList d env args)
  | .mvar id args => .mvar id (substEnvList d env args)
  | .rigid (.bvar i) args =>
    let args' := substEnvList d env args
    if i < d then
      .rigid (.bvar i) args'
    else if h : i - d < env.length then
      applyHead (shift d 0 env[i - d]) args'
    else
      .rigid (.bvar (i - env.length)) args'
where
  -- Helper applying `substEnv` across an argument list.
  substEnvList (d : Nat) (env : List PTerm) : List PTerm → List PTerm
    | [] => []
    | a :: as => substEnv d env a :: substEnvList d env as

/-- `substEnvList` equals `List.map (substEnv d env)`. -/
theorem substEnvList_eq_map (d : Nat) (env : List PTerm) (args : List PTerm) :
    substEnv.substEnvList d env args = args.map (substEnv d env) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [substEnv.substEnvList, ih]

/-- Pure bound-variable renaming induced by `env = vs.map PTerm.bvar` at depth `d`. -/
def renBVar (d : Nat) (vs : List BVarId) (i : BVarId) : BVarId :=
  if i < d then i
  else if h : i - d < vs.length then vs[i - d] + d
  else i - vs.length

/-- Action of `substEnv` with a bound-variable environment on a rigid bound variable. -/
theorem substEnv_bvars_rigid_bvar (d : Nat) (vs : List BVarId) (i : BVarId) (args : List PTerm) :
    substEnv d (vs.map PTerm.bvar) (.rigid (.bvar i) args) =
      .rigid (.bvar (renBVar d vs i)) (args.map (substEnv d (vs.map PTerm.bvar))) := by
  dsimp only [BVarId] at i vs ⊢
  simp only [substEnv, substEnvList_eq_map, renBVar]
  by_cases h1 : i < d
  · simp [h1]
  · by_cases h2 : i - d < vs.length
    · simp [h1, h2, List.getElem_map, shift_bvar_zero, applyHead_bvar]
    · simp [h1, h2, List.length_map]

/-- Action of `substEnv` with a bound-variable environment on a bare `bvar i`. -/
theorem substEnv_bvars_bvar (d : Nat) (vs : List BVarId) (i : BVarId) :
    substEnv d (vs.map PTerm.bvar) (PTerm.bvar i) = PTerm.bvar (renBVar d vs i) := by
  simpa [PTerm.bvar] using substEnv_bvars_rigid_bvar d vs i []

/-- `renBVar d vs` is injective on indices `< d + vs.length` whenever `vs.Nodup`. -/
theorem renBVar_injOn {d : Nat} {vs : List BVarId} (hnd : vs.Nodup)
    {i j : BVarId} (hi : i < d + vs.length) (hj : j < d + vs.length)
    (heq : renBVar d vs i = renBVar d vs j) : i = j := by
  dsimp only [BVarId] at i j vs hnd hi hj heq ⊢
  simp only [renBVar] at heq
  by_cases hi1 : i < d <;> by_cases hj1 : j < d
  · simp [hi1, hj1] at heq; exact heq
  · have hj2 : j - d < vs.length := by omega
    simp [hi1, hj1, hj2] at heq; omega
  · have hi2 : i - d < vs.length := by omega
    simp [hi1, hj1, hi2] at heq; omega
  · have hi2 : i - d < vs.length := by omega
    have hj2 : j - d < vs.length := by omega
    simp [hi1, hj1, hi2, hj2] at heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega

/-- Mapping `renBVar d vs` over a duplicate-free list of indices `< d + vs.length` preserves
`Nodup` whenever `vs.Nodup`. -/
theorem nodup_map_renBVar {d : Nat} {vs ws : List BVarId}
    (hvs : vs.Nodup) (hws : ws.Nodup) (hbnd : ∀ w ∈ ws, w < d + vs.length) :
    (ws.map (renBVar d vs)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at hws
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hws.2 (fun u hu => hbnd u (List.mem_cons_of_mem w hu))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
    have hwu : u = w :=
      renBVar_injOn hvs (hbnd u (List.mem_cons_of_mem w hu)) (hbnd w (by simp)) heq
    exact hws.1 (hwu ▸ hu)

/-- `substEnv` with distinct bound variables preserves `IsPattern` on closed bodies. -/
theorem isPattern_substEnv_bvars {d : Nat} {vs : List BVarId} (hvs : vs.Nodup)
    {t : PTerm} (hc : ClosedAt (d + vs.length) t) (hp : IsPattern t) :
    IsPattern (substEnv d (vs.map PTerm.bvar) t) := by
  match t with
  | .lam body =>
    simp only [substEnv, IsPattern]
    have hc' : ClosedAt ((d + 1) + vs.length) body := by
      have : d + 1 + vs.length = d + vs.length + 1 := by omega
      rw [this]; exact hc
    exact isPattern_substEnv_bvars hvs hc' hp
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [substEnv, substEnvList_eq_map, IsPattern, isPatternList_iff]
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact isPattern_substEnv_bvars hvs (hc b hb) (hp b hb)
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [IsPattern, isPatternList_iff] at hp
    rw [substEnv_bvars_rigid_bvar]
    simp only [IsPattern, isPatternList_iff]
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact isPattern_substEnv_bvars hvs (hc.2 b hb) (hp b hb)
  | .mvar id args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, IsPattern]
    rcases hp with ⟨ws, rfl, hws⟩
    refine ⟨ws.map (renBVar d vs), ?_, ?_⟩
    · rw [List.map_map, List.map_map]
      congr 1; funext w; exact substEnv_bvars_bvar d vs w
    · refine nodup_map_renBVar hvs hws (fun w hw => ?_)
      have hcw : ClosedAt (d + vs.length) (PTerm.bvar w) := hc _ (List.mem_map_of_mem hw)
      exact hcw.1
termination_by sizeOf t

/-- `substEnv` with bound variables preserves `termSize` identically. -/
theorem termSize_substEnv_bvars (d : Nat) (vs : List BVarId) (t : PTerm) :
    termSize (substEnv d (vs.map PTerm.bvar) t) = termSize t := by
  match t with
  | .lam body =>
    simp only [substEnv, termSize]
    rw [termSize_substEnv_bvars (d + 1) vs body]
  | .rigid (.const c) args =>
    simp only [substEnv, substEnvList_eq_map, termSize]
    congr 1
    exact termSizeList_map d vs args (fun a _ => termSize_substEnv_bvars d vs a)
  | .rigid (.bvar i) args =>
    rw [substEnv_bvars_rigid_bvar]
    simp only [termSize]
    congr 1
    exact termSizeList_map d vs args (fun a _ => termSize_substEnv_bvars d vs a)
  | .mvar id args =>
    simp only [substEnv, substEnvList_eq_map, termSize]
    congr 1
    exact termSizeList_map d vs args (fun a _ => termSize_substEnv_bvars d vs a)
termination_by sizeOf t
where
  -- Helper for `termSizeList` under `List.map`.
  termSizeList_map (d : Nat) (vs : List BVarId) (args : List PTerm)
      (ih : ∀ a ∈ args, termSize (substEnv d (vs.map PTerm.bvar) a) = termSize a) :
      termSize.termSizeList (args.map (substEnv d (vs.map PTerm.bvar))) =
        termSize.termSizeList args := by
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons, termSize.termSizeList]
      rw [ih a (by simp), ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))]

/-- `substEnv` with bound variables preserves `fmv` identically. -/
theorem fmv_substEnv_bvars (d : Nat) (vs : List BVarId) (t : PTerm) :
    fmv (substEnv d (vs.map PTerm.bvar) t) = fmv t := by
  match t with
  | .lam body =>
    simp only [substEnv, fmv]
    exact fmv_substEnv_bvars (d + 1) vs body
  | .rigid (.const c) args =>
    simp only [substEnv, substEnvList_eq_map, fmv]
    exact fmvList_map d vs args (fun a _ => fmv_substEnv_bvars d vs a)
  | .rigid (.bvar i) args =>
    rw [substEnv_bvars_rigid_bvar]
    simp only [fmv]
    exact fmvList_map d vs args (fun a _ => fmv_substEnv_bvars d vs a)
  | .mvar id args =>
    simp only [substEnv, substEnvList_eq_map, fmv]
    congr 1
    exact fmvList_map d vs args (fun a _ => fmv_substEnv_bvars d vs a)
termination_by sizeOf t
where
  -- Helper for `fmvList` under `List.map`.
  fmvList_map (d : Nat) (vs : List BVarId) (args : List PTerm)
      (ih : ∀ a ∈ args, fmv (substEnv d (vs.map PTerm.bvar) a) = fmv a) :
      fmv.fmvList (args.map (substEnv d (vs.map PTerm.bvar))) = fmv.fmvList args := by
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons, fmv.fmvList]
      rw [ih a (by simp), ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))]

/-- `substEnv` with bound variables preserves `HasArity ar`. -/
theorem hasArity_substEnv_bvars (ar : MVarId → Nat) (d : Nat) (vs : List BVarId) {t : PTerm}
    (ha : HasArity ar t) : HasArity ar (substEnv d (vs.map PTerm.bvar) t) := by
  match t with
  | .lam body =>
    simp only [HasArity] at ha
    simp only [substEnv, HasArity]
    exact hasArity_substEnv_bvars ar (d + 1) vs (t := body) ha
  | .rigid (.const c) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [substEnv, substEnvList_eq_map, HasArity, hasArityList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hasArity_substEnv_bvars ar d vs (t := b) (ha b hb)
  | .rigid (.bvar i) args =>
    simp only [HasArity, hasArityList_iff] at ha
    rw [substEnv_bvars_rigid_bvar]
    simp only [HasArity, hasArityList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hasArity_substEnv_bvars ar d vs (t := b) (ha b hb)
  | .mvar mv args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [substEnv, substEnvList_eq_map, HasArity, hasArityList_iff, List.length_map]
    refine ⟨ha.1, fun a hmem => ?_⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hasArity_substEnv_bvars ar d vs (t := b) (ha.2 b hb)
termination_by sizeOf t

/-- `substEnv` with bound variables into a `ClosedAt (d + vs.length)` body confines all free
bound variables to `vs`. -/
theorem freeBVarsIn_substEnv_bvars {d : Nat} {vs : List BVarId} {t : PTerm}
    (hc : ClosedAt (d + vs.length) t) :
    FreeBVarsIn d vs (substEnv d (vs.map PTerm.bvar) t) := by
  match t with
  | .lam body =>
    simp only [substEnv, FreeBVarsIn]
    have hc' : ClosedAt ((d + 1) + vs.length) body := by
      have : d + 1 + vs.length = d + vs.length + 1 := by omega
      rw [this]; exact hc
    exact freeBVarsIn_substEnv_bvars hc'
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact freeBVarsIn_substEnv_bvars (hc b hb)
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar]
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    refine ⟨?_, fun a hmem => ?_⟩
    · dsimp only [BVarId] at i vs hc ⊢
      simp only [renBVar]
      by_cases hi : i < d
      · simp [hi]
      · have hlt : i - d < vs.length := by have := hc.1; omega
        simp only [hi, ↓reduceIte, hlt, ↓reduceDIte]
        right
        have : vs[i - d] + d - d = vs[i - d] := by omega
        rw [this]
        exact List.getElem_mem hlt
    · rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
      exact freeBVarsIn_substEnv_bvars (hc.2 b hb)
  | .mvar id args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact freeBVarsIn_substEnv_bvars (hc b hb)
termination_by sizeOf t

/-- Composition of two bound-variable `substEnv` instantiations on a closed body. -/
theorem substEnv_bvars_comp (d₁ d₂ : Nat) (vs₁ vs₂ : List BVarId) {t : PTerm}
    (hc : ClosedAt (d₂ + vs₂.length) t) :
    substEnv (d₁ + d₂) (vs₁.map PTerm.bvar) (substEnv d₂ (vs₂.map PTerm.bvar) t) =
      substEnv d₂ ((vs₂.map (renBVar d₁ vs₁)).map PTerm.bvar) t := by
  match t with
  | .lam body =>
    simp only [substEnv]
    congr 1
    have hc' : ClosedAt ((d₂ + 1) + vs₂.length) body := by
      have : d₂ + 1 + vs₂.length = d₂ + vs₂.length + 1 := by omega
      rw [this]; exact hc
    have hstep := substEnv_bvars_comp d₁ (d₂ + 1) vs₁ vs₂ hc'
    have hadd : d₁ + (d₂ + 1) = d₁ + d₂ + 1 := by omega
    rw [← hadd]
    exact hstep
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map]
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by
      simpa [Function.comp] using substEnv_bvars_comp d₁ d₂ vs₁ vs₂ (hc a ha))
  | .mvar mv args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map]
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by
      simpa [Function.comp] using substEnv_bvars_comp d₁ d₂ vs₁ vs₂ (hc a ha))
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar, substEnv_bvars_rigid_bvar, substEnv_bvars_rigid_bvar]
    rw [List.map_map]
    congr 1
    · congr 1
      dsimp only [BVarId] at i vs₁ vs₂ hc ⊢
      have hi_bnd : i < d₂ + vs₂.length := hc.1
      simp only [renBVar]
      by_cases hi : i < d₂
      · have h1 : i < d₁ + d₂ := by omega
        simp [hi, h1]
      · have hlt : i - d₂ < vs₂.length := by omega
        have hltm : i - d₂ < (vs₂.map (renBVar d₁ vs₁)).length := by simp [hlt]
        simp only [hi, ↓reduceIte, hlt, hltm, ↓reduceDIte, List.getElem_map]
        by_cases hw : vs₂[i - d₂] < d₁
        · have h2 : vs₂[i - d₂] + d₂ < d₁ + d₂ := by omega
          simp only [h2, ↓reduceIte, renBVar, hw]
        · have h2 : ¬ (vs₂[i - d₂] + d₂ < d₁ + d₂) := by omega
          have hsub : vs₂[i - d₂] + d₂ - (d₁ + d₂) = vs₂[i - d₂] - d₁ := by omega
          simp only [h2, ↓reduceIte, hsub, renBVar, hw]
          by_cases hlt1 : vs₂[i - d₂] - d₁ < vs₁.length
          · simp only [hlt1, ↓reduceDIte]; omega
          · simp only [hlt1, ↓reduceDIte]; omega
    · exact List.map_congr_left (fun a ha => by
        simpa [Function.comp] using substEnv_bvars_comp d₁ d₂ vs₁ vs₂ (hc.2 a ha))
termination_by sizeOf t

/-- Specialization of `substEnv_bvars_comp` at inner depth `d₂ = 0`. -/
theorem substEnv_bvars_comp_zero (d : Nat) (vs₁ vs₂ : List BVarId) {t : PTerm}
    (hc : ClosedAt vs₂.length t) :
    substEnv d (vs₁.map PTerm.bvar) (substEnv 0 (vs₂.map PTerm.bvar) t) =
      substEnv 0 ((vs₂.map (renBVar d vs₁)).map PTerm.bvar) t := by
  have hc' : ClosedAt (0 + vs₂.length) t := by simpa using hc
  simpa using substEnv_bvars_comp d 0 vs₁ vs₂ hc'

/-- Apply a term `t` (typically a meta-variable instantiation `lams n body`) to spine arguments
`args` by peeling up to `args.length` leading `λ`s and instantiating simultaneously. -/
def applySpine (t : PTerm) (args : List PTerm) : PTerm :=
  let (k, body) := peelLams args.length t
  let inst := substEnv 0 (args.take k).reverse body
  applyHead inst (args.drop k)

/-- Applying `lams args.length body` to `args` reduces directly to `substEnv 0 args.reverse body`. -/
theorem applySpine_lams (body : PTerm) (args : List PTerm) :
    applySpine (PTerm.lams args.length body) args = substEnv 0 args.reverse body := by
  simp [applySpine, peelLams_lams]

/-- Applying a term with `args.length ≤ leadingLams t` unfolds `peelLams` cleanly. -/
theorem applySpine_of_le_leadingLams {t : PTerm} {args : List PTerm}
    (h : args.length ≤ leadingLams t) :
    ∃ body : PTerm, t = PTerm.lams args.length body ∧
      applySpine t args = substEnv 0 args.reverse body := by
  obtain ⟨body, rfl, _⟩ := exists_lams_of_le_leadingLams h
  exact ⟨body, rfl, applySpine_lams body args⟩

/-- Finite higher-order pattern substitution represented as an association list. -/
abbrev PSubst := List (MVarId × PTerm)

/-- Look up the first binding for meta-variable `F` in substitution `σ`. -/
def lookupSubst : PSubst → MVarId → Option PTerm
  | [], _ => none
  | (G, u) :: rest, F => if F == G then some u else lookupSubst rest F

/-- Empty (identity) substitution. -/
def idSubst : PSubst := []

/-- Single-variable substitution `[F ↦ u]`. -/
def singleSubst (F : MVarId) (u : PTerm) : PSubst := [(F, u)]

/-- Lookup in `idSubst` is always `none`. -/
@[simp] theorem lookupSubst_id (F : MVarId) : lookupSubst idSubst F = none := rfl

/-- Lookup in `singleSubst F u`. -/
@[simp] theorem lookupSubst_single (F G : MVarId) (u : PTerm) :
    lookupSubst (singleSubst F u) G = if G = F then some u else none := by
  simp [singleSubst, lookupSubst]

/-- Lookup in `σ₁ ++ σ₂` checks `σ₁` first, then falls back to `σ₂`. -/
theorem lookupSubst_append (σ₁ σ₂ : PSubst) (F : MVarId) :
    lookupSubst (σ₁ ++ σ₂) F =
      match lookupSubst σ₁ F with
      | some u => some u
      | none => lookupSubst σ₂ F := by
  induction σ₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨G, u⟩
    simp only [List.cons_append, lookupSubst]
    by_cases h : F = G
    · simp [h]
    · simp [h, ih]

/-- Lookup in `(F, u) :: σ` returns `some u` for `F` and delegates to `σ` otherwise. -/
@[simp] theorem lookupSubst_cons (F G : MVarId) (u : PTerm) (σ : PSubst) :
    lookupSubst ((F, u) :: σ) G = if G = F then some u else lookupSubst σ G := by
  simp [lookupSubst]

/-- Hereditary higher-order pattern substitution `psubst σ t`: recursively substitutes inside
subterms and beta-reduces bound meta-variable spine applications via `applySpine`. -/
def psubst (σ : PSubst) : PTerm → PTerm
  | .lam body => .lam (psubst σ body)
  | .rigid hd args => .rigid hd (psubstList σ args)
  | .mvar id args =>
    let args' := psubstList σ args
    match lookupSubst σ id with
    | some u => applySpine u args'
    | none => .mvar id args'
where
  -- Helper applying `psubst σ` across a list of arguments.
  psubstList (σ : PSubst) : List PTerm → List PTerm
    | [] => []
    | a :: as => psubst σ a :: psubstList σ as

/-- `psubstList σ` equals `List.map (psubst σ)`. -/
theorem psubstList_eq_map (σ : PSubst) (args : List PTerm) :
    psubst.psubstList σ args = args.map (psubst σ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [psubst.psubstList, ih]

/-- `psubst` commutes with `PTerm.lams`. -/
@[simp] theorem psubst_lams (σ : PSubst) (n : Nat) (body : PTerm) :
    psubst σ (PTerm.lams n body) = PTerm.lams n (psubst σ body) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PTerm.lams, psubst, ih]

/-- `psubst` leaves bare bound variables unchanged. -/
@[simp] theorem psubst_bvar (σ : PSubst) (i : BVarId) :
    psubst σ (PTerm.bvar i) = PTerm.bvar i := rfl

/-- `psubst` leaves bare constants unchanged. -/
@[simp] theorem psubst_const (σ : PSubst) (c : ConstId) :
    psubst σ (PTerm.const c) = PTerm.const c := rfl

/-- `psubst` leaves a list of bare bound variables unchanged. -/
@[simp] theorem psubst_map_bvar (σ : PSubst) (xs : List BVarId) :
    (xs.map PTerm.bvar).map (psubst σ) = xs.map PTerm.bvar := by
  rw [List.map_map]
  congr 1

/-- Helper: mapping a function that fixes every member of `l` returns `l`. -/
private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ a ∈ l, f a = a) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Applying `idSubst` is the identity on all `PTerm`s. -/
theorem psubst_id (t : PTerm) : psubst idSubst t = t := by
  match t with
  | .lam body => simp only [psubst]; exact congrArg PTerm.lam (psubst_id body)
  | .rigid hd args =>
    simp only [psubst, psubstList_eq_map]
    congr 1
    exact list_map_eq_self (fun a _ => psubst_id a)
  | .mvar mv args =>
    simp only [psubst, psubstList_eq_map, lookupSubst_id]
    congr 1
    exact list_map_eq_self (fun a _ => psubst_id a)
termination_by sizeOf t

/-- Two substitutions agreeing on every `F ∈ fmv t` produce identical results on `t`. -/
theorem psubst_eq_of_eq_on_fmv {σ₁ σ₂ : PSubst} {t : PTerm}
    (h : ∀ F ∈ fmv t, lookupSubst σ₁ F = lookupSubst σ₂ F) :
    psubst σ₁ t = psubst σ₂ t := by
  match t with
  | .lam body =>
    simp only [psubst]
    exact congrArg PTerm.lam (psubst_eq_of_eq_on_fmv h)
  | .rigid hd args =>
    simp only [psubst, psubstList_eq_map]
    congr 1
    exact List.map_congr_left
      (fun a ha => psubst_eq_of_eq_on_fmv (fun F hF => h F (mem_fmvList_iff.mpr ⟨a, ha, hF⟩)))
  | .mvar mv args =>
    simp only [psubst, psubstList_eq_map]
    have hid : lookupSubst σ₁ mv = lookupSubst σ₂ mv := h mv (by simp [fmv])
    have hargs : args.map (psubst σ₁) = args.map (psubst σ₂) :=
      List.map_congr_left (fun a ha => psubst_eq_of_eq_on_fmv
        (fun F hF => h F (List.mem_cons_of_mem mv (mem_fmvList_iff.mpr ⟨a, ha, hF⟩))))
    rw [hid, hargs]
termination_by sizeOf t

/-- If `σ` binds no meta-variable occurring in `t`, then `psubst σ t = t`. -/
theorem psubst_eq_self_of_disjoint {σ : PSubst} {t : PTerm}
    (h : ∀ F ∈ fmv t, lookupSubst σ F = none) :
    psubst σ t = t := by
  have h1 := psubst_eq_of_eq_on_fmv (σ₁ := σ) (σ₂ := idSubst) (t := t)
    (fun F hF => by rw [h F hF]; rfl)
  rwa [psubst_id] at h1

/-- Composition of finite substitutions `(δ ∘ σ)(F) = psubst δ (σ(F))` for `F ∈ dom(σ)`
and `δ(F)` otherwise. -/
def compSubst (δ σ : PSubst) : PSubst :=
  σ.map (fun p => (p.1, psubst δ p.2)) ++ δ

/-- Lookup in `compSubst δ σ`. -/
theorem lookupSubst_comp (δ σ : PSubst) (F : MVarId) :
    lookupSubst (compSubst δ σ) F =
      match lookupSubst σ F with
      | some u => some (psubst δ u)
      | none => lookupSubst δ F := by
  unfold compSubst
  rw [lookupSubst_append]
  induction σ with
  | nil => simp [lookupSubst]
  | cons p rest ih =>
    rcases p with ⟨G, u⟩
    simp only [List.map_cons, lookupSubst]
    by_cases h : F = G
    · simp [h]
    · simp [h, ih]

/-- `compSubst idSubst σ = σ` (up to lookup). -/
theorem lookupSubst_comp_id_left (σ : PSubst) (F : MVarId) :
    lookupSubst (compSubst idSubst σ) F = lookupSubst σ F := by
  rw [lookupSubst_comp]
  cases lookupSubst σ F with
  | none => rfl
  | some u => simp [psubst_id]

/-- `compSubst δ idSubst = δ`. -/
@[simp] theorem compSubst_id_right (δ : PSubst) : compSubst δ idSubst = δ := rfl

/-- Apply substitution `σ` to a meta-variable `F` of arity `ar F`, returning either its bound
term `u` or the `η`-expanded identity term `lams (ar F) (mvar F [ar F - 1, ..., 0])`. -/
def applyVar (σ : PSubst) (ar : MVarId → Nat) (F : MVarId) : PTerm :=
  match lookupSubst σ F with
  | some u => u
  | none =>
    PTerm.lams (ar F) (.mvar F ((List.range (ar F)).reverse.map PTerm.bvar))

/-- Validity of a pattern substitution `σ` from input arity map `arIn` to output arity map
`arOut`: every bound meta-variable `F ↦ u` is mapped to a closed pattern respecting `arOut`
with at least `arIn F` leading `λ`-abstractions, and unbound meta-variables preserve arity. -/
structure ValidSubst (arIn arOut : MVarId → Nat) (σ : PSubst) : Prop where
  -- Every bound value `u` is closed, a pattern, arity-consistent with `arOut`, and
  -- has at least `arIn F` leading `λ`s.
  bound_ok : ∀ F u, lookupSubst σ F = some u →
    ClosedAt 0 u ∧ IsPattern u ∧ HasArity arOut u ∧ arIn F ≤ leadingLams u
  -- Unbound meta-variables retain their arity.
  unbound_arity : ∀ F, lookupSubst σ F = none → arIn F = arOut F

/-- `idSubst` is a valid substitution from `ar` to `ar`. -/
theorem validSubst_id (ar : MVarId → Nat) : ValidSubst ar ar idSubst :=
  ⟨fun _ _ h => by simp at h, fun _ _ => rfl⟩

/-- `psubst` preserves `leadingLams` (never removes leading `λ`s). -/
theorem leadingLams_le_psubst (σ : PSubst) (t : PTerm) :
    leadingLams t ≤ leadingLams (psubst σ t) := by
  match t with
  | .lam body =>
    simp only [psubst, leadingLams]
    have := leadingLams_le_psubst σ body
    omega
  | .rigid _ _ => simp [leadingLams]
  | .mvar _ _ => simp [leadingLams]
termination_by sizeOf t

/-- **Closure of Patterns Under Pattern Substitution (`isPattern_psubst`):**
If `t` is a pattern respecting `arIn` and `σ` is a valid pattern substitution from `arIn` to
`arOut`, then `psubst σ t` is a pattern. -/
theorem isPattern_psubst {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) :
    IsPattern (psubst σ t) := by
  match t with
  | .lam body =>
    simp only [psubst, IsPattern]
    exact isPattern_psubst hσ (t := body) ha hp
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [psubst, psubstList_eq_map, IsPattern, isPatternList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact isPattern_psubst hσ (t := b) (ha b hb) (hp b hb)
  | .mvar mv args =>
    rcases hp with ⟨xs, rfl, hxs⟩
    simp only [psubst, psubstList_eq_map, psubst_map_bvar]
    cases hlook : lookupSubst σ mv with
    | none =>
      exact ⟨xs, rfl, hxs⟩
    | some u =>
      dsimp only
      obtain ⟨hcu, hpu, _, hlam⟩ := hσ.bound_ok mv u hlook
      have hlen : (xs.map PTerm.bvar).length = arIn mv := ha.1
      rw [← hlen] at hlam
      obtain ⟨body, rfl, happ⟩ := applySpine_of_le_leadingLams hlam
      rw [happ]
      rw [closedAt_lams, Nat.zero_add] at hcu
      rw [isPattern_lams] at hpu
      have hrev : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      rw [hrev]
      have hcb : ClosedAt (0 + xs.reverse.length) body := by
        simpa [List.length_map, List.length_reverse] using hcu
      exact isPattern_substEnv_bvars (List.nodup_reverse.mpr hxs) hcb hpu
termination_by sizeOf t

/-- `psubst` preserves `HasArity`, mapping `HasArity arIn t` to `HasArity arOut (psubst σ t)`. -/
theorem hasArity_psubst {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) :
    HasArity arOut (psubst σ t) := by
  match t with
  | .lam body =>
    simp only [psubst, HasArity]
    exact hasArity_psubst hσ (t := body) ha hp
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [psubst, psubstList_eq_map, HasArity, hasArityList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hasArity_psubst hσ (t := b) (ha b hb) (hp b hb)
  | .mvar mv args =>
    rcases hp with ⟨xs, rfl, _⟩
    simp only [psubst, psubstList_eq_map, psubst_map_bvar]
    cases hlook : lookupSubst σ mv with
    | none =>
      dsimp only
      simp only [HasArity, hasArityList_iff]
      refine ⟨ha.1.trans (hσ.unbound_arity mv hlook), fun a hmem => ?_⟩
      rcases List.mem_map.mp hmem with ⟨x, _, rfl⟩
      exact hasArity_bvar arOut x
    | some u =>
      dsimp only
      obtain ⟨_, _, hau, hlam⟩ := hσ.bound_ok mv u hlook
      have hlen : (xs.map PTerm.bvar).length = arIn mv := ha.1
      rw [← hlen] at hlam
      obtain ⟨body, rfl, happ⟩ := applySpine_of_le_leadingLams hlam
      rw [happ]
      rw [hasArity_lams] at hau
      have hrev : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      rw [hrev]
      exact hasArity_substEnv_bvars arOut 0 xs.reverse hau
termination_by sizeOf t

/-- `psubst` preserves `FreeBVarsIn d xs` on patterns. -/
theorem freeBVarsIn_psubst {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {d : Nat} {xs : List BVarId} {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) (hf : FreeBVarsIn d xs t) :
    FreeBVarsIn d xs (psubst σ t) := by
  match t with
  | .lam body =>
    simp only [psubst, FreeBVarsIn]
    exact freeBVarsIn_psubst hσ (t := body) ha hp hf
  | .rigid (.bvar i) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    refine ⟨hf.1, fun a hmem => ?_⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact freeBVarsIn_psubst hσ (t := b) (ha b hb) (hp b hb) (hf.2 b hb)
  | .rigid (.const c) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    intro a hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact freeBVarsIn_psubst hσ (t := b) (ha b hb) (hp b hb) (hf b hb)
  | .mvar mv args =>
    rcases hp with ⟨ys, rfl, _⟩
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [psubst, psubstList_eq_map, psubst_map_bvar]
    cases hlook : lookupSubst σ mv with
    | none =>
      dsimp only
      simp only [FreeBVarsIn, freeBVarsInList_iff]
      exact hf
    | some u =>
      dsimp only
      obtain ⟨hcu, _, _, hlam⟩ := hσ.bound_ok mv u hlook
      have hlen : (ys.map PTerm.bvar).length = arIn mv := ha.1
      rw [← hlen] at hlam
      obtain ⟨body, rfl, happ⟩ := applySpine_of_le_leadingLams hlam
      rw [happ]
      rw [closedAt_lams, Nat.zero_add] at hcu
      have hrev : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      rw [hrev]
      have hcb : ClosedAt (0 + ys.reverse.length) body := by
        simpa [List.length_map, List.length_reverse] using hcu
      have hfb0 : FreeBVarsIn 0 ys.reverse (substEnv 0 (ys.reverse.map PTerm.bvar) body) :=
        freeBVarsIn_substEnv_bvars hcb
      exact lift_freeBVarsIn_zero hfb0 (fun y hy => by
        have hy' : y ∈ ys := List.mem_reverse.mp hy
        have hfy : FreeBVarsIn d xs (PTerm.bvar y) := hf _ (List.mem_map_of_mem hy')
        exact hfy.1)
termination_by sizeOf t
where
  -- Helper lifting `FreeBVarsIn 0 ys s` to `FreeBVarsIn d xs s` when every `y ∈ ys` satisfies
  -- `y < d ∨ y - d ∈ xs`.
  lift_freeBVarsIn_zero {d : Nat} {ys xs : List BVarId} {s : PTerm}
      (h0 : FreeBVarsIn 0 ys s) (hmap : ∀ y ∈ ys, y < d ∨ y - d ∈ xs) :
      FreeBVarsIn d xs s := by
    simpa using lift_aux 0 h0 hmap
  -- Generalized depth-shifted helper for `lift_freeBVarsIn_zero`.
  lift_aux {d : Nat} {ys xs : List BVarId} (k : Nat) {s : PTerm}
      (hk : FreeBVarsIn k ys s) (hmap : ∀ y ∈ ys, y < d ∨ y - d ∈ xs) :
      FreeBVarsIn (k + d) xs s := by
    match s with
    | .lam body =>
      simp only [FreeBVarsIn] at hk ⊢
      have hnext := lift_aux (k + 1) (s := body) hk hmap
      have heq : k + 1 + d = k + d + 1 := by omega
      rwa [← heq]
    | .rigid (.bvar i) args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hk ⊢
      refine ⟨?_, fun a ha => lift_aux k (s := a) (hk.2 a ha) hmap⟩
      dsimp only [BVarId] at i ys xs hk hmap ⊢
      rcases hk.1 with hi | hmem
      · exact Or.inl (by omega)
      · rcases hmap (i - k) hmem with hlt | hin
        · exact Or.inl (by omega)
        · right
          have : i - (k + d) = i - k - d := by omega
          rw [this]; exact hin
    | .rigid (.const _) args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hk ⊢
      exact fun a ha => lift_aux k (s := a) (hk a ha) hmap
    | .mvar _ args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hk ⊢
      exact fun a ha => lift_aux k (s := a) (hk a ha) hmap
  termination_by sizeOf s

/-- `psubst` preserves `ClosedAt d` on patterns (specialization of `freeBVarsIn_psubst`). -/
theorem closedAt_psubst {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {d : Nat} {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) (hc : ClosedAt d t) :
    ClosedAt d (psubst σ t) := by
  have hf := freeBVarsIn_psubst hσ ha hp (closedAt_imp_freeBVarsIn (xs := []) hc)
  exact freeBVarsIn_nil_imp_closedAt hf
where
  -- `FreeBVarsIn d [] s` implies `ClosedAt d s`.
  freeBVarsIn_nil_imp_closedAt {d : Nat} {s : PTerm} (hf : FreeBVarsIn d [] s) : ClosedAt d s := by
    match s with
    | .lam body =>
      simp only [FreeBVarsIn] at hf
      simp only [ClosedAt]
      exact freeBVarsIn_nil_imp_closedAt (s := body) hf
    | .rigid (.bvar i) args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
      simp only [ClosedAt, closedAtList_iff]
      refine ⟨?_, fun a ha => freeBVarsIn_nil_imp_closedAt (s := a) (hf.2 a ha)⟩
      rcases hf.1 with h | h
      · exact h
      · cases h
    | .rigid (.const _) args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
      simp only [ClosedAt, closedAtList_iff]
      exact fun a ha => freeBVarsIn_nil_imp_closedAt (s := a) (hf a ha)
    | .mvar _ args =>
      simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
      simp only [ClosedAt, closedAtList_iff]
      exact fun a ha => freeBVarsIn_nil_imp_closedAt (s := a) (hf a ha)
  termination_by sizeOf s

/-- **Commutation of `psubst` with Bound-Variable `substEnv` (`psubst_substEnv_comm`):**
Instantiating parameters with bound variables commutes with applying a valid pattern substitution. -/
theorem psubst_substEnv_comm {arIn arOut : MVarId → Nat} {δ : PSubst}
    (hδ : ValidSubst arIn arOut δ) (d : Nat) (vs : List BVarId) {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) :
    psubst δ (substEnv d (vs.map PTerm.bvar) t) =
      substEnv d (vs.map PTerm.bvar) (psubst δ t) := by
  match t with
  | .lam body =>
    simp only [substEnv, psubst]
    exact congrArg PTerm.lam (psubst_substEnv_comm hδ (d + 1) vs (t := body) ha hp)
  | .rigid (.const c) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [substEnv, substEnvList_eq_map, psubst, psubstList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun a hmem =>
      psubst_substEnv_comm hδ d vs (t := a) (ha a hmem) (hp a hmem))
  | .rigid (.bvar i) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    rw [substEnv_bvars_rigid_bvar]
    simp only [psubst, psubstList_eq_map]
    rw [substEnv_bvars_rigid_bvar]
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left (fun a hmem =>
      psubst_substEnv_comm hδ d vs (t := a) (ha a hmem) (hp a hmem))
  | .mvar mv args =>
    rcases hp with ⟨ws, rfl, _⟩
    simp only [substEnv, substEnvList_eq_map, psubst, psubstList_eq_map, psubst_map_bvar]
    have hmap : (ws.map PTerm.bvar).map (substEnv d (vs.map PTerm.bvar)) =
        (ws.map (renBVar d vs)).map PTerm.bvar := by
      rw [List.map_map, List.map_map]
      congr 1; funext w; exact substEnv_bvars_bvar d vs w
    rw [hmap, psubst_map_bvar]
    cases hlook : lookupSubst δ mv with
    | none =>
      dsimp only
      simp only [substEnv, substEnvList_eq_map, hmap]
    | some u =>
      dsimp only
      obtain ⟨hcu, _, _, hlam⟩ := hδ.bound_ok mv u hlook
      have hlen : (ws.map PTerm.bvar).length = arIn mv := ha.1
      have hlam1 : (ws.map PTerm.bvar).length ≤ leadingLams u := hlen ▸ hlam
      obtain ⟨body, rfl, happ1⟩ := applySpine_of_le_leadingLams hlam1
      have hlenEq : ((ws.map (renBVar d vs)).map PTerm.bvar).length = (ws.map PTerm.bvar).length :=
        by simp
      rw [happ1, ← hlenEq, applySpine_lams]
      rw [closedAt_lams, Nat.zero_add] at hcu
      have hrev1 : (ws.map PTerm.bvar).reverse = ws.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      have hrev2 : ((ws.map (renBVar d vs)).map PTerm.bvar).reverse =
          (ws.reverse.map (renBVar d vs)).map PTerm.bvar := by
        rw [← List.map_reverse, ← List.map_reverse]
      rw [hrev1, hrev2]
      have hcb : ClosedAt ws.reverse.length body := by
        simpa [List.length_map, List.length_reverse] using hcu
      exact (substEnv_bvars_comp_zero d vs ws.reverse hcb).symm
termination_by sizeOf t

/-- Composition of valid pattern substitutions is valid. -/
theorem validSubst_comp {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst}
    (hσ : ValidSubst ar₁ ar₂ σ) (hδ : ValidSubst ar₂ ar₃ δ) :
    ValidSubst ar₁ ar₃ (compSubst δ σ) := by
  refine ⟨fun F u hlook => ?_, fun F hnone => ?_⟩
  · rw [lookupSubst_comp] at hlook
    cases h1 : lookupSubst σ F with
    | none =>
      rw [h1] at hlook
      obtain ⟨hc, hp, ha, hlam⟩ := hδ.bound_ok F u hlook
      exact ⟨hc, hp, ha, (hσ.unbound_arity F h1).symm ▸ hlam⟩
    | some v =>
      rw [h1] at hlook
      injection hlook with hEq
      subst hEq
      obtain ⟨hc, hp, ha, hlam⟩ := hσ.bound_ok F v h1
      exact ⟨closedAt_psubst hδ ha hp hc,
             isPattern_psubst hδ ha hp,
             hasArity_psubst hδ ha hp,
             Nat.le_trans hlam (leadingLams_le_psubst δ v)⟩
  · rw [lookupSubst_comp] at hnone
    cases h1 : lookupSubst σ F with
    | some v => simp [h1] at hnone
    | none =>
      rw [h1] at hnone
      exact (hσ.unbound_arity F h1).trans (hδ.unbound_arity F hnone)

/-- **Substitution Composition Law (`psubst_comp`):**
For valid pattern substitutions `σ` (`ar₁ → ar₂`) and `δ` (`ar₂ → ar₃`) and any pattern `t`
respecting `ar₁`, `psubst δ (psubst σ t) = psubst (compSubst δ σ) t`. -/
theorem psubst_comp {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst}
    (hσ : ValidSubst ar₁ ar₂ σ) (hδ : ValidSubst ar₂ ar₃ δ) {t : PTerm}
    (ha : HasArity ar₁ t) (hp : IsPattern t) :
    psubst δ (psubst σ t) = psubst (compSubst δ σ) t := by
  match t with
  | .lam body =>
    simp only [psubst]
    exact congrArg PTerm.lam (psubst_comp hσ hδ (t := body) ha hp)
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [psubst, psubstList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun a hmem => psubst_comp hσ hδ (t := a) (ha a hmem) (hp a hmem))
  | .mvar mv args =>
    rcases hp with ⟨xs, rfl, _⟩
    simp only [psubst, psubstList_eq_map, psubst_map_bvar, lookupSubst_comp]
    cases hlook : lookupSubst σ mv with
    | none =>
      dsimp only
      simp only [psubst, psubstList_eq_map, psubst_map_bvar]
    | some u =>
      dsimp only
      obtain ⟨_, hpu, hau, hlam⟩ := hσ.bound_ok mv u hlook
      have hlen : (xs.map PTerm.bvar).length = ar₁ mv := ha.1
      rw [← hlen] at hlam
      obtain ⟨body, rfl, happ⟩ := applySpine_of_le_leadingLams hlam
      rw [happ, psubst_lams, applySpine_lams]
      rw [isPattern_lams] at hpu
      rw [hasArity_lams] at hau
      have hrev : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      rw [hrev]
      exact psubst_substEnv_comm hδ 0 xs.reverse hau hpu
termination_by sizeOf t

/-- Computable bound-variable abstraction `abstractOver d xs t`: rewrites every free bound
variable `i ≥ d` occurring in `t` into `d + j` where `xs.reverse[j] = i - d`, returning `none`
iff some bound variable escapes `xs`. -/
def abstractOver (d : Nat) (xs : List BVarId) : PTerm → Option PTerm
  | .lam body => Option.map PTerm.lam (abstractOver (d + 1) xs body)
  | .rigid (.const c) args => Option.map (PTerm.rigid (.const c)) (abstractOverList d xs args)
  | .mvar mv args => Option.map (PTerm.mvar mv) (abstractOverList d xs args)
  | .rigid (.bvar i) args =>
    if i < d then
      Option.map (PTerm.rigid (.bvar i)) (abstractOverList d xs args)
    else
      match xs.reverse.idxOf? (i - d) with
      | some j => Option.map (PTerm.rigid (.bvar (d + j))) (abstractOverList d xs args)
      | none => none
where
  -- Helper abstracting over a list of spine arguments.
  abstractOverList (d : Nat) (xs : List BVarId) : List PTerm → Option (List PTerm)
    | [] => some []
    | a :: as =>
      match abstractOver d xs a, abstractOverList d xs as with
      | some a', some as' => some (a' :: as')
      | _, _ => none

/-- Helper: `abstractOverList` succeeds with `args'` iff `args` and `args'` are pointwise
related by `abstractOver`. -/
private theorem abstractOverList_eq_some_iff (d : Nat) (xs : List BVarId)
    (args args' : List PTerm) :
    abstractOver.abstractOverList d xs args = some args' ↔
      ∃ hlen : args.length = args'.length,
      ∀ i (h : i < args.length),
        abstractOver d xs args[i] = some (args'[i]'(by omega)) := by
  induction args generalizing args' with
  | nil =>
    cases args' <;> simp [abstractOver.abstractOverList]
  | cons a as ih =>
    constructor
    · intro h
      simp only [abstractOver.abstractOverList] at h
      cases h1 : abstractOver d xs a with
      | none => simp [h1] at h
      | some a' =>
        cases h2 : abstractOver.abstractOverList d xs as with
        | none => simp [h1, h2] at h
        | some as' =>
          simp [h1, h2] at h
          subst h
          obtain ⟨hlen, hpt⟩ := (ih as').mp h2
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => exact h1
          | succ j => exact hpt j (by simpa using hi)
    · rintro ⟨hlen, hpt⟩
      cases args' with
      | nil => simp at hlen
      | cons a' as' =>
        have ha : abstractOver d xs a = some a' := hpt 0 (by simp)
        have has : abstractOver.abstractOverList d xs as = some as' :=
          (ih as').mpr ⟨by simpa using hlen, fun j hj => hpt (j + 1) (by simpa using hj)⟩
        simp [abstractOver.abstractOverList, ha, has]

/-- Helper connecting `List.idxOf?` to `getElem`. -/
theorem getElem_of_idxOf?_eq_some {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} {j : Nat} (h : l.idxOf? x = some j) :
    ∃ hj : j < l.length, l[j] = x := by
  induction l generalizing j with
  | nil => simp [List.idxOf?] at h
  | cons a as ih =>
    simp only [List.idxOf?, List.findIdx?_cons] at h
    by_cases hax : a == x
    · simp only [hax, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨by simp, eq_of_beq hax⟩
    · simp only [hax, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨k, hk, rfl⟩
      obtain ⟨hklt, hget⟩ := ih hk
      exact ⟨by simp; omega, hget⟩

/-- Helper: on a duplicate-free list, `l.idxOf? l[j] = some j`. -/
theorem idxOf?_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) {j : Nat} (hj : j < l.length) :
    l.idxOf? l[j] = some j := by
  induction l generalizing j with
  | nil => cases hj
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp [List.idxOf?, List.findIdx?_cons]
    | succ k =>
      have hk : k < as.length := by simpa using hj
      have hne : a ≠ as[k] := fun h => hnd.1 (h ▸ List.getElem_mem hk)
      have hbeq : (a == as[k]) = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons, hbeq,
        Bool.false_eq_true, ↓reduceIte]
      have hih := ih hnd.2 hk
      simp only [List.idxOf?] at hih
      rw [hih]
      rfl

/-- Helper: `l.idxOf? x` is `some` iff `x ∈ l`. -/
theorem idxOf?_isSome_iff_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} :
    (l.idxOf? x).isSome ↔ x ∈ l := by
  induction l with
  | nil => simp [List.idxOf?]
  | cons a as ih =>
    simp only [List.idxOf?, List.findIdx?_cons]
    by_cases h : a == x
    · simp [eq_of_beq h]
    · have hne : x ≠ a := fun heq => h (heq ▸ beq_self_eq_true a)
      simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_map, List.mem_cons, hne,
        false_or]
      exact ih

/-- **Forward Round-Trip of `abstractOver` (`abstractOver_spec`):**
If `abstractOver d xs t = some u`, then `u` is `ClosedAt (d + xs.length)`, instantiating
`u` with `xs.reverse` recovers `t` identically, and `fmv u = fmv t`. -/
theorem abstractOver_spec {d : Nat} {xs : List BVarId} {t u : PTerm}
    (h : abstractOver d xs t = some u) :
    ClosedAt (d + xs.length) u ∧
      substEnv d (xs.reverse.map PTerm.bvar) u = t ∧
      fmv u = fmv t := by
  match t with
  | .lam body =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb', rfl⟩
    obtain ⟨hc, hsub, hfmv⟩ := abstractOver_spec hb'
    refine ⟨?_, ?_, hfmv⟩
    · have : d + xs.length + 1 = d + 1 + xs.length := by omega
      rw [ClosedAt, this]; exact hc
    · simp only [substEnv]
      exact congrArg PTerm.lam hsub
  | .rigid (.const c) args =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
    refine ⟨?_, ?_, ?_⟩
    · simp only [ClosedAt, closedAtList_iff]
      intro a' ha'
      rcases List.mem_iff_getElem.mp ha' with ⟨i, hi, rfl⟩
      have hmem : args[i]'(by omega) ∈ args := List.getElem_mem _
      exact (abstractOver_spec (t := args[i]'(by omega)) (hpt i (by omega))).1
    · simp only [substEnv, substEnvList_eq_map]
      congr 1
      refine List.ext_getElem (by simp [hlen]) (fun i h1 h2 => ?_)
      simp only [List.getElem_map]
      have hmem : args[i] ∈ args := List.getElem_mem h2
      exact (abstractOver_spec (t := args[i]) (hpt i h2)).2.1
    · simp only [fmv]
      exact fmvList_eq_of_pointwise d xs args args' hlen (fun i hi => by
        have hmem : args[i] ∈ args := List.getElem_mem hi
        exact (abstractOver_spec (t := args[i]) (hpt i hi)).2.2)
  | .mvar mv args =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
    refine ⟨?_, ?_, ?_⟩
    · simp only [ClosedAt, closedAtList_iff]
      intro a' ha'
      rcases List.mem_iff_getElem.mp ha' with ⟨i, hi, rfl⟩
      have hmem : args[i]'(by omega) ∈ args := List.getElem_mem _
      exact (abstractOver_spec (t := args[i]'(by omega)) (hpt i (by omega))).1
    · simp only [substEnv, substEnvList_eq_map]
      congr 1
      refine List.ext_getElem (by simp [hlen]) (fun i h1 h2 => ?_)
      simp only [List.getElem_map]
      have hmem : args[i] ∈ args := List.getElem_mem h2
      exact (abstractOver_spec (t := args[i]) (hpt i h2)).2.1
    · simp only [fmv]
      congr 1
      exact fmvList_eq_of_pointwise d xs args args' hlen (fun i hi => by
        have hmem : args[i] ∈ args := List.getElem_mem hi
        exact (abstractOver_spec (t := args[i]) (hpt i hi)).2.2)
  | .rigid (.bvar i) args =>
    simp only [abstractOver] at h
    split_ifs at h with hi
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨args', hargs', rfl⟩
      obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
      refine ⟨?_, ?_, ?_⟩
      · simp only [ClosedAt, closedAtList_iff]
        refine ⟨by dsimp only [BVarId] at i hi ⊢; omega, fun a' ha' => ?_⟩
        rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
        have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
        exact (abstractOver_spec (t := args[k]'(by omega)) (hpt k (by omega))).1
      · rw [substEnv_bvars_rigid_bvar]
        simp only [renBVar, hi, ↓reduceIte]
        congr 1
        refine List.ext_getElem (by simp [hlen]) (fun k h1 h2 => ?_)
        simp only [List.getElem_map]
        have hmem : args[k] ∈ args := List.getElem_mem h2
        exact (abstractOver_spec (t := args[k]) (hpt k h2)).2.1
      · simp only [fmv]
        exact fmvList_eq_of_pointwise d xs args args' hlen (fun k hk => by
          have hmem : args[k] ∈ args := List.getElem_mem hk
          exact (abstractOver_spec (t := args[k]) (hpt k hk)).2.2)
    · cases hidx : xs.reverse.idxOf? (i - d) with
      | none => simp [hidx] at h
      | some j =>
        simp only [hidx, Option.map_eq_some_iff] at h
        rcases h with ⟨args', hargs', rfl⟩
        obtain ⟨hjlt, hjget⟩ := getElem_of_idxOf?_eq_some hidx
        have hjlt' : j < xs.length := by simpa using hjlt
        obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
        refine ⟨?_, ?_, ?_⟩
        · simp only [ClosedAt, closedAtList_iff]
          refine ⟨Nat.add_lt_add_left hjlt' d, fun a' ha' => ?_⟩
          rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
          have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
          exact (abstractOver_spec (t := args[k]'(by omega)) (hpt k (by omega))).1
        · rw [substEnv_bvars_rigid_bvar]
          have hnotlt : ¬ (d + j < d) := by omega
          have hsub : d + j - d = j := by omega
          have hren : renBVar d xs.reverse (d + j) = i := by
            dsimp only [BVarId] at i xs hi hjget ⊢
            simp only [renBVar, hnotlt, ↓reduceIte, hsub, hjlt, ↓reduceDIte, hjget]
            omega
          rw [hren]
          congr 1
          refine List.ext_getElem (by simp [hlen]) (fun k h1 h2 => ?_)
          simp only [List.getElem_map]
          have hmem : args[k] ∈ args := List.getElem_mem h2
          exact (abstractOver_spec (t := args[k]) (hpt k h2)).2.1
        · simp only [fmv]
          exact fmvList_eq_of_pointwise d xs args args' hlen (fun k hk => by
            have hmem : args[k] ∈ args := List.getElem_mem hk
            exact (abstractOver_spec (t := args[k]) (hpt k hk)).2.2)
termination_by sizeOf t
where
  -- Helper showing `fmvList args' = fmvList args` from pointwise `fmv` equality.
  fmvList_eq_of_pointwise (d : Nat) (xs : List BVarId) (args args' : List PTerm)
      (hlen : args.length = args'.length)
      (hpt : ∀ i (h : i < args.length), fmv (args'[i]'(by omega)) = fmv args[i]) :
      fmv.fmvList args' = fmv.fmvList args := by
    induction args generalizing args' with
    | nil =>
      cases args' with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons a as ih =>
      cases args' with
      | nil => simp at hlen
      | cons a' as' =>
        simp only [fmv.fmvList]
        have ha : fmv a' = fmv a := hpt 0 (by simp)
        have has := ih as' (by simpa using hlen) (fun j hj => hpt (j + 1) (by simpa using hj))
        rw [ha, has]

/-- `abstractOver` preserves `IsPattern` whenever `t` is a pattern. -/
theorem isPattern_abstractOver {d : Nat} {xs : List BVarId} {t u : PTerm}
    (hp : IsPattern t) (h : abstractOver d xs t = some u) :
    IsPattern u := by
  match t with
  | .lam body =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb', rfl⟩
    simp only [IsPattern] at hp ⊢
    exact isPattern_abstractOver (t := body) hp hb'
  | .rigid (.const c) args =>
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
    simp only [IsPattern, isPatternList_iff]
    intro a' ha'
    rcases List.mem_iff_getElem.mp ha' with ⟨i, hi, rfl⟩
    have hmem : args[i]'(by omega) ∈ args := List.getElem_mem _
    exact isPattern_abstractOver (t := args[i]'(by omega)) (hp _ hmem) (hpt i (by omega))
  | .rigid (.bvar i) args =>
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [abstractOver] at h
    split_ifs at h with hi
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨args', hargs', rfl⟩
      obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
      simp only [IsPattern, isPatternList_iff]
      intro a' ha'
      rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
      have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
      exact isPattern_abstractOver (t := args[k]'(by omega)) (hp _ hmem) (hpt k (by omega))
    · cases hidx : xs.reverse.idxOf? (i - d) with
      | none => simp [hidx] at h
      | some j =>
        simp only [hidx, Option.map_eq_some_iff] at h
        rcases h with ⟨args', hargs', rfl⟩
        obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
        simp only [IsPattern, isPatternList_iff]
        intro a' ha'
        rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
        have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
        exact isPattern_abstractOver (t := args[k]'(by omega)) (hp _ hmem) (hpt k (by omega))
  | .mvar mv args =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    rcases hp with ⟨ys, rfl, hys⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs (ys.map PTerm.bvar) args').mp hargs'
    have hall : ∀ i (hi : i < args'.length),
        ∃ w : BVarId, args'[i] = PTerm.bvar w ∧
          renBVar d xs.reverse w = ys[i]'(by rw [List.length_map] at hlen; omega) := by
      intro i hi
      have hi' : i < (ys.map PTerm.bvar).length := by omega
      have h1 := hpt i hi'
      simp only [List.getElem_map, PTerm.bvar, abstractOver, abstractOver.abstractOverList] at h1
      split_ifs at h1 with hyi
      · simp only [Option.map_some, Option.some.injEq] at h1
        refine ⟨ys[i]'(by simpa using hi'), h1.symm, ?_⟩
        simp [renBVar, hyi]
      · cases hidx : xs.reverse.idxOf? (ys[i]'(by simpa using hi') - d) with
        | none => simp [hidx] at h1
        | some j =>
          simp only [hidx, Option.map_some, Option.some.injEq] at h1
          obtain ⟨hjlt, hjget⟩ := getElem_of_idxOf?_eq_some hidx
          refine ⟨d + j, h1.symm, ?_⟩
          have hnot : ¬ (d + j < d) := by omega
          have hsub : d + j - d = j := by omega
          dsimp only [BVarId] at ys xs hyi hjget ⊢
          simp only [renBVar, hnot, ↓reduceIte, hsub, hjlt, ↓reduceDIte, hjget]
          omega
    have hex : ∃ ws : List BVarId, args' = ws.map PTerm.bvar ∧
        ws.map (renBVar d xs.reverse) = ys := by
      refine ⟨args'.map (fun a => (asBVar a).getD 0), ?_, ?_⟩
      · refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
        obtain ⟨w, hw, _⟩ := hall i h1
        simp [List.getElem_map, hw, asBVar, PTerm.bvar]
      · refine List.ext_getElem (by simpa [List.length_map] using hlen.symm) (fun i h1 h2 => ?_)
        have hi' : i < args'.length := by simpa using h1
        obtain ⟨w, hw, hren⟩ := hall i hi'
        simp [List.getElem_map, hw, asBVar, PTerm.bvar, hren]
    rcases hex with ⟨ws, rfl, hws⟩
    refine ⟨ws, rfl, ?_⟩
    exact List.Nodup.of_map (renBVar d xs.reverse) (hws.symm ▸ hys)
termination_by sizeOf t

/-- `abstractOver` preserves `HasArity ar`. -/
theorem hasArity_abstractOver {ar : MVarId → Nat} {d : Nat} {xs : List BVarId} {t u : PTerm}
    (ha : HasArity ar t) (h : abstractOver d xs t = some u) :
    HasArity ar u := by
  match t with
  | .lam body =>
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb', rfl⟩
    simp only [HasArity] at ha ⊢
    exact hasArity_abstractOver (t := body) ha hb'
  | .rigid (.const c) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
    simp only [HasArity, hasArityList_iff]
    intro a' ha'
    rcases List.mem_iff_getElem.mp ha' with ⟨i, hi, rfl⟩
    have hmem : args[i]'(by omega) ∈ args := List.getElem_mem _
    exact hasArity_abstractOver (t := args[i]'(by omega)) (ha _ hmem) (hpt i (by omega))
  | .rigid (.bvar i) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [abstractOver] at h
    split_ifs at h with hi
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨args', hargs', rfl⟩
      obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
      simp only [HasArity, hasArityList_iff]
      intro a' ha'
      rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
      have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
      exact hasArity_abstractOver (t := args[k]'(by omega)) (ha _ hmem) (hpt k (by omega))
    · cases hidx : xs.reverse.idxOf? (i - d) with
      | none => simp [hidx] at h
      | some j =>
        simp only [hidx, Option.map_eq_some_iff] at h
        rcases h with ⟨args', hargs', rfl⟩
        obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
        simp only [HasArity, hasArityList_iff]
        intro a' ha'
        rcases List.mem_iff_getElem.mp ha' with ⟨k, hk, rfl⟩
        have hmem : args[k]'(by omega) ∈ args := List.getElem_mem _
        exact hasArity_abstractOver (t := args[k]'(by omega)) (ha _ hmem) (hpt k (by omega))
  | .mvar mv args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [abstractOver, Option.map_eq_some_iff] at h
    rcases h with ⟨args', hargs', rfl⟩
    obtain ⟨hlen, hpt⟩ := (abstractOverList_eq_some_iff d xs args args').mp hargs'
    simp only [HasArity, hasArityList_iff]
    refine ⟨hlen.symm.trans ha.1, fun a' ha' => ?_⟩
    rcases List.mem_iff_getElem.mp ha' with ⟨i, hi, rfl⟩
    have hmem : args[i]'(by omega) ∈ args := List.getElem_mem _
    exact hasArity_abstractOver (t := args[i]'(by omega)) (ha.2 _ hmem) (hpt i (by omega))
termination_by sizeOf t

/-- **Backward Uniqueness of `abstractOver` (`abstractOver_substEnv_unique`):**
On a duplicate-free spine `xs`, `abstractOver d xs` is the exact left inverse of
`substEnv d (xs.reverse.map PTerm.bvar)` on all `ClosedAt (d + xs.length)` terms. -/
theorem abstractOver_substEnv_unique {d : Nat} {xs : List BVarId} (hxs : xs.Nodup)
    {u : PTerm} (hc : ClosedAt (d + xs.length) u) :
    abstractOver d xs (substEnv d (xs.reverse.map PTerm.bvar) u) = some u := by
  match u with
  | .lam body =>
    simp only [substEnv, abstractOver]
    have hc' : ClosedAt ((d + 1) + xs.length) body := by
      have : d + 1 + xs.length = d + xs.length + 1 := by omega
      rw [this]; exact hc
    rw [abstractOver_substEnv_unique hxs (u := body) hc']
    rfl
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, abstractOver]
    have hlist : abstractOver.abstractOverList d xs
        (args.map (substEnv d (xs.reverse.map PTerm.bvar))) = some args := by
      rw [abstractOverList_eq_some_iff]
      refine ⟨by simp, fun i hi => ?_⟩
      have hi' : i < args.length := by simpa using hi
      have hmem : args[i] ∈ args := List.getElem_mem hi'
      simp only [List.getElem_map]
      exact abstractOver_substEnv_unique hxs (u := args[i]) (hc _ hmem)
    rw [hlist]; rfl
  | .mvar mv args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, abstractOver]
    have hlist : abstractOver.abstractOverList d xs
        (args.map (substEnv d (xs.reverse.map PTerm.bvar))) = some args := by
      rw [abstractOverList_eq_some_iff]
      refine ⟨by simp, fun i hi => ?_⟩
      have hi' : i < args.length := by simpa using hi
      have hmem : args[i] ∈ args := List.getElem_mem hi'
      simp only [List.getElem_map]
      exact abstractOver_substEnv_unique hxs (u := args[i]) (hc _ hmem)
    rw [hlist]; rfl
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar]
    have hlist : abstractOver.abstractOverList d xs
        (args.map (substEnv d (xs.reverse.map PTerm.bvar))) = some args := by
      rw [abstractOverList_eq_some_iff]
      refine ⟨by simp, fun k hk => ?_⟩
      have hk' : k < args.length := by simpa using hk
      have hmem : args[k] ∈ args := List.getElem_mem hk'
      simp only [List.getElem_map]
      exact abstractOver_substEnv_unique hxs (u := args[k]) (hc.2 _ hmem)
    simp only [abstractOver, renBVar]
    by_cases hi : i < d
    · simp only [hi, ↓reduceIte, hlist]
      rfl
    · dsimp only [BVarId] at i xs hxs hc hi ⊢
      have hlt : i - d < xs.reverse.length := by have := hc.1; simp; omega
      have hnot : ¬ (xs.reverse[i - d] + d < d) := by omega
      have hsub : xs.reverse[i - d] + d - d = xs.reverse[i - d] := by omega
      have hidx : xs.reverse.idxOf? xs.reverse[i - d] = some (i - d) :=
        idxOf?_getElem_of_nodup (List.nodup_reverse.mpr hxs) hlt
      simp only [hi, ↓reduceIte, hlt, ↓reduceDIte, hnot, hsub, hidx, hlist, Option.map_some]
      have hdi : d + (i - d) = i := by omega
      rw [hdi]
termination_by sizeOf u

/-- **Exact Characterization of `abstractOver` Success (`exists_abstractOver_of_freeBVarsIn`):**
`abstractOver d xs t` succeeds whenever `FreeBVarsIn d xs t` holds. -/
theorem exists_abstractOver_of_freeBVarsIn {d : Nat} {xs : List BVarId} {t : PTerm}
    (hf : FreeBVarsIn d xs t) :
    ∃ u : PTerm, abstractOver d xs t = some u := by
  match t with
  | .lam body =>
    simp only [FreeBVarsIn] at hf
    obtain ⟨b', hb'⟩ := exists_abstractOver_of_freeBVarsIn (t := body) hf
    exact ⟨.lam b', by simp [abstractOver, hb']⟩
  | .rigid (.const c) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    obtain ⟨args', hargs'⟩ := list_aux d xs args
      (fun a ha => exists_abstractOver_of_freeBVarsIn (t := a) (hf a ha))
    exact ⟨.rigid (.const c) args', by simp [abstractOver, hargs']⟩
  | .mvar mv args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    obtain ⟨args', hargs'⟩ := list_aux d xs args
      (fun a ha => exists_abstractOver_of_freeBVarsIn (t := a) (hf a ha))
    exact ⟨.mvar mv args', by simp [abstractOver, hargs']⟩
  | .rigid (.bvar i) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    obtain ⟨args', hargs'⟩ := list_aux d xs args
      (fun a ha => exists_abstractOver_of_freeBVarsIn (t := a) (hf.2 a ha))
    by_cases hi : i < d
    · exact ⟨.rigid (.bvar i) args', by simp [abstractOver, hi, hargs']⟩
    · have hmem : i - d ∈ xs := by
        rcases hf.1 with hlt | hm
        · exact absurd hlt hi
        · exact hm
      have his : (xs.reverse.idxOf? (i - d)).isSome :=
        idxOf?_isSome_iff_mem.mpr (List.mem_reverse.mpr hmem)
      rcases Option.isSome_iff_exists.mp his with ⟨j, hj⟩
      exact ⟨.rigid (.bvar (d + j)) args', by simp [abstractOver, hi, hj, hargs']⟩
termination_by sizeOf t
where
  -- Helper lifting pointwise existence to `abstractOverList`.
  list_aux (d : Nat) (xs : List BVarId) (args : List PTerm)
      (ih : ∀ a ∈ args, ∃ u, abstractOver d xs a = some u) :
      ∃ args', abstractOver.abstractOverList d xs args = some args' := by
    induction args with
    | nil => exact ⟨[], rfl⟩
    | cons a as ihas =>
      obtain ⟨a', ha'⟩ := ih a (by simp)
      obtain ⟨as', has'⟩ := ihas (fun b hb => ih b (List.mem_cons_of_mem a hb))
      exact ⟨a' :: as', by simp [abstractOver.abstractOverList, ha', has']⟩

/-- If `substEnv d (xs.reverse.map PTerm.bvar) u₁ = substEnv d (xs.reverse.map PTerm.bvar) u₂`
for `ClosedAt (d + xs.length)` terms `u₁, u₂` and duplicate-free `xs`, then `u₁ = u₂`. -/
theorem substEnv_bvars_injective {d : Nat} {xs : List BVarId} (hxs : xs.Nodup)
    {u₁ u₂ : PTerm} (hc₁ : ClosedAt (d + xs.length) u₁) (hc₂ : ClosedAt (d + xs.length) u₂)
    (heq : substEnv d (xs.reverse.map PTerm.bvar) u₁ =
           substEnv d (xs.reverse.map PTerm.bvar) u₂) : u₁ = u₂ := by
  have h1 := abstractOver_substEnv_unique hxs hc₁
  have h2 := abstractOver_substEnv_unique hxs hc₂
  rw [heq] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- If `mvar F ys` occurs inside `t` (`F ∈ fmv t`), then `termSize (psubst θ t)` is at least
the body size of `θ(F)`. -/
theorem termSize_psubst_ge_of_mem_fmv {arIn arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst arIn arOut θ) {F : MVarId} {bodyF : PTerm}
    (hF : lookupSubst θ F = some (PTerm.lams (arIn F) bodyF))
    {t : PTerm} (ha : HasArity arIn t) (hp : IsPattern t) (hmem : F ∈ fmv t) :
    termSize bodyF ≤ termSize (psubst θ t) := by
  match t with
  | .lam b =>
    have h1 := termSize_psubst_ge_of_mem_fmv hθ hF (t := b) ha hp hmem
    change termSize bodyF ≤ termSize (.lam (psubst θ b))
    simp only [termSize]
    omega
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [fmv, mem_fmvList_iff] at hmem
    rcases hmem with ⟨a, hma, hFa⟩
    have h1 := termSize_psubst_ge_of_mem_fmv hθ hF (t := a) (ha a hma) (hp a hma) hFa
    have h2 : termSize (psubst θ a) < termSize (psubst θ (.rigid hd args)) := by
      simp only [psubst, psubstList_eq_map]
      exact termSize_lt_rigid (List.mem_map_of_mem hma)
    omega
  | .mvar mv args =>
    rcases hp with ⟨xs, rfl, _⟩
    simp only [fmv, fmvList_map_bvar, List.mem_singleton] at hmem
    subst hmem
    have hlen : (xs.map PTerm.bvar).length = arIn F := ha.1
    simp only [psubst, psubstList_eq_map, psubst_map_bvar, hF]
    rw [← hlen, applySpine_lams]
    have hrev : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar :=
      (List.map_reverse).symm
    rw [hrev, termSize_substEnv_bvars]
termination_by sizeOf t

/-- Strict occurs-check size inequality: when `t` is a `lam` or `rigid` term containing `F`,
`termSize bodyF < termSize (psubst θ t)`. -/
theorem termSize_psubst_lt_of_mem_fmv_nonMVar {arIn arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst arIn arOut θ) {F : MVarId} {bodyF : PTerm}
    (hF : lookupSubst θ F = some (PTerm.lams (arIn F) bodyF))
    {t : PTerm} (ha : HasArity arIn t) (hp : IsPattern t) (hmem : F ∈ fmv t)
    (hnon : ∀ mv args, t ≠ .mvar mv args) :
    termSize bodyF < termSize (psubst θ t) := by
  cases t with
  | lam b =>
    have h1 := termSize_psubst_ge_of_mem_fmv hθ hF (t := b) ha hp hmem
    change termSize bodyF < termSize (.lam (psubst θ b))
    simp only [termSize]
    omega
  | rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [fmv, mem_fmvList_iff] at hmem
    rcases hmem with ⟨a, hma, hFa⟩
    have h1 := termSize_psubst_ge_of_mem_fmv hθ hF (t := a) (ha a hma) (hp a hma) hFa
    have h2 : termSize (psubst θ a) < termSize (psubst θ (.rigid hd args)) := by
      simp only [psubst, psubstList_eq_map]
      exact termSize_lt_rigid (List.mem_map_of_mem hma)
    omega
  | mvar mv args => exact absurd rfl (hnon mv args)

end PNP.Miller91PatternSyntaxCore
