/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic

/-!
# Dijkstra (1975) Guarded Command Language Core: Syntax, Operational Semantics, `wp`, and `wlp`

This module formalizes the syntax, demonic operational semantics, and weakest-precondition
predicate-transformer semantics of Edsger W. Dijkstra's Guarded Command Language (`GCL`),
introduced in:

- Edsger W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
  Communications of the ACM 18(8):453–457 (August 1975), `doi:10.1145/360933.360975`.

## Main Definitions and Theorems

1. **Concrete `GCL` syntax (`AExpr`, `BExpr`, `Cmd`):**
   - Program variables `Var := Nat`, stores `State := Var → Nat`, arithmetic expressions
     (`lit`, `var`, `add`, `sub`, `mul`), Boolean guards (`tt`, `ff`, `eq`, `lt`, `le`, `not`,
     `and`, `or`), and the six `GCL` commands: `skip`, `abort`, assignment `x := e`, sequential
     composition `S₁ ; S₂`, demonic guarded alternative `if B₁ → S₁ ▯ ... ▯ B_k → S_k fi`
     (`Cmd.ifFi`), and demonic guarded repetition `do B₁ → S₁ ▯ ... ▯ B_k → S_k od` (`Cmd.doOd`).
   - Structural induction principle `Cmd.ind` over commands with finite guarded branch lists,
     plus syntactic determinism (`IsDeterministic`, requiring mutually exclusive guards).
2. **Demonic big-step operational semantics (`Eval`) and guaranteed termination (`MustTerm`):**
   - `Eval S σ σ'` relates an initial state `σ` to every reachable final state `σ'` under
     nondeterministic branch choices (`abort` and all-false `if ... fi` guards have no outgoing
     transitions).
   - `MustTerm S σ` inductively characterizes guaranteed clean termination from `σ`: every
     possible nondeterministic execution path terminates without hitting `abort`, an all-false
     `if ... fi` guard, or an infinite `do ... od` loop.
   - Sound executable fuel-bounded evaluators `execFirst` (first enabled branch) and `execChoice`
     (explicit branch-index stream) for kernel-checked concrete execution traces.
3. **Weakest precondition (`wp`) and weakest liberal precondition (`wlp`):**
   - `wp S Q` implements Dijkstra's 1975 predicate-transformer equations, with finite-iteration
     approximants `wpDoIter gs Q k` (`H_k(Q)`) satisfying
     `H_{k+1}(Q) = H_0(Q) ∨ wp (if ... fi) (H_k(Q))` and `wp (do ... od) Q = ⋃ k, H_k(Q)`.
   - `wlp S Q` implements the complementary partial-correctness predicate transformer, with
     descending approximants `wlpDoIter gs Q k` (`K_k(Q)`) and `wlp (do ... od) Q = ⋂ k, K_k(Q)`.

## Prior Art and Scope

Prior work on guarded commands and predicate-transformer semantics includes Dijkstra (1975, 1976
*A Discipline of Programming*), Hoare (1969), Back and von Wright's Refinement Calculus, and
mechanizations of `GCL` and `wp`/`wlp` in Isabelle/HOL, Coq, and Lean. This core formalizes
finite-branching `GCL` over natural-number stores with shallow `State → Prop` predicates.
-/

namespace PNP.Dijkstra75

/-! ## Section 1: Variables, States, and Expressions -/

/-- Program variable identifier. -/
abbrev Var := Nat

/-- Program store mapping every variable identifier to a natural number. -/
abbrev State := Var → Nat

/-- Predicate over program states. -/
abbrev Pred := State → Prop

/-- Functional store update setting variable `x` to value `v`. -/
def update (σ : State) (x : Var) (v : Nat) : State :=
  fun y => if y = x then v else σ y

/-- Build a concrete store from an association list (defaulting unassigned variables to `0`). -/
def initState : List (Var × Nat) → State
  | [] => fun _ => 0
  | (x, v) :: rest => update (initState rest) x v

/-- Looking up an updated variable returns the newly written value. -/
@[simp] theorem update_self (σ : State) (x : Var) (v : Nat) :
    update σ x v x = v := by
  simp [update]

/-- Looking up a different variable is unaffected by `update`. -/
@[simp] theorem update_ne (σ : State) {x y : Var} (h : y ≠ x) (v : Nat) :
    update σ x v y = σ y := by
  simp [update, h]

/-- Updating a variable to its current value leaves the store unchanged. -/
theorem update_same (σ : State) (x : Var) :
    update σ x (σ x) = σ := by
  funext y
  by_cases h : y = x
  · subst h; simp [update]
  · simp [update, h]

/-- Overwriting the same variable twice keeps only the outer value. -/
theorem update_shadow (σ : State) (x : Var) (v₁ v₂ : Nat) :
    update (update σ x v₁) x v₂ = update σ x v₂ := by
  funext y
  by_cases h : y = x
  · subst h; simp [update]
  · simp [update, h]

/-- Updates to distinct variables commute. -/
theorem update_comm (σ : State) {x y : Var} (h : x ≠ y) (v₁ v₂ : Nat) :
    update (update σ x v₁) y v₂ = update (update σ y v₂) x v₁ := by
  funext z
  by_cases hzx : z = x
  · subst hzx
    have hxy : z ≠ y := h
    simp [update, hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [update, hzx]
    · simp [update, hzx, hzy]

/-- Arithmetic expressions of the Guarded Command Language. -/
inductive AExpr where
  -- Natural number literal.
  | lit : Nat → AExpr
  -- Variable reference.
  | var : Var → AExpr
  -- Addition.
  | add : AExpr → AExpr → AExpr
  -- Truncated natural-number subtraction.
  | sub : AExpr → AExpr → AExpr
  -- Multiplication.
  | mul : AExpr → AExpr → AExpr
  deriving DecidableEq, Repr

/-- Evaluate an arithmetic expression in store `σ`. -/
def evalAExpr : AExpr → State → Nat
  | .lit n, _ => n
  | .var x, σ => σ x
  | .add e₁ e₂, σ => evalAExpr e₁ σ + evalAExpr e₂ σ
  | .sub e₁ e₂, σ => evalAExpr e₁ σ - evalAExpr e₂ σ
  | .mul e₁ e₂, σ => evalAExpr e₁ σ * evalAExpr e₂ σ

/-- Evaluating a literal returns that literal. -/
@[simp] theorem evalAExpr_lit (n : Nat) (σ : State) : evalAExpr (.lit n) σ = n := rfl

/-- Evaluating a variable reads its value from the store. -/
@[simp] theorem evalAExpr_var (x : Var) (σ : State) : evalAExpr (.var x) σ = σ x := rfl

/-- Evaluating an addition adds the subexpression values. -/
@[simp] theorem evalAExpr_add (e₁ e₂ : AExpr) (σ : State) :
    evalAExpr (.add e₁ e₂) σ = evalAExpr e₁ σ + evalAExpr e₂ σ := rfl

/-- Evaluating a subtraction subtracts the subexpression values. -/
@[simp] theorem evalAExpr_sub (e₁ e₂ : AExpr) (σ : State) :
    evalAExpr (.sub e₁ e₂) σ = evalAExpr e₁ σ - evalAExpr e₂ σ := rfl

/-- Evaluating a multiplication multiplies the subexpression values. -/
@[simp] theorem evalAExpr_mul (e₁ e₂ : AExpr) (σ : State) :
    evalAExpr (.mul e₁ e₂) σ = evalAExpr e₁ σ * evalAExpr e₂ σ := rfl

/-- Boolean guard expressions of the Guarded Command Language. -/
inductive BExpr where
  -- Constant true guard.
  | tt : BExpr
  -- Constant false guard.
  | ff : BExpr
  -- Equality test `e₁ = e₂`.
  | eq : AExpr → AExpr → BExpr
  -- Strict less-than test `e₁ < e₂`.
  | lt : AExpr → AExpr → BExpr
  -- Less-than-or-equal test `e₁ ≤ e₂`.
  | le : AExpr → AExpr → BExpr
  -- Boolean negation.
  | not : BExpr → BExpr
  -- Boolean conjunction.
  | and : BExpr → BExpr → BExpr
  -- Boolean disjunction.
  | or : BExpr → BExpr → BExpr
  deriving DecidableEq, Repr

/-- Derived strict greater-than guard `e₁ > e₂`. -/
def BExpr.gt (e₁ e₂ : AExpr) : BExpr := .lt e₂ e₁

/-- Derived greater-than-or-equal guard `e₁ ≥ e₂`. -/
def BExpr.ge (e₁ e₂ : AExpr) : BExpr := .le e₂ e₁

/-- Derived inequality guard `e₁ ≠ e₂`. -/
def BExpr.ne (e₁ e₂ : AExpr) : BExpr := .not (.eq e₁ e₂)

/-- Evaluate a Boolean guard expression in store `σ`. -/
def evalBExpr : BExpr → State → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq e₁ e₂, σ => decide (evalAExpr e₁ σ = evalAExpr e₂ σ)
  | .lt e₁ e₂, σ => decide (evalAExpr e₁ σ < evalAExpr e₂ σ)
  | .le e₁ e₂, σ => decide (evalAExpr e₁ σ ≤ evalAExpr e₂ σ)
  | .not b, σ => !(evalBExpr b σ)
  | .and b₁ b₂, σ => evalBExpr b₁ σ && evalBExpr b₂ σ
  | .or b₁ b₂, σ => evalBExpr b₁ σ || evalBExpr b₂ σ

/-- `BExpr.tt` always evaluates to `true`. -/
@[simp] theorem evalBExpr_tt (σ : State) : evalBExpr .tt σ = true := rfl

/-- `BExpr.ff` always evaluates to `false`. -/
@[simp] theorem evalBExpr_ff (σ : State) : evalBExpr .ff σ = false := rfl

/-- Equality guard holds iff the two arithmetic expressions have equal values. -/
@[simp] theorem evalBExpr_eq (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (.eq e₁ e₂) σ = true ↔ evalAExpr e₁ σ = evalAExpr e₂ σ := by
  simp [evalBExpr]

/-- Strict less-than guard holds iff the left value is strictly less than the right. -/
@[simp] theorem evalBExpr_lt (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (.lt e₁ e₂) σ = true ↔ evalAExpr e₁ σ < evalAExpr e₂ σ := by
  simp [evalBExpr]

/-- Less-than-or-equal guard holds iff the left value is at most the right. -/
@[simp] theorem evalBExpr_le (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (.le e₁ e₂) σ = true ↔ evalAExpr e₁ σ ≤ evalAExpr e₂ σ := by
  simp [evalBExpr]

/-- Negated guard holds iff the inner guard evaluates to `false`. -/
@[simp] theorem evalBExpr_not (b : BExpr) (σ : State) :
    evalBExpr (.not b) σ = true ↔ evalBExpr b σ = false := by
  cases h : evalBExpr b σ <;> simp [evalBExpr, h]

/-- Conjunctive guard holds iff both subguards hold. -/
@[simp] theorem evalBExpr_and (b₁ b₂ : BExpr) (σ : State) :
    evalBExpr (.and b₁ b₂) σ = true ↔ evalBExpr b₁ σ = true ∧ evalBExpr b₂ σ = true := by
  simp [evalBExpr]

/-- Disjunctive guard holds iff at least one subguard holds. -/
@[simp] theorem evalBExpr_or (b₁ b₂ : BExpr) (σ : State) :
    evalBExpr (.or b₁ b₂) σ = true ↔ evalBExpr b₁ σ = true ∨ evalBExpr b₂ σ = true := by
  simp [evalBExpr]

/-- Derived greater-than guard holds iff the left value is strictly greater than the right. -/
@[simp] theorem evalBExpr_gt (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (BExpr.gt e₁ e₂) σ = true ↔ evalAExpr e₂ σ < evalAExpr e₁ σ := by
  simp [BExpr.gt]

/-- Derived greater-than-or-equal guard holds iff the left value is at least the right. -/
@[simp] theorem evalBExpr_ge (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (BExpr.ge e₁ e₂) σ = true ↔ evalAExpr e₂ σ ≤ evalAExpr e₁ σ := by
  simp [BExpr.ge]

/-- Derived inequality guard holds iff the two values differ. -/
@[simp] theorem evalBExpr_ne (e₁ e₂ : AExpr) (σ : State) :
    evalBExpr (BExpr.ne e₁ e₂) σ = true ↔ evalAExpr e₁ σ ≠ evalAExpr e₂ σ := by
  simp [BExpr.ne, evalBExpr]

/-! ## Section 2: Guarded Command Language (`GCL`) Syntax and Induction -/

/-- Commands of Dijkstra's Guarded Command Language (`GCL`). -/
inductive Cmd where
  -- No-op command `skip`.
  | skip : Cmd
  -- Always-aborting command `abort`.
  | abort : Cmd
  -- Single-variable assignment `x := e`.
  | assign : Var → AExpr → Cmd
  -- Sequential composition `S₁ ; S₂`.
  | seq : Cmd → Cmd → Cmd
  -- Demonic guarded alternative `if B₁ → S₁ ▯ ... ▯ B_k → S_k fi`.
  | ifFi : List (BExpr × Cmd) → Cmd
  -- Demonic guarded repetition `do B₁ → S₁ ▯ ... ▯ B_k → S_k od`.
  | doOd : List (BExpr × Cmd) → Cmd

private theorem sizeOf_lt_of_mem_guards {g : BExpr × Cmd} {gs : List (BExpr × Cmd)}
    (h : g ∈ gs) : sizeOf g.2 < sizeOf gs := by
  induction gs with
  | nil => cases h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · rcases g with ⟨b, S⟩
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega
    · have hlt := ih htl
      simp only [List.cons.sizeOf_spec]
      omega

private theorem sizeOf_lt_ifFi {g : BExpr × Cmd} {gs : List (BExpr × Cmd)}
    (h : g ∈ gs) : sizeOf g.2 < sizeOf (Cmd.ifFi gs) := by
  have h1 := sizeOf_lt_of_mem_guards h
  simp only [Cmd.ifFi.sizeOf_spec]
  omega

private theorem sizeOf_lt_doOd {g : BExpr × Cmd} {gs : List (BExpr × Cmd)}
    (h : g ∈ gs) : sizeOf g.2 < sizeOf (Cmd.doOd gs) := by
  have h1 := sizeOf_lt_of_mem_guards h
  simp only [Cmd.doOd.sizeOf_spec]
  omega

/-- Structural induction principle for `GCL` commands with guarded branch lists. -/
theorem Cmd.ind {P : Cmd → Prop}
    (hSkip : P .skip)
    (hAbort : P .abort)
    (hAssign : ∀ x e, P (.assign x e))
    (hSeq : ∀ S₁ S₂, P S₁ → P S₂ → P (.seq S₁ S₂))
    (hIf : ∀ gs, (∀ g ∈ gs, P g.2) → P (.ifFi gs))
    (hDo : ∀ gs, (∀ g ∈ gs, P g.2) → P (.doOd gs)) :
    ∀ S : Cmd, P S := by
  intro S
  suffices h : ∀ n (T : Cmd), sizeOf T ≤ n → P T from h (sizeOf S) S (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro T hle
    cases T <;> simp at hle
  | succ n ih =>
    intro T hle
    cases T with
    | skip => exact hSkip
    | abort => exact hAbort
    | assign x e => exact hAssign x e
    | seq S₁ S₂ =>
      simp only [Cmd.seq.sizeOf_spec] at hle
      exact hSeq S₁ S₂ (ih S₁ (by omega)) (ih S₂ (by omega))
    | ifFi gs =>
      apply hIf gs
      intro g hg
      have hlt := sizeOf_lt_ifFi hg
      exact ih g.2 (by omega)
    | doOd gs =>
      apply hDo gs
      intro g hg
      have hlt := sizeOf_lt_doOd hg
      exact ih g.2 (by omega)

/-- Disjunction `BB` of all guards in a guarded command list: some branch is enabled in `σ`. -/
def anyGuard (gs : List (BExpr × Cmd)) (σ : State) : Prop :=
  ∃ g ∈ gs, evalBExpr g.1 σ = true

/-- Computable Boolean version of `anyGuard`. -/
def anyGuardBool (gs : List (BExpr × Cmd)) (σ : State) : Bool :=
  gs.any (fun g => evalBExpr g.1 σ)

/-- `anyGuardBool gs σ = true` iff `anyGuard gs σ`. -/
@[simp] theorem anyGuardBool_eq_true_iff (gs : List (BExpr × Cmd)) (σ : State) :
    anyGuardBool gs σ = true ↔ anyGuard gs σ := by
  simp [anyGuardBool, anyGuard]

/-- `anyGuardBool gs σ = false` iff `¬ anyGuard gs σ`. -/
@[simp] theorem anyGuardBool_eq_false_iff (gs : List (BExpr × Cmd)) (σ : State) :
    anyGuardBool gs σ = false ↔ ¬ anyGuard gs σ := by
  rw [← anyGuardBool_eq_true_iff]
  cases anyGuardBool gs σ <;> simp

instance instDecidableAnyGuard (gs : List (BExpr × Cmd)) (σ : State) :
    Decidable (anyGuard gs σ) :=
  decidable_of_iff (anyGuardBool gs σ = true) (anyGuardBool_eq_true_iff gs σ)

/-- Empty guarded list has no enabled guard. -/
@[simp] theorem anyGuard_nil (σ : State) : ¬ anyGuard [] σ := by
  rintro ⟨_, h, _⟩
  cases h

/-- Cons characterization of `anyGuard`. -/
@[simp] theorem anyGuard_cons (g : BExpr × Cmd) (gs : List (BExpr × Cmd)) (σ : State) :
    anyGuard (g :: gs) σ ↔ evalBExpr g.1 σ = true ∨ anyGuard gs σ := by
  simp [anyGuard]

/-- Guards of a guarded command list are pairwise mutually exclusive across all states. -/
def MutuallyExclusiveGuards (gs : List (BExpr × Cmd)) : Prop :=
  gs.Pairwise (fun g₁ g₂ => ∀ σ, ¬ (evalBExpr g₁.1 σ = true ∧ evalBExpr g₂.1 σ = true))

/-- Under mutually exclusive guards, at most one branch in `gs` can be enabled at any state `σ`. -/
theorem MutuallyExclusiveGuards.eq_of_mem_of_true {gs : List (BExpr × Cmd)}
    (hME : MutuallyExclusiveGuards gs) {g₁ g₂ : BExpr × Cmd}
    (h₁ : g₁ ∈ gs) (h₂ : g₂ ∈ gs) {σ : State}
    (hb₁ : evalBExpr g₁.1 σ = true) (hb₂ : evalBExpr g₂.1 σ = true) :
    g₁ = g₂ := by
  induction gs with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [MutuallyExclusiveGuards, List.pairwise_cons] at hME
    rcases hME with ⟨hHd, hTl⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact False.elim (hHd g₂ h₂' σ ⟨hb₁, hb₂⟩)
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact False.elim (hHd g₁ h₁' σ ⟨hb₂, hb₁⟩)
      · exact ih hTl h₁' h₂'

/-- Syntactic determinism: every `if ... fi` and `do ... od` has mutually exclusive guards
and deterministic branch bodies. -/
def IsDeterministic : Cmd → Prop
  | .skip => True
  | .abort => True
  | .assign _ _ => True
  | .seq S₁ S₂ => IsDeterministic S₁ ∧ IsDeterministic S₂
  | .ifFi gs =>
      MutuallyExclusiveGuards gs ∧
        ∀ (g : BExpr × Cmd), (h : g ∈ gs) → IsDeterministic g.2
  | .doOd gs =>
      MutuallyExclusiveGuards gs ∧
        ∀ (g : BExpr × Cmd), (h : g ∈ gs) → IsDeterministic g.2
termination_by S => sizeOf S
decreasing_by
  all_goals first | exact sizeOf_lt_ifFi ‹_› | exact sizeOf_lt_doOd ‹_› | decreasing_tactic

/-- `skip` is deterministic. -/
@[simp] theorem isDeterministic_skip : IsDeterministic .skip ↔ True := by
  simp [IsDeterministic]

/-- `abort` is deterministic. -/
@[simp] theorem isDeterministic_abort : IsDeterministic .abort ↔ True := by
  simp [IsDeterministic]

/-- Assignment is deterministic. -/
@[simp] theorem isDeterministic_assign (x : Var) (e : AExpr) :
    IsDeterministic (.assign x e) ↔ True := by
  simp [IsDeterministic]

/-- Sequential composition is deterministic iff both components are deterministic. -/
@[simp] theorem isDeterministic_seq (S₁ S₂ : Cmd) :
    IsDeterministic (.seq S₁ S₂) ↔ IsDeterministic S₁ ∧ IsDeterministic S₂ := by
  simp [IsDeterministic]

/-- Guarded alternative is deterministic iff its guards are mutually exclusive and all bodies are. -/
@[simp] theorem isDeterministic_ifFi (gs : List (BExpr × Cmd)) :
    IsDeterministic (.ifFi gs) ↔
      MutuallyExclusiveGuards gs ∧ ∀ g ∈ gs, IsDeterministic g.2 := by
  rw [IsDeterministic]

/-- Guarded repetition is deterministic iff its guards are mutually exclusive and all bodies are. -/
@[simp] theorem isDeterministic_doOd (gs : List (BExpr × Cmd)) :
    IsDeterministic (.doOd gs) ↔
      MutuallyExclusiveGuards gs ∧ ∀ g ∈ gs, IsDeterministic g.2 := by
  rw [IsDeterministic]

/-! ## Section 3: Demonic Relational Big-Step Operational Semantics and `MustTerm` -/

/-- Big-step relational operational semantics `Eval S σ σ'`: command `S` can execute cleanly
from initial state `σ` to final state `σ'` under some nondeterministic sequence of enabled
branch choices. Commands `abort` and `if ... fi` with all guards false produce no transitions. -/
inductive Eval : Cmd → State → State → Prop
  -- `skip` leaves the state unchanged.
  | skip {σ : State} : Eval .skip σ σ
  -- `x := e` updates `x` to the value of `e` in `σ`.
  | assign {x : Var} {e : AExpr} {σ : State} :
      Eval (.assign x e) σ (update σ x (evalAExpr e σ))
  -- Sequential composition runs `S₁` then `S₂`.
  | seq {S₁ S₂ : Cmd} {σ σ₁ σ₂ : State} :
      Eval S₁ σ σ₁ → Eval S₂ σ₁ σ₂ → Eval (.seq S₁ S₂) σ σ₂
  -- `if ... fi` executes any branch whose guard holds in `σ`.
  | ifFi {gs : List (BExpr × Cmd)} {g : BExpr × Cmd} {σ σ' : State} :
      g ∈ gs → evalBExpr g.1 σ = true → Eval g.2 σ σ' → Eval (.ifFi gs) σ σ'
  -- `do ... od` terminates immediately when all guards are false.
  | doOd_done {gs : List (BExpr × Cmd)} {σ : State} :
      ¬ anyGuard gs σ → Eval (.doOd gs) σ σ
  -- `do ... od` executes an enabled branch and repeats.
  | doOd_step {gs : List (BExpr × Cmd)} {g : BExpr × Cmd} {σ σ₁ σ₂ : State} :
      g ∈ gs → evalBExpr g.1 σ = true → Eval g.2 σ σ₁ →
      Eval (.doOd gs) σ₁ σ₂ → Eval (.doOd gs) σ σ₂

/-- Inversion for `Eval .skip`. -/
@[simp] theorem eval_skip_iff (σ σ' : State) : Eval .skip σ σ' ↔ σ' = σ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .skip

/-- `abort` has no terminating operational transitions. -/
@[simp] theorem eval_abort_iff (σ σ' : State) : Eval .abort σ σ' ↔ False := by
  constructor
  · intro h; cases h
  · intro h; exact False.elim h

/-- Inversion for `Eval (.assign x e)`. -/
@[simp] theorem eval_assign_iff (x : Var) (e : AExpr) (σ σ' : State) :
    Eval (.assign x e) σ σ' ↔ σ' = update σ x (evalAExpr e σ) := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .assign

/-- Inversion for `Eval (.seq S₁ S₂)`. -/
theorem eval_seq_iff (S₁ S₂ : Cmd) (σ σ₂ : State) :
    Eval (.seq S₁ S₂) σ σ₂ ↔ ∃ σ₁, Eval S₁ σ σ₁ ∧ Eval S₂ σ₁ σ₂ := by
  constructor
  · intro h; cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨σ₁, h₁, h₂⟩; exact .seq h₁ h₂

/-- Inversion for `Eval (.ifFi gs)`. -/
theorem eval_ifFi_iff (gs : List (BExpr × Cmd)) (σ σ' : State) :
    Eval (.ifFi gs) σ σ' ↔
      ∃ g ∈ gs, evalBExpr g.1 σ = true ∧ Eval g.2 σ σ' := by
  constructor
  · intro h; cases h with | ifFi hg hb he => exact ⟨_, hg, hb, he⟩
  · rintro ⟨g, hg, hb, he⟩; exact .ifFi hg hb he

/-- Inversion for `Eval (.doOd gs)`. -/
theorem eval_doOd_iff (gs : List (BExpr × Cmd)) (σ σ₂ : State) :
    Eval (.doOd gs) σ σ₂ ↔
      (¬ anyGuard gs σ ∧ σ₂ = σ) ∨
        ∃ g ∈ gs, evalBExpr g.1 σ = true ∧ ∃ σ₁, Eval g.2 σ σ₁ ∧ Eval (.doOd gs) σ₁ σ₂ := by
  constructor
  · intro h
    cases h with
    | doOd_done hno => exact Or.inl ⟨hno, rfl⟩
    | doOd_step hg hb h1 h2 => exact Or.inr ⟨_, hg, hb, _, h1, h2⟩
  · rintro (⟨hno, rfl⟩ | ⟨g, hg, hb, σ₁, h1, h2⟩)
    · exact .doOd_done hno
    · exact .doOd_step hg hb h1 h2

/-- When no loop guard holds, `do ... od` terminates immediately in the same state. -/
theorem eval_doOd_of_not_anyGuard {gs : List (BExpr × Cmd)} {σ σ' : State}
    (hno : ¬ anyGuard gs σ) :
    Eval (.doOd gs) σ σ' ↔ σ' = σ := by
  rw [eval_doOd_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨g, hg, hb, _⟩)
    · rfl
    · exact False.elim (hno ⟨g, hg, hb⟩)
  · rintro rfl; exact Or.inl ⟨hno, rfl⟩

/-- Every terminating execution of a `do ... od` loop ends in a state where all guards are false. -/
theorem eval_doOd_not_anyGuard {gs : List (BExpr × Cmd)} {σ σ' : State}
    (h : Eval (.doOd gs) σ σ') : ¬ anyGuard gs σ' := by
  suffices aux : ∀ S s s', Eval S s s' → S = .doOd gs → ¬ anyGuard gs s' from aux _ _ _ h rfl
  intro S s s' he
  induction he with
  | doOd_done hno => intro hEq; cases hEq; exact hno
  | doOd_step _ _ _ _ _ ih₂ => intro hEq; exact ih₂ hEq
  | _ => intro hEq; cases hEq

/-- Every syntactically deterministic `GCL` command has a functional (at-most-one-output)
big-step operational relation. -/
theorem eval_deterministic {S : Cmd} (hDet : IsDeterministic S) {σ σ₁ σ₂ : State}
    (h₁ : Eval S σ σ₁) (h₂ : Eval S σ σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | skip => cases h₂; rfl
  | assign => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    rw [isDeterministic_seq] at hDet
    cases h₂ with
    | seq h₂a h₂b =>
      have hmid := ih₁ hDet.1 h₂a
      subst hmid
      exact ih₂ hDet.2 h₂b
  | ifFi hg₁ hb₁ _ ih =>
    rw [isDeterministic_ifFi] at hDet
    cases h₂ with
    | ifFi hg₂ hb₂ h₂e =>
      have hEq := hDet.1.eq_of_mem_of_true hg₁ hg₂ hb₁ hb₂
      subst hEq
      exact ih (hDet.2 _ hg₁) h₂e
  | doOd_done hno =>
    cases h₂ with
    | doOd_done _ => rfl
    | doOd_step hg₂ hb₂ _ _ => exact False.elim (hno ⟨_, hg₂, hb₂⟩)
  | doOd_step hg₁ hb₁ _ _ ih₁ ih₂ =>
    have hDet' := hDet
    rw [isDeterministic_doOd] at hDet
    cases h₂ with
    | doOd_done hno => exact False.elim (hno ⟨_, hg₁, hb₁⟩)
    | doOd_step hg₂ hb₂ h₂a h₂b =>
      have hEq := hDet.1.eq_of_mem_of_true hg₁ hg₂ hb₁ hb₂
      subst hEq
      have hmid := ih₁ (hDet.2 _ hg₁) h₂a
      subst hmid
      exact ih₂ hDet' h₂b

/-- Guaranteed demonic termination and non-abortion `MustTerm S σ`: every nondeterministic
choice sequence starting from `σ` terminates cleanly without hitting `abort`, an all-false
`if ... fi` guard, or an infinite `do ... od` loop. -/
inductive MustTerm : Cmd → State → Prop
  -- `skip` always terminates cleanly.
  | skip {σ : State} : MustTerm .skip σ
  -- Assignments always terminate cleanly.
  | assign {x : Var} {e : AExpr} {σ : State} : MustTerm (.assign x e) σ
  -- `S₁ ; S₂` must terminate if `S₁` must terminate and every outcome of `S₁` makes `S₂` terminate.
  | seq {S₁ S₂ : Cmd} {σ : State} :
      MustTerm S₁ σ →
      (∀ σ₁, Eval S₁ σ σ₁ → MustTerm S₂ σ₁) →
      MustTerm (.seq S₁ S₂) σ
  -- `if ... fi` must terminate if some guard holds and every enabled branch must terminate.
  | ifFi {gs : List (BExpr × Cmd)} {σ : State} :
      anyGuard gs σ →
      (∀ g ∈ gs, evalBExpr g.1 σ = true → MustTerm g.2 σ) →
      MustTerm (.ifFi gs) σ
  -- `do ... od` terminates immediately when all guards are false.
  | doOd_done {gs : List (BExpr × Cmd)} {σ : State} :
      ¬ anyGuard gs σ → MustTerm (.doOd gs) σ
  -- `do ... od` must terminate when every enabled branch terminates and keeps the loop terminating.
  | doOd_step {gs : List (BExpr × Cmd)} {σ : State} :
      anyGuard gs σ →
      (∀ g ∈ gs, evalBExpr g.1 σ = true → MustTerm g.2 σ) →
      (∀ g ∈ gs, evalBExpr g.1 σ = true → ∀ σ₁, Eval g.2 σ σ₁ → MustTerm (.doOd gs) σ₁) →
      MustTerm (.doOd gs) σ

/-- `skip` satisfies `MustTerm` in every state. -/
@[simp] theorem mustTerm_skip_iff (σ : State) : MustTerm .skip σ ↔ True :=
  ⟨fun _ => trivial, fun _ => .skip⟩

/-- `abort` never satisfies `MustTerm`. -/
@[simp] theorem mustTerm_abort_iff (σ : State) : MustTerm .abort σ ↔ False :=
  ⟨fun h => (by cases h), fun h => False.elim h⟩

/-- Assignments satisfy `MustTerm` in every state. -/
@[simp] theorem mustTerm_assign_iff (x : Var) (e : AExpr) (σ : State) :
    MustTerm (.assign x e) σ ↔ True :=
  ⟨fun _ => trivial, fun _ => .assign⟩

/-- Inversion for `MustTerm (.seq S₁ S₂)`. -/
theorem mustTerm_seq_iff (S₁ S₂ : Cmd) (σ : State) :
    MustTerm (.seq S₁ S₂) σ ↔
      MustTerm S₁ σ ∧ ∀ σ₁, Eval S₁ σ σ₁ → MustTerm S₂ σ₁ := by
  constructor
  · intro h; cases h with | seq h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .seq h₁ h₂

/-- Inversion for `MustTerm (.ifFi gs)`. -/
theorem mustTerm_ifFi_iff (gs : List (BExpr × Cmd)) (σ : State) :
    MustTerm (.ifFi gs) σ ↔
      anyGuard gs σ ∧ ∀ g ∈ gs, evalBExpr g.1 σ = true → MustTerm g.2 σ := by
  constructor
  · intro h; cases h with | ifFi hA hB => exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩; exact .ifFi hA hB

/-- Inversion for `MustTerm (.doOd gs)`. -/
theorem mustTerm_doOd_iff (gs : List (BExpr × Cmd)) (σ : State) :
    MustTerm (.doOd gs) σ ↔
      ¬ anyGuard gs σ ∨
        (anyGuard gs σ ∧ ∀ g ∈ gs, evalBExpr g.1 σ = true →
          MustTerm g.2 σ ∧ ∀ σ₁, Eval g.2 σ σ₁ → MustTerm (.doOd gs) σ₁) := by
  constructor
  · intro h
    cases h with
    | doOd_done hno => exact Or.inl hno
    | doOd_step hA hB₁ hB₂ => exact Or.inr ⟨hA, fun g hg hb => ⟨hB₁ g hg hb, hB₂ g hg hb⟩⟩
  · rintro (hno | ⟨hA, hB⟩)
    · exact .doOd_done hno
    · exact .doOd_step hA (fun g hg hb => (hB g hg hb).1) (fun g hg hb => (hB g hg hb).2)

/-- Operational counterpart of Dijkstra's Law of the Excluded Miracle: every state satisfying
`MustTerm S σ` has at least one terminating execution `Eval S σ σ'`. -/
theorem mustTerm_exists_eval {S : Cmd} {σ : State} (h : MustTerm S σ) :
    ∃ σ', Eval S σ σ' := by
  induction h with
  | skip => exact ⟨_, .skip⟩
  | assign => exact ⟨_, .assign⟩
  | seq _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, h₁⟩
    rcases ih₂ σ₁ h₁ with ⟨σ₂, h₂⟩
    exact ⟨σ₂, .seq h₁ h₂⟩
  | ifFi hA _ ih =>
    rcases hA with ⟨g, hg, hb⟩
    rcases ih g hg hb with ⟨σ', he⟩
    exact ⟨σ', .ifFi hg hb he⟩
  | doOd_done hno => exact ⟨_, .doOd_done hno⟩
  | doOd_step hA _ _ ih₁ ih₂ =>
    rcases hA with ⟨g, hg, hb⟩
    rcases ih₁ g hg hb with ⟨σ₁, h₁⟩
    rcases ih₂ g hg hb σ₁ h₁ with ⟨σ₂, h₂⟩
    exact ⟨σ₂, .doOd_step hg hb h₁ h₂⟩

/-! ## Section 4: Executable Fuel-Bounded Evaluators for Concrete Traces -/

/-- Find the first enabled branch in a guarded command list. -/
def firstEnabled (gs : List (BExpr × Cmd)) (σ : State) : Option (BExpr × Cmd) :=
  gs.find? (fun g => evalBExpr g.1 σ)

/-- If `firstEnabled gs σ = some g`, then `g ∈ gs` and `evalBExpr g.1 σ = true`. -/
theorem firstEnabled_some {gs : List (BExpr × Cmd)} {σ : State} {g : BExpr × Cmd}
    (h : firstEnabled gs σ = some g) :
    g ∈ gs ∧ evalBExpr g.1 σ = true := by
  unfold firstEnabled at h
  exact ⟨List.mem_of_find?_eq_some h,
    List.find?_some (p := fun (g : BExpr × Cmd) => evalBExpr g.1 σ) h⟩

/-- Fuel-bounded executable interpreter selecting the first enabled guard at every
`if ... fi` and `do ... od` decision point. -/
def execFirst : Nat → Cmd → State → Option State
  | 0, _, _ => none
  | _ + 1, .skip, σ => some σ
  | _ + 1, .abort, _ => none
  | _ + 1, .assign x e, σ => some (update σ x (evalAExpr e σ))
  | n + 1, .seq S₁ S₂, σ =>
      match execFirst n S₁ σ with
      | none => none
      | some σ₁ => execFirst n S₂ σ₁
  | n + 1, .ifFi gs, σ =>
      match firstEnabled gs σ with
      | none => none
      | some g => execFirst n g.2 σ
  | n + 1, .doOd gs, σ =>
      match firstEnabled gs σ with
      | none => some σ
      | some g =>
          match execFirst n g.2 σ with
          | none => none
          | some σ₁ => execFirst n (.doOd gs) σ₁

/-- Soundness of `execFirst`: every successful fuel-bounded trace witnesses `Eval S σ σ'`. -/
theorem execFirst_sound : ∀ {fuel : Nat} {S : Cmd} {σ σ' : State},
    execFirst fuel S σ = some σ' → Eval S σ σ'
  | 0, _, _, _, h => by cases h
  | _ + 1, .skip, _, _, h => by
    simp [execFirst] at h
    subst h
    exact .skip
  | _ + 1, .abort, _, _, h => by cases h
  | _ + 1, .assign _ _, _, _, h => by
    simp [execFirst] at h
    subst h
    exact .assign
  | n + 1, .seq S₁ S₂, σ, σ', h => by
    simp only [execFirst] at h
    cases h₁ : execFirst n S₁ σ with
    | none => simp [h₁] at h
    | some σ₁ =>
      simp only [h₁] at h
      exact .seq (execFirst_sound h₁) (execFirst_sound h)
  | n + 1, .ifFi gs, σ, σ', h => by
    simp only [execFirst] at h
    cases hf : firstEnabled gs σ with
    | none => simp [hf] at h
    | some g =>
      simp only [hf] at h
      rcases firstEnabled_some hf with ⟨hg, hb⟩
      exact .ifFi hg hb (execFirst_sound h)
  | n + 1, .doOd gs, σ, σ', h => by
    simp only [execFirst] at h
    cases hf : firstEnabled gs σ with
    | none =>
      simp only [hf, Option.some.injEq] at h
      subst h
      apply Eval.doOd_done
      rintro ⟨g, hg, hb⟩
      have hnone : gs.find? (fun g => evalBExpr g.1 σ) = none := hf
      have hfalse := List.find?_eq_none.mp hnone g hg
      exact hfalse hb
    | some g =>
      simp only [hf] at h
      rcases firstEnabled_some hf with ⟨hg, hb⟩
      cases h₁ : execFirst n g.2 σ with
      | none => simp [h₁] at h
      | some σ₁ =>
        simp only [h₁] at h
        exact .doOd_step hg hb (execFirst_sound h₁) (execFirst_sound h)

/-- Choice-guided fuel-bounded executable interpreter consuming explicit 0-based branch
indices from `choices` at each `if ... fi` and `do ... od` decision point. -/
def execChoice : Nat → List Nat → Cmd → State → Option (State × List Nat)
  | 0, _, _, _ => none
  | _ + 1, cs, .skip, σ => some (σ, cs)
  | _ + 1, _, .abort, _ => none
  | _ + 1, cs, .assign x e, σ => some (update σ x (evalAExpr e σ), cs)
  | n + 1, cs, .seq S₁ S₂, σ =>
      match execChoice n cs S₁ σ with
      | none => none
      | some (σ₁, cs₁) => execChoice n cs₁ S₂ σ₁
  | _ + 1, [], .ifFi _, _ => none
  | n + 1, i :: cs, .ifFi gs, σ =>
      match gs[i]? with
      | none => none
      | some g =>
          if evalBExpr g.1 σ then execChoice n cs g.2 σ else none
  | n + 1, cs, .doOd gs, σ =>
      if anyGuardBool gs σ then
        match cs with
        | [] => none
        | i :: cs' =>
            match gs[i]? with
            | none => none
            | some g =>
                if evalBExpr g.1 σ then
                  match execChoice n cs' g.2 σ with
                  | none => none
                  | some (σ₁, cs₁) => execChoice n cs₁ (.doOd gs) σ₁
                else none
      else
        some (σ, cs)

/-- Soundness of `execChoice`: any accepted explicit choice trace witnesses `Eval S σ σ'`. -/
theorem execChoice_sound : ∀ {fuel : Nat} {cs cs' : List Nat} {S : Cmd} {σ σ' : State},
    execChoice fuel cs S σ = some (σ', cs') → Eval S σ σ'
  | 0, _, _, _, _, _, h => by cases h
  | _ + 1, _, _, .skip, _, _, h => by
    simp [execChoice] at h
    rcases h with ⟨rfl, _⟩
    exact .skip
  | _ + 1, _, _, .abort, _, _, h => by cases h
  | _ + 1, _, _, .assign _ _, _, _, h => by
    simp [execChoice] at h
    rcases h with ⟨rfl, _⟩
    exact .assign
  | n + 1, cs, cs', .seq S₁ S₂, σ, σ', h => by
    simp only [execChoice] at h
    cases h₁ : execChoice n cs S₁ σ with
    | none => simp [h₁] at h
    | some p =>
      simp only [h₁] at h
      exact .seq (execChoice_sound h₁) (execChoice_sound h)
  | _ + 1, [], _, .ifFi _, _, _, h => by cases h
  | n + 1, i :: cs, cs', .ifFi gs, σ, σ', h => by
    simp only [execChoice] at h
    cases hget : gs[i]? with
    | none => simp [hget] at h
    | some g =>
      simp only [hget] at h
      cases hb : evalBExpr g.1 σ with
      | false => simp [hb] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact .ifFi (List.mem_of_getElem? hget) hb (execChoice_sound h)
  | n + 1, cs, cs', .doOd gs, σ, σ', h => by
    simp only [execChoice] at h
    cases ha : anyGuardBool gs σ with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact .doOd_done ((anyGuardBool_eq_false_iff gs σ).mp ha)
    | true =>
      simp only [ha, ↓reduceIte] at h
      cases cs with
      | nil => cases h
      | cons i csRest =>
        simp only at h
        cases hget : gs[i]? with
        | none => simp [hget] at h
        | some g =>
          simp only [hget] at h
          cases hb : evalBExpr g.1 σ with
          | false => simp [hb] at h
          | true =>
            simp only [hb, ↓reduceIte] at h
            cases h₁ : execChoice n csRest g.2 σ with
            | none => simp [h₁] at h
            | some p =>
              simp only [h₁] at h
              exact .doOd_step (List.mem_of_getElem? hget) hb
                (execChoice_sound h₁) (execChoice_sound h)

/-! ## Section 5: Predicate Combinators and Dijkstra's `wp` / `wlp` Transformers -/

/-- Predicate entailment `P ⊆ Q` (pointwise implication). -/
def Pred.entails (P Q : Pred) : Prop :=
  ∀ σ, P σ → Q σ

/-- Always-false predicate `⊥`. -/
def Pred.false : Pred := fun _ => False

/-- Always-true predicate `⊤`. -/
def Pred.true : Pred := fun _ => True

/-- Pointwise conjunction of two state predicates. -/
def Pred.and (P Q : Pred) : Pred := fun σ => P σ ∧ Q σ

/-- Pointwise disjunction of two state predicates. -/
def Pred.or (P Q : Pred) : Pred := fun σ => P σ ∨ Q σ

/-- Pointwise negation of a state predicate. -/
def Pred.not (P : Pred) : Pred := fun σ => ¬ P σ

/-- Countable union (supremum) of an indexed family of state predicates. -/
def Pred.iSup (F : Nat → Pred) : Pred := fun σ => ∃ n, F n σ

/-- Countable intersection (infimum) of an indexed family of state predicates. -/
def Pred.iInf (F : Nat → Pred) : Pred := fun σ => ∀ n, F n σ

/-- An ascending `ω`-chain of state predicates (`P_0 ⊆ P_1 ⊆ ...`). -/
def IsAscendingChain (F : Nat → Pred) : Prop :=
  ∀ n σ, F n σ → F (n + 1) σ

/-- Ascending chains are monotone across any `m ≤ n`. -/
theorem IsAscendingChain.mono {F : Nat → Pred} (hF : IsAscendingChain F)
    {m n : Nat} (hmn : m ≤ n) {σ : State} (hm : F m σ) : F n σ := by
  induction hmn with
  | refl => exact hm
  | step _ ih => exact hF _ σ ih

/-- Parameterized `H_k` loop iteration used to define `wp (.doOd gs)` cleanly. -/
def doIterFrom (step : Pred → Pred) (gs : List (BExpr × Cmd)) (Q : Pred) : Nat → Pred
  | 0 => fun σ => ¬ anyGuard gs σ ∧ Q σ
  | k + 1 => fun σ =>
      (¬ anyGuard gs σ ∧ Q σ) ∨
        (anyGuard gs σ ∧ step (doIterFrom step gs Q k) σ)

/-- Parameterized `K_k` loop coiteration used to define `wlp (.doOd gs)` cleanly. -/
def wlpDoIterFrom (step : Pred → Pred) (gs : List (BExpr × Cmd)) (Q : Pred) : Nat → Pred
  | 0 => fun _ => True
  | k + 1 => fun σ =>
      (¬ anyGuard gs σ → Q σ) ∧ step (wlpDoIterFrom step gs Q k) σ

/-- Dijkstra's weakest precondition predicate transformer `wp S Q`: the weakest predicate on
initial states guaranteeing clean termination of `S` in a final state satisfying `Q`. -/
def wp : Cmd → Pred → Pred
  | .skip, Q => Q
  | .abort, _ => fun _ => False
  | .assign x e, Q => fun σ => Q (update σ x (evalAExpr e σ))
  | .seq S₁ S₂, Q => wp S₁ (wp S₂ Q)
  | .ifFi gs, Q => fun σ =>
      anyGuard gs σ ∧
        ∀ (g : BExpr × Cmd), (h : g ∈ gs) → evalBExpr g.1 σ = true → wp g.2 Q σ
  | .doOd gs, Q => fun σ =>
      ∃ k : Nat,
        doIterFrom
          (fun R σ' =>
            ∀ (g : BExpr × Cmd), (h : g ∈ gs) → evalBExpr g.1 σ' = true → wp g.2 R σ')
          gs Q k σ
termination_by S => sizeOf S
decreasing_by
  all_goals first | exact sizeOf_lt_ifFi ‹_› | exact sizeOf_lt_doOd ‹_› | decreasing_tactic

/-- Dijkstra's `k`-th finite-iteration approximant `H_k(Q)` for `do gs od`. -/
def wpDoIter (gs : List (BExpr × Cmd)) (Q : Pred) : Nat → Pred
  | 0 => fun σ => ¬ anyGuard gs σ ∧ Q σ
  | k + 1 => fun σ =>
      (¬ anyGuard gs σ ∧ Q σ) ∨
        (anyGuard gs σ ∧ ∀ g ∈ gs, evalBExpr g.1 σ = true → wp g.2 (wpDoIter gs Q k) σ)

private theorem doIterFrom_eq_wpDoIter (gs : List (BExpr × Cmd)) (Q : Pred) :
    ∀ k σ,
      doIterFrom
        (fun R σ' => ∀ (g : BExpr × Cmd), g ∈ gs → evalBExpr g.1 σ' = true → wp g.2 R σ')
        gs Q k σ ↔ wpDoIter gs Q k σ
  | 0, _ => Iff.rfl
  | k + 1, σ => by
    have hEq :
        doIterFrom
          (fun R σ' => ∀ (g : BExpr × Cmd), g ∈ gs → evalBExpr g.1 σ' = true → wp g.2 R σ')
          gs Q k = wpDoIter gs Q k := by
      funext s
      exact propext (doIterFrom_eq_wpDoIter gs Q k s)
    dsimp only [doIterFrom, wpDoIter]
    rw [hEq]

/-- Weakest precondition of `skip`. -/
@[simp] theorem wp_skip (Q : Pred) (σ : State) : wp .skip Q σ ↔ Q σ := by
  simp [wp]

/-- Weakest precondition of `abort` (always `False`). -/
@[simp] theorem wp_abort (Q : Pred) (σ : State) : wp .abort Q σ ↔ False := by
  simp [wp]

/-- Weakest precondition of assignment `x := e` (substitution `Q[e/x]`). -/
@[simp] theorem wp_assign (x : Var) (e : AExpr) (Q : Pred) (σ : State) :
    wp (.assign x e) Q σ ↔ Q (update σ x (evalAExpr e σ)) := by
  simp [wp]

/-- Weakest precondition of sequential composition `S₁ ; S₂`. -/
@[simp] theorem wp_seq (S₁ S₂ : Cmd) (Q : Pred) (σ : State) :
    wp (.seq S₁ S₂) Q σ ↔ wp S₁ (wp S₂ Q) σ := by
  simp [wp]

/-- Weakest precondition of guarded alternative `if ... fi` (Dijkstra 1975 §2). -/
@[simp] theorem wp_ifFi (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wp (.ifFi gs) Q σ ↔
      anyGuard gs σ ∧ ∀ g ∈ gs, evalBExpr g.1 σ = true → wp g.2 Q σ := by
  rw [wp]

/-- Base case `H_0(Q) = ¬BB ∧ Q` of Dijkstra's loop iteration. -/
@[simp] theorem wpDoIter_zero (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wpDoIter gs Q 0 σ ↔ ¬ anyGuard gs σ ∧ Q σ := Iff.rfl

/-- Step equation `H_{k+1}(Q) = H_0(Q) ∨ wp (if ... fi) (H_k(Q))` (Dijkstra 1975 §2). -/
theorem wpDoIter_succ (gs : List (BExpr × Cmd)) (Q : Pred) (k : Nat) (σ : State) :
    wpDoIter gs Q (k + 1) σ ↔
      wpDoIter gs Q 0 σ ∨ wp (.ifFi gs) (wpDoIter gs Q k) σ := by
  simp [wpDoIter, wp_ifFi]

/-- Weakest precondition of guarded repetition `do ... od`: `wp (do ... od) Q = ⋃ k, H_k(Q)`. -/
theorem wp_doOd (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wp (.doOd gs) Q σ ↔ ∃ k : Nat, wpDoIter gs Q k σ := by
  rw [wp]
  exact exists_congr (fun k => doIterFrom_eq_wpDoIter gs Q k σ)

/-- Weakest liberal precondition `wlp S Q`: the weakest predicate on initial states guaranteeing
that every terminating execution of `S` ends in a state satisfying `Q` (partial correctness). -/
def wlp : Cmd → Pred → Pred
  | .skip, Q => Q
  | .abort, _ => fun _ => True
  | .assign x e, Q => fun σ => Q (update σ x (evalAExpr e σ))
  | .seq S₁ S₂, Q => wlp S₁ (wlp S₂ Q)
  | .ifFi gs, Q => fun σ =>
      ∀ (g : BExpr × Cmd), (h : g ∈ gs) → evalBExpr g.1 σ = true → wlp g.2 Q σ
  | .doOd gs, Q => fun σ =>
      ∀ k : Nat,
        wlpDoIterFrom
          (fun R σ' =>
            ∀ (g : BExpr × Cmd), (h : g ∈ gs) → evalBExpr g.1 σ' = true → wlp g.2 R σ')
          gs Q k σ
termination_by S => sizeOf S
decreasing_by
  all_goals first | exact sizeOf_lt_ifFi ‹_› | exact sizeOf_lt_doOd ‹_› | decreasing_tactic

/-- The `k`-th descending partial-correctness approximant `K_k(Q)` for `do gs od`. -/
def wlpDoIter (gs : List (BExpr × Cmd)) (Q : Pred) : Nat → Pred
  | 0 => fun _ => True
  | k + 1 => fun σ =>
      (¬ anyGuard gs σ → Q σ) ∧
        ∀ g ∈ gs, evalBExpr g.1 σ = true → wlp g.2 (wlpDoIter gs Q k) σ

private theorem wlpDoIterFrom_eq_wlpDoIter (gs : List (BExpr × Cmd)) (Q : Pred) :
    ∀ k σ,
      wlpDoIterFrom
        (fun R σ' => ∀ (g : BExpr × Cmd), g ∈ gs → evalBExpr g.1 σ' = true → wlp g.2 R σ')
        gs Q k σ ↔ wlpDoIter gs Q k σ
  | 0, _ => Iff.rfl
  | k + 1, σ => by
    have hEq :
        wlpDoIterFrom
          (fun R σ' => ∀ (g : BExpr × Cmd), g ∈ gs → evalBExpr g.1 σ' = true → wlp g.2 R σ')
          gs Q k = wlpDoIter gs Q k := by
      funext s
      exact propext (wlpDoIterFrom_eq_wlpDoIter gs Q k s)
    dsimp only [wlpDoIterFrom, wlpDoIter]
    rw [hEq]

/-- Weakest liberal precondition of `skip`. -/
@[simp] theorem wlp_skip (Q : Pred) (σ : State) : wlp .skip Q σ ↔ Q σ := by
  simp [wlp]

/-- Weakest liberal precondition of `abort` (vacuously `True`). -/
@[simp] theorem wlp_abort (Q : Pred) (σ : State) : wlp .abort Q σ ↔ True := by
  simp [wlp]

/-- Weakest liberal precondition of assignment `x := e`. -/
@[simp] theorem wlp_assign (x : Var) (e : AExpr) (Q : Pred) (σ : State) :
    wlp (.assign x e) Q σ ↔ Q (update σ x (evalAExpr e σ)) := by
  simp [wlp]

/-- Weakest liberal precondition of sequential composition `S₁ ; S₂`. -/
@[simp] theorem wlp_seq (S₁ S₂ : Cmd) (Q : Pred) (σ : State) :
    wlp (.seq S₁ S₂) Q σ ↔ wlp S₁ (wlp S₂ Q) σ := by
  simp [wlp]

/-- Weakest liberal precondition of guarded alternative `if ... fi`. -/
@[simp] theorem wlp_ifFi (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wlp (.ifFi gs) Q σ ↔ ∀ g ∈ gs, evalBExpr g.1 σ = true → wlp g.2 Q σ := by
  rw [wlp]

/-- Base case `K_0(Q) = True` of the descending partial-correctness approximant. -/
@[simp] theorem wlpDoIter_zero (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wlpDoIter gs Q 0 σ ↔ True := Iff.rfl

/-- Step equation `K_{k+1}(Q) = (¬BB → Q) ∧ wlp (if ... fi) (K_k(Q))`. -/
theorem wlpDoIter_succ (gs : List (BExpr × Cmd)) (Q : Pred) (k : Nat) (σ : State) :
    wlpDoIter gs Q (k + 1) σ ↔
      (¬ anyGuard gs σ → Q σ) ∧ wlp (.ifFi gs) (wlpDoIter gs Q k) σ := by
  simp [wlpDoIter, wlp_ifFi]

/-- Weakest liberal precondition of guarded repetition `do ... od`:
`wlp (do ... od) Q = ⋂ k, K_k(Q)`. -/
theorem wlp_doOd (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wlp (.doOd gs) Q σ ↔ ∀ k : Nat, wlpDoIter gs Q k σ := by
  rw [wlp]
  exact forall_congr' (fun k => wlpDoIterFrom_eq_wlpDoIter gs Q k σ)

end PNP.Dijkstra75
