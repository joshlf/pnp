/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

/-!
# Cook (1978) Imperative `While` Semantics, Predicate Transformers, and Galois Connections

This module establishes the operational and denotational foundation for our formalization of
Stephen A. Cook's landmark paper *"Soundness and Completeness of an Axiom System for Program
Verification"* (*SIAM Journal on Computing* 7(1):70–90, February 1978, `doi:10.1137/0207005`):

1. **Concrete Imperative `While` Language (`AExpr`, `BExpr`, `Stmt`, `State`):**
   Natural-number variable stores `State := Var → ℕ`, arithmetic expressions with constants,
   variables, addition, truncated subtraction, and multiplication, Boolean expressions with
   comparisons and connectives, and the five standard imperative commands (`skip`, `assign`,
   `seq`, `ifElse`, `while`), together with syntactic variable sets (`varsA`, `varsB`, `varsS`,
   `assignedVars`) and syntactic substitution (`aSubst`, `bSubst`).
2. **Deterministic Big-Step, Small-Step, and Fuel-Bounded Semantics:**
   - Inductive big-step operational semantics `BigStep c s t` with determinism
     (`bigStep_deterministic`), exact structural inversion lemmas, frame preservation
     (`bigStep_frame`), and finite-variable coincidence (`bigStep_coincidence`).
   - Exact iteration-indexed loop semantics `WhileIter b c k s t` with uniqueness of both
     iteration count and terminal state (`whileIter_unique`) and equivalence
     `bigStep_while_iff_exists_iter`.
   - Structural small-step semantics `SmallStep` / `SmallStepStar` with determinism
     (`smallStep_deterministic`) and exact big-step equivalence (`bigStep_iff_smallStepStar`).
   - Computable fuel-bounded interpreter `evalFuel : ℕ → Stmt → State → Option State` with
     monotonicity (`evalFuel_mono`) and exact equivalence (`bigStep_iff_exists_fuel`).
3. **Partial and Total Semantic Validity (`ValidTriple`, `ValidTotal`):**
   Exact partial-correctness validity `{P} c {Q}` and total-correctness validity `[P] c [Q]`,
   linked by `validTotal_iff_validTriple_and_terminates`.
4. **Predicate Transformers (`wlp`, `wp`, `sp`) and Exact Galois Connection:**
   Weakest liberal precondition (`wlp`), weakest precondition (`wp`), and strongest postcondition
   (`sp`), proving the exact adjunction `sp · c ⊣ wlp c ·` (`sp_wlp_galois`), validity
   characterizations (`validTriple_iff_subset_wlp`, `validTriple_iff_sp_subset`,
   `validTotal_iff_subset_wp`), healthiness laws, and compositional equations for all five
   `While` constructs including greatest/least fixed-point characterizations for `while`.
-/

namespace PNP.Cook78WhileSemanticsCore

/-! ## Section 1: Variables, States, and `While` Abstract Syntax -/

/-- Program variable identifiers indexed by natural numbers. -/
abbrev Var : Type := ℕ

/-- Concrete program store assigning a natural number to every variable. -/
abbrev State : Type := Var → ℕ

/-- Pointwise store update: binds `x` to `v` and leaves all other variables unchanged. -/
def State.update (s : State) (x : Var) (v : ℕ) : State :=
  fun y => if y = x then v else s y

/-- Reading back the freshly updated variable returns the new value. -/
@[simp] theorem State.update_eq (s : State) (x : Var) (v : ℕ) :
    (s.update x v) x = v := by
  simp [State.update]

/-- Reading a variable distinct from the updated one returns the prior value. -/
@[simp] theorem State.update_ne (s : State) {x y : Var} (h : y ≠ x) (v : ℕ) :
    (s.update x v) y = s y := by
  simp [State.update, h]

/-- Updating a variable to its existing value leaves the store unchanged. -/
@[simp] theorem State.update_same (s : State) (x : Var) :
    s.update x (s x) = s := by
  funext y
  by_cases h : y = x
  · subst h; simp [State.update]
  · simp [State.update, h]

/-- Consecutive updates to the same variable overwrite the earlier value. -/
@[simp] theorem State.update_overwrite (s : State) (x : Var) (v₁ v₂ : ℕ) :
    (s.update x v₁).update x v₂ = s.update x v₂ := by
  funext y
  by_cases h : y = x <;> simp [State.update, h]

/-- Updates to distinct variables commute. -/
theorem State.update_comm (s : State) {x y : Var} (h : x ≠ y) (v₁ v₂ : ℕ) :
    (s.update x v₁).update y v₂ = (s.update y v₂).update x v₁ := by
  funext z
  by_cases hzx : z = x
  · subst hzx; simp [State.update, h]
  · by_cases hzy : z = y
    · subst hzy; simp [State.update, hzx]
    · simp [State.update, hzx, hzy]

/-- Construct a concrete store from a finite association list, defaulting unbound variables to `0`. -/
def mkState : List (Var × ℕ) → State
  | [] => fun _ => 0
  | (x, v) :: rest => (mkState rest).update x v

/-- Arithmetic expressions of the imperative `While` language over `ℕ`. -/
inductive AExpr : Type where
  | const (n : ℕ) : AExpr
  | var (x : Var) : AExpr
  | add (a₁ a₂ : AExpr) : AExpr
  | sub (a₁ a₂ : AExpr) : AExpr
  | mul (a₁ a₂ : AExpr) : AExpr
  deriving DecidableEq, Repr

/-- Boolean expressions of the imperative `While` language. -/
inductive BExpr : Type where
  | tt : BExpr
  | ff : BExpr
  | eq (a₁ a₂ : AExpr) : BExpr
  | le (a₁ a₂ : AExpr) : BExpr
  | lt (a₁ a₂ : AExpr) : BExpr
  | not (b : BExpr) : BExpr
  | and (b₁ b₂ : BExpr) : BExpr
  | or (b₁ b₂ : BExpr) : BExpr
  deriving DecidableEq, Repr

/-- Imperative statements of the `While` programming language. -/
inductive Stmt : Type where
  | skip : Stmt
  | assign (x : Var) (a : AExpr) : Stmt
  | seq (c₁ c₂ : Stmt) : Stmt
  | ifElse (b : BExpr) (c₁ c₂ : Stmt) : Stmt
  | whileLoop (b : BExpr) (c : Stmt) : Stmt
  deriving DecidableEq, Repr

/-- Denotational evaluation of an arithmetic expression in a store `s`. -/
@[simp] def aEval : AExpr → State → ℕ
  | .const n, _ => n
  | .var x, s => s x
  | .add a₁ a₂, s => aEval a₁ s + aEval a₂ s
  | .sub a₁ a₂, s => aEval a₁ s - aEval a₂ s
  | .mul a₁ a₂, s => aEval a₁ s * aEval a₂ s

/-- Denotational evaluation of a Boolean expression in a store `s`. -/
@[simp] def bEval : BExpr → State → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq a₁ a₂, s => decide (aEval a₁ s = aEval a₂ s)
  | .le a₁ a₂, s => decide (aEval a₁ s ≤ aEval a₂ s)
  | .lt a₁ a₂, s => decide (aEval a₁ s < aEval a₂ s)
  | .not b, s => !bEval b s
  | .and b₁ b₂, s => bEval b₁ s && bEval b₂ s
  | .or b₁ b₂, s => bEval b₁ s || bEval b₂ s

/-- Syntactic substitution `e[x := a]` in an arithmetic expression. -/
def aSubst (x : Var) (a : AExpr) : AExpr → AExpr
  | .const n => .const n
  | .var y => if y = x then a else .var y
  | .add e₁ e₂ => .add (aSubst x a e₁) (aSubst x a e₂)
  | .sub e₁ e₂ => .sub (aSubst x a e₁) (aSubst x a e₂)
  | .mul e₁ e₂ => .mul (aSubst x a e₁) (aSubst x a e₂)

/-- Syntactic substitution `b[x := a]` in a Boolean expression. -/
def bSubst (x : Var) (a : AExpr) : BExpr → BExpr
  | .tt => .tt
  | .ff => .ff
  | .eq e₁ e₂ => .eq (aSubst x a e₁) (aSubst x a e₂)
  | .le e₁ e₂ => .le (aSubst x a e₁) (aSubst x a e₂)
  | .lt e₁ e₂ => .lt (aSubst x a e₁) (aSubst x a e₂)
  | .not b => .not (bSubst x a b)
  | .and b₁ b₂ => .and (bSubst x a b₁) (bSubst x a b₂)
  | .or b₁ b₂ => .or (bSubst x a b₁) (bSubst x a b₂)

/-- Substitution lemma for arithmetic expressions: syntactic substitution equals store update. -/
theorem aEval_aSubst (x : Var) (a e : AExpr) (s : State) :
    aEval (aSubst x a e) s = aEval e (s.update x (aEval a s)) := by
  induction e with
  | const n => rfl
  | var y =>
    by_cases h : y = x
    · subst h; simp [aSubst]
    · simp [aSubst, h]
  | add e₁ e₂ ih₁ ih₂ => simp [aSubst, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [aSubst, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [aSubst, ih₁, ih₂]

/-- Substitution lemma for Boolean expressions: syntactic substitution equals store update. -/
theorem bEval_bSubst (x : Var) (a : AExpr) (b : BExpr) (s : State) :
    bEval (bSubst x a b) s = bEval b (s.update x (aEval a s)) := by
  induction b with
  | tt => rfl
  | ff => rfl
  | eq e₁ e₂ => simp [bSubst, aEval_aSubst]
  | le e₁ e₂ => simp [bSubst, aEval_aSubst]
  | lt e₁ e₂ => simp [bSubst, aEval_aSubst]
  | not b ih => simp [bSubst, ih]
  | and b₁ b₂ ih₁ ih₂ => simp [bSubst, ih₁, ih₂]
  | or b₁ b₂ ih₁ ih₂ => simp [bSubst, ih₁, ih₂]

/-! ## Section 2: Finite Variable Support and Locality -/

/-- Finite set of variables occurring in an arithmetic expression. -/
def varsA : AExpr → Finset Var
  | .const _ => ∅
  | .var x => {x}
  | .add a₁ a₂ => varsA a₁ ∪ varsA a₂
  | .sub a₁ a₂ => varsA a₁ ∪ varsA a₂
  | .mul a₁ a₂ => varsA a₁ ∪ varsA a₂

/-- Finite set of variables occurring in a Boolean expression. -/
def varsB : BExpr → Finset Var
  | .tt => ∅
  | .ff => ∅
  | .eq a₁ a₂ => varsA a₁ ∪ varsA a₂
  | .le a₁ a₂ => varsA a₁ ∪ varsA a₂
  | .lt a₁ a₂ => varsA a₁ ∪ varsA a₂
  | .not b => varsB b
  | .and b₁ b₂ => varsB b₁ ∪ varsB b₂
  | .or b₁ b₂ => varsB b₁ ∪ varsB b₂

/-- Finite set of all variables read or written anywhere in a statement. -/
def varsS : Stmt → Finset Var
  | .skip => ∅
  | .assign x a => insert x (varsA a)
  | .seq c₁ c₂ => varsS c₁ ∪ varsS c₂
  | .ifElse b c₁ c₂ => varsB b ∪ (varsS c₁ ∪ varsS c₂)
  | .whileLoop b c => varsB b ∪ varsS c

/-- Finite set of variables assigned to (left-hand sides of `assign`) in a statement. -/
def assignedVars : Stmt → Finset Var
  | .skip => ∅
  | .assign x _ => {x}
  | .seq c₁ c₂ => assignedVars c₁ ∪ assignedVars c₂
  | .ifElse _ c₁ c₂ => assignedVars c₁ ∪ assignedVars c₂
  | .whileLoop _ c => assignedVars c

/-- Every assigned variable of a statement belongs to its full variable set `varsS c`. -/
theorem assignedVars_subset_varsS (c : Stmt) : assignedVars c ⊆ varsS c := by
  induction c with
  | skip => exact Finset.Subset.refl _
  | assign x a =>
    intro y hy
    simp only [assignedVars, Finset.mem_singleton] at hy
    subst hy
    simp [varsS]
  | seq c₁ c₂ ih₁ ih₂ =>
    exact Finset.union_subset_union ih₁ ih₂
  | ifElse b c₁ c₂ ih₁ ih₂ =>
    intro y hy
    simp only [varsS, Finset.mem_union]
    rcases Finset.mem_union.mp hy with h1 | h2
    · exact Or.inr (Or.inl (ih₁ h1))
    · exact Or.inr (Or.inr (ih₂ h2))
  | whileLoop b c ih =>
    intro y hy
    exact Finset.mem_union_right _ (ih hy)

/-- Arithmetic evaluation depends only on variables in `varsA a`. -/
theorem aEval_agree {a : AExpr} {s₁ s₂ : State} (h : ∀ x ∈ varsA a, s₁ x = s₂ x) :
    aEval a s₁ = aEval a s₂ := by
  induction a with
  | const n => rfl
  | var x => exact h x (by simp [varsA])
  | add a₁ a₂ ih₁ ih₂ =>
    simp only [aEval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | sub a₁ a₂ ih₁ ih₂ =>
    simp only [aEval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | mul a₁ a₂ ih₁ ih₂ =>
    simp only [aEval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]

/-- Boolean evaluation depends only on variables in `varsB b`. -/
theorem bEval_agree {b : BExpr} {s₁ s₂ : State} (h : ∀ x ∈ varsB b, s₁ x = s₂ x) :
    bEval b s₁ = bEval b s₂ := by
  induction b with
  | tt => rfl
  | ff => rfl
  | eq a₁ a₂ =>
    simp only [bEval]
    rw [aEval_agree (fun x hx => h x (Finset.mem_union_left _ hx)),
        aEval_agree (fun x hx => h x (Finset.mem_union_right _ hx))]
  | le a₁ a₂ =>
    simp only [bEval]
    rw [aEval_agree (fun x hx => h x (Finset.mem_union_left _ hx)),
        aEval_agree (fun x hx => h x (Finset.mem_union_right _ hx))]
  | lt a₁ a₂ =>
    simp only [bEval]
    rw [aEval_agree (fun x hx => h x (Finset.mem_union_left _ hx)),
        aEval_agree (fun x hx => h x (Finset.mem_union_right _ hx))]
  | not b ih => simp only [bEval, ih h]
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [bEval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | or b₁ b₂ ih₁ ih₂ =>
    simp only [bEval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]

/-! ## Section 3: Big-Step Operational Semantics, Determinism, and Coincidence -/

/-- Standard natural (big-step) operational semantics `BigStep c s t` asserting that executing
statement `c` from initial store `s` terminates in final store `t`. -/
inductive BigStep : Stmt → State → State → Prop where
  | skip (s : State) : BigStep .skip s s
  | assign (x : Var) (a : AExpr) (s : State) :
      BigStep (.assign x a) s (s.update x (aEval a s))
  | seq {c₁ c₂ : Stmt} {s m t : State}
      (h₁ : BigStep c₁ s m) (h₂ : BigStep c₂ m t) :
      BigStep (.seq c₁ c₂) s t
  | ifTrue {b : BExpr} {c₁ c₂ : Stmt} {s t : State}
      (hb : bEval b s = true) (h₁ : BigStep c₁ s t) :
      BigStep (.ifElse b c₁ c₂) s t
  | ifFalse {b : BExpr} {c₁ c₂ : Stmt} {s t : State}
      (hb : bEval b s = false) (h₂ : BigStep c₂ s t) :
      BigStep (.ifElse b c₁ c₂) s t
  | whileFalse {b : BExpr} {c : Stmt} {s : State}
      (hb : bEval b s = false) :
      BigStep (.whileLoop b c) s s
  | whileTrue {b : BExpr} {c : Stmt} {s m t : State}
      (hb : bEval b s = true) (hBody : BigStep c s m) (hRest : BigStep (.whileLoop b c) m t) :
      BigStep (.whileLoop b c) s t

/-- Determinism of `BigStep`: executing `c` from a store `s` yields at most one final store. -/
theorem bigStep_deterministic {c : Stmt} {s t₁ t₂ : State}
    (h₁ : BigStep c s t₁) (h₂ : BigStep c s t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | skip s =>
    cases h₂
    rfl
  | assign x a s =>
    cases h₂
    rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      have hm := ih₁ h₁'
      subst hm
      exact ih₂ h₂'
  | ifTrue hb _ ih =>
    cases h₂ with
    | ifTrue _ h₁' => exact ih h₁'
    | ifFalse hb' _ => rw [hb] at hb'; cases hb'
  | ifFalse hb _ ih =>
    cases h₂ with
    | ifTrue hb' _ => rw [hb] at hb'; cases hb'
    | ifFalse _ h₂' => exact ih h₂'
  | whileFalse hb =>
    cases h₂ with
    | whileFalse _ => rfl
    | whileTrue hb' _ _ => rw [hb] at hb'; cases hb'
  | whileTrue hb _ _ ihBody ihRest =>
    cases h₂ with
    | whileFalse hb' => rw [hb] at hb'; cases hb'
    | whileTrue _ hBody' hRest' =>
      have hm := ihBody hBody'
      subst hm
      exact ihRest hRest'

/-- Inversion lemma for `BigStep .skip`. -/
@[simp] theorem bigStep_skip_iff {s t : State} : BigStep .skip s t ↔ t = s :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .skip s⟩

/-- Inversion lemma for `BigStep (.assign x a)`. -/
@[simp] theorem bigStep_assign_iff {x : Var} {a : AExpr} {s t : State} :
    BigStep (.assign x a) s t ↔ t = s.update x (aEval a s) :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .assign x a s⟩

/-- Inversion lemma for `BigStep (.seq c₁ c₂)`. -/
theorem bigStep_seq_iff {c₁ c₂ : Stmt} {s t : State} :
    BigStep (.seq c₁ c₂) s t ↔ ∃ m, BigStep c₁ s m ∧ BigStep c₂ m t :=
  ⟨fun h => by cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩,
   fun ⟨_, h₁, h₂⟩ => .seq h₁ h₂⟩

/-- Inversion lemma for `BigStep (.ifElse b c₁ c₂)`. -/
theorem bigStep_ifElse_iff {b : BExpr} {c₁ c₂ : Stmt} {s t : State} :
    BigStep (.ifElse b c₁ c₂) s t ↔
      (bEval b s = true ∧ BigStep c₁ s t) ∨ (bEval b s = false ∧ BigStep c₂ s t) := by
  constructor
  · intro h
    cases h with
    | ifTrue hb h₁ => exact Or.inl ⟨hb, h₁⟩
    | ifFalse hb h₂ => exact Or.inr ⟨hb, h₂⟩
  · rintro (⟨hb, h₁⟩ | ⟨hb, h₂⟩)
    · exact .ifTrue hb h₁
    · exact .ifFalse hb h₂

/-- Inversion lemma for `BigStep (.whileLoop b c)`. -/
theorem bigStep_while_iff {b : BExpr} {c : Stmt} {s t : State} :
    BigStep (.whileLoop b c) s t ↔
      (bEval b s = false ∧ t = s) ∨
      (bEval b s = true ∧ ∃ m, BigStep c s m ∧ BigStep (.whileLoop b c) m t) := by
  constructor
  · intro h
    cases h with
    | whileFalse hb => exact Or.inl ⟨hb, rfl⟩
    | whileTrue hb hBody hRest => exact Or.inr ⟨hb, _, hBody, hRest⟩
  · rintro (⟨hb, rfl⟩ | ⟨hb, _, hBody, hRest⟩)
    · exact .whileFalse hb
    · exact .whileTrue hb hBody hRest

/-- Frame theorem: any variable not appearing on the left-hand side of an assignment in `c`
retains its initial value after `BigStep c s t`. -/
theorem bigStep_frame {c : Stmt} {s t : State} (h : BigStep c s t) :
    ∀ x, x ∉ assignedVars c → t x = s x := by
  induction h with
  | skip _ => intro _ _; rfl
  | assign y a s =>
    intro x hx
    simp only [assignedVars, Finset.mem_singleton] at hx
    exact State.update_ne s hx (aEval a s)
  | seq _ _ ih₁ ih₂ =>
    intro x hx
    simp only [assignedVars, Finset.mem_union, not_or] at hx
    rw [ih₂ x hx.2, ih₁ x hx.1]
  | ifTrue _ _ ih =>
    intro x hx
    simp only [assignedVars, Finset.mem_union, not_or] at hx
    exact ih x hx.1
  | ifFalse _ _ ih =>
    intro x hx
    simp only [assignedVars, Finset.mem_union, not_or] at hx
    exact ih x hx.2
  | whileFalse _ => intro _ _; rfl
  | whileTrue _ _ _ ihBody ihRest =>
    intro x hx
    simp only [assignedVars] at hx
    rw [ihRest x hx, ihBody x hx]

/-- Finite-variable coincidence theorem: if `s₁` and `s₂` agree on `varsS c` and `BigStep c s₁ t₁`,
then executing `c` from `s₂` terminates in a store `t₂` that agrees with `t₁` on `varsS c` and
agrees with `s₂` outside `assignedVars c`. -/
theorem bigStep_coincidence {c : Stmt} {s₁ s₂ t₁ : State}
    (hStep : BigStep c s₁ t₁) (hEq : ∀ x ∈ varsS c, s₁ x = s₂ x) :
    ∃ t₂, BigStep c s₂ t₂ ∧ (∀ x ∈ varsS c, t₁ x = t₂ x) := by
  induction hStep generalizing s₂ with
  | skip s₁ =>
    exact ⟨s₂, .skip s₂, fun x hx => hEq x hx⟩
  | assign y a s₁ =>
    refine ⟨s₂.update y (aEval a s₂), .assign y a s₂, ?_⟩
    have ha : aEval a s₁ = aEval a s₂ :=
      aEval_agree (fun x hx => hEq x (by simp [varsS, hx]))
    intro x hx
    by_cases hxy : x = y
    · subst hxy; simp [ha]
    · simp [hxy, hEq x hx]
  | @seq c₁ c₂ s₁ m₁ t₁ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨m₂, hm₂, hmEq⟩ := ih₁ (fun x hx => hEq x (Finset.mem_union_left _ hx))
    have hEq₂ : ∀ x ∈ varsS c₂, m₁ x = m₂ x := fun x hx => by
      by_cases hx1 : x ∈ varsS c₁
      · exact hmEq x hx1
      · have hna : x ∉ assignedVars c₁ := fun ha => hx1 (assignedVars_subset_varsS c₁ ha)
        rw [bigStep_frame h₁ x hna, bigStep_frame hm₂ x hna]
        exact hEq x (Finset.mem_union_right _ hx)
    obtain ⟨t₂, ht₂, htEq⟩ := ih₂ hEq₂
    refine ⟨t₂, .seq hm₂ ht₂, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · by_cases hx2' : x ∈ varsS c₂
      · exact htEq x hx2'
      · have hna : x ∉ assignedVars c₂ := fun ha => hx2' (assignedVars_subset_varsS c₂ ha)
        rw [bigStep_frame h₂ x hna, bigStep_frame ht₂ x hna]
        exact hmEq x hx1
    · exact htEq x hx2
  | @ifTrue b c₁ c₂ s₁ t₁ hb h₁ ih =>
    have hb₂ : bEval b s₂ = true := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    obtain ⟨t₂, ht₂, htEq⟩ :=
      ih (fun x hx => hEq x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
    refine ⟨t₂, .ifTrue hb₂ ht₂, ?_⟩
    intro x hx
    by_cases hx1 : x ∈ varsS c₁
    · exact htEq x hx1
    · have hna : x ∉ assignedVars c₁ := fun ha => hx1 (assignedVars_subset_varsS c₁ ha)
      rw [bigStep_frame h₁ x hna, bigStep_frame ht₂ x hna]
      exact hEq x hx
  | @ifFalse b c₁ c₂ s₁ t₁ hb h₂ ih =>
    have hb₂ : bEval b s₂ = false := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    obtain ⟨t₂, ht₂, htEq⟩ :=
      ih (fun x hx => hEq x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
    refine ⟨t₂, .ifFalse hb₂ ht₂, ?_⟩
    intro x hx
    by_cases hx2 : x ∈ varsS c₂
    · exact htEq x hx2
    · have hna : x ∉ assignedVars c₂ := fun ha => hx2 (assignedVars_subset_varsS c₂ ha)
      rw [bigStep_frame h₂ x hna, bigStep_frame ht₂ x hna]
      exact hEq x hx
  | @whileFalse b c s₁ hb =>
    have hb₂ : bEval b s₂ = false := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    exact ⟨s₂, .whileFalse hb₂, hEq⟩
  | @whileTrue b c s₁ m₁ t₁ hb hBody hRest ihBody ihRest =>
    have hb₂ : bEval b s₂ = true := by
      rw [← bEval_agree (fun x hx => hEq x (Finset.mem_union_left _ hx))]; exact hb
    obtain ⟨m₂, hm₂, hmEq⟩ := ihBody (fun x hx => hEq x (Finset.mem_union_right _ hx))
    have hmEqW : ∀ x ∈ varsS (.whileLoop b c), m₁ x = m₂ x := by
      intro x hx
      by_cases hxc : x ∈ varsS c
      · exact hmEq x hxc
      · have hna : x ∉ assignedVars c := fun ha => hxc (assignedVars_subset_varsS c ha)
        rw [bigStep_frame hBody x hna, bigStep_frame hm₂ x hna]
        exact hEq x hx
    obtain ⟨t₂, ht₂, htEq⟩ := ihRest hmEqW
    exact ⟨t₂, .whileTrue hb₂ hm₂ ht₂, htEq⟩

/-! ## Section 4: Exact Loop-Iteration Semantics (`WhileIter`) -/

/-- Iteration-indexed big-step relation `WhileIter b c k s t`: executing `while b c` from `s`
performs exactly `k` iterations of `c` and exits in store `t` with `bEval b t = false`. -/
inductive WhileIter (b : BExpr) (c : Stmt) : ℕ → State → State → Prop where
  | zero {s : State} (hb : bEval b s = false) : WhileIter b c 0 s s
  | succ {k : ℕ} {s m t : State}
      (hb : bEval b s = true) (hBody : BigStep c s m) (hRest : WhileIter b c k m t) :
      WhileIter b c (k + 1) s t

/-- Joint determinism of `WhileIter`: both the iteration count `k` and the exit store `t` are
uniquely determined by the initial store `s`. -/
theorem whileIter_unique {b : BExpr} {c : Stmt} {k₁ k₂ : ℕ} {s t₁ t₂ : State}
    (h₁ : WhileIter b c k₁ s t₁) (h₂ : WhileIter b c k₂ s t₂) :
    k₁ = k₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing k₂ t₂ with
  | zero hb =>
    cases h₂ with
    | zero _ => exact ⟨rfl, rfl⟩
    | succ hb' _ _ => rw [hb] at hb'; cases hb'
  | succ hb hBody _ ih =>
    cases h₂ with
    | zero hb' => rw [hb] at hb'; cases hb'
    | succ _ hBody' hRest' =>
      have hm := bigStep_deterministic hBody hBody'
      subst hm
      obtain ⟨hk, ht⟩ := ih hRest'
      exact ⟨congrArg Nat.succ hk, ht⟩

/-- Exact equivalence between `BigStep (.whileLoop b c)` and existence of an iteration count `k`. -/
theorem bigStep_while_iff_exists_iter {b : BExpr} {c : Stmt} {s t : State} :
    BigStep (.whileLoop b c) s t ↔ ∃ k, WhileIter b c k s t := by
  constructor
  · intro h
    generalize hw : Stmt.whileLoop b c = w at h
    induction h with
    | skip _ => cases hw
    | assign _ _ _ => cases hw
    | seq _ _ _ _ => cases hw
    | ifTrue _ _ _ => cases hw
    | ifFalse _ _ _ => cases hw
    | whileFalse hb =>
      cases hw
      exact ⟨0, .zero hb⟩
    | whileTrue hb hBody _ _ ihRest =>
      cases hw
      obtain ⟨k, hk⟩ := ihRest rfl
      exact ⟨k + 1, .succ hb hBody hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero hb => exact .whileFalse hb
    | succ hb hBody _ ih => exact .whileTrue hb hBody ih

/-! ## Section 5: Structural Small-Step Operational Semantics (`SmallStep`) -/

/-- One-step structural operational semantics (SOS) on configurations `(Stmt × State)`. -/
inductive SmallStep : (Stmt × State) → (Stmt × State) → Prop where
  | assign (x : Var) (a : AExpr) (s : State) :
      SmallStep (.assign x a, s) (.skip, s.update x (aEval a s))
  | seqSkip (c₂ : Stmt) (s : State) :
      SmallStep (.seq .skip c₂, s) (c₂, s)
  | seqStep {c₁ c₁' c₂ : Stmt} {s s' : State}
      (h : SmallStep (c₁, s) (c₁', s')) :
      SmallStep (.seq c₁ c₂, s) (.seq c₁' c₂, s')
  | ifTrue {b : BExpr} {c₁ c₂ : Stmt} {s : State}
      (hb : bEval b s = true) :
      SmallStep (.ifElse b c₁ c₂, s) (c₁, s)
  | ifFalse {b : BExpr} {c₁ c₂ : Stmt} {s : State}
      (hb : bEval b s = false) :
      SmallStep (.ifElse b c₁ c₂, s) (c₂, s)
  | whileStep (b : BExpr) (c : Stmt) (s : State) :
      SmallStep (.whileLoop b c, s) (.ifElse b (.seq c (.whileLoop b c)) .skip, s)

/-- Reflexive-transitive closure of `SmallStep`. -/
abbrev SmallStepStar : (Stmt × State) → (Stmt × State) → Prop :=
  Relation.ReflTransGen SmallStep

/-- Determinism of one-step SOS `SmallStep`. -/
theorem smallStep_deterministic {cfg cfg₁ cfg₂ : Stmt × State}
    (h₁ : SmallStep cfg cfg₁) (h₂ : SmallStep cfg cfg₂) : cfg₁ = cfg₂ := by
  induction h₁ generalizing cfg₂ with
  | assign _ _ _ => cases h₂; rfl
  | seqSkip _ _ =>
    cases h₂ with
    | seqSkip => rfl
    | seqStep h => cases h
  | seqStep h ih =>
    cases h₂ with
    | seqSkip => cases h
    | seqStep h' =>
      have heq := ih h'
      cases heq
      rfl
  | ifTrue hb =>
    cases h₂ with
    | ifTrue => rfl
    | ifFalse hb' => rw [hb] at hb'; cases hb'
  | ifFalse hb =>
    cases h₂ with
    | ifTrue hb' => rw [hb] at hb'; cases hb'
    | ifFalse => rfl
  | whileStep _ _ _ => cases h₂; rfl

/-- Left-congruence of `SmallStepStar` inside sequential composition. -/
theorem smallStepStar_seq {c₁ c₁' c₂ : Stmt} {s s' : State}
    (h : SmallStepStar (c₁, s) (c₁', s')) :
    SmallStepStar (.seq c₁ c₂, s) (.seq c₁' c₂, s') := by
  have hgen : ∀ a b, SmallStepStar a b → SmallStepStar (.seq a.1 c₂, a.2) (.seq b.1 c₂, b.2) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hStep ih => exact .tail ih (.seqStep hStep)
  exact hgen (c₁, s) (c₁', s') h

/-- Big-step termination implies multi-step SOS reduction to `(.skip, t)`. -/
theorem bigStep_implies_smallStepStar {c : Stmt} {s t : State} (h : BigStep c s t) :
    SmallStepStar (c, s) (.skip, t) := by
  induction h with
  | skip _ => exact .refl
  | assign x a s => exact Relation.ReflTransGen.single (.assign x a s)
  | seq _ _ ih₁ ih₂ =>
    exact (smallStepStar_seq ih₁).trans
      (.head (.seqSkip _ _) ih₂)
  | ifTrue hb _ ih => exact .head (.ifTrue hb) ih
  | ifFalse hb _ ih => exact .head (.ifFalse hb) ih
  | whileFalse hb =>
    exact .head (.whileStep _ _ _) (.head (.ifFalse hb) .refl)
  | whileTrue hb _ _ ihBody ihRest =>
    exact .head (.whileStep _ _ _)
      (.head (.ifTrue hb)
        ((smallStepStar_seq ihBody).trans (.head (.seqSkip _ _) ihRest)))

/-- One small step preserves big-step reachability to a terminal store `t`. -/
theorem smallStep_bigStep_prepend {c c' : Stmt} {s s' t : State}
    (hStep : SmallStep (c, s) (c', s')) (hBig : BigStep c' s' t) :
    BigStep c s t := by
  generalize ha : (c, s) = a at hStep
  generalize hb : (c', s') = b at hStep
  induction hStep generalizing c s c' s' t with
  | assign x a s₀ =>
    cases ha; cases hb
    cases hBig
    exact .assign x a s₀
  | seqSkip c₂ s₀ =>
    cases ha; cases hb
    exact .seq (.skip s₀) hBig
  | seqStep hSub ih =>
    cases ha; cases hb
    cases hBig with
    | seq h₁ h₂ => exact .seq (ih h₁ rfl rfl) h₂
  | ifTrue hb' =>
    cases ha; cases hb
    exact .ifTrue hb' hBig
  | ifFalse hb' =>
    cases ha; cases hb
    exact .ifFalse hb' hBig
  | whileStep b c₀ s₀ =>
    cases ha; cases hb
    cases hBig with
    | ifTrue hb' hSeq =>
      cases hSeq with
      | seq hBody hRest => exact .whileTrue hb' hBody hRest
    | ifFalse hb' hSkip =>
      cases hSkip
      exact .whileFalse hb'

/-- Exact equivalence between big-step semantics and multi-step SOS reduction to `.skip`. -/
theorem bigStep_iff_smallStepStar {c : Stmt} {s t : State} :
    BigStep c s t ↔ SmallStepStar (c, s) (.skip, t) := by
  constructor
  · exact bigStep_implies_smallStepStar
  · intro h
    have hgen : ∀ a, SmallStepStar a (.skip, t) → BigStep a.1 a.2 t := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact .skip t
      | head hStep _ ih => exact smallStep_bigStep_prepend hStep ih
    exact hgen (c, s) h

/-! ## Section 6: Fuel-Bounded Computable Evaluator (`evalFuel`) -/

/-- Fuel-bounded computable interpreter for `While`: returns `some t` when `c` terminates in
store `t` within fuel budget `n`, and `none` when fuel is exhausted. -/
def evalFuel : ℕ → Stmt → State → Option State
  | 0, _, _ => none
  | _ + 1, .skip, s => some s
  | _ + 1, .assign x a, s => some (s.update x (aEval a s))
  | n + 1, .seq c₁ c₂, s =>
    match evalFuel n c₁ s with
    | none => none
    | some m => evalFuel n c₂ m
  | n + 1, .ifElse b c₁ c₂, s =>
    if bEval b s then evalFuel n c₁ s else evalFuel n c₂ s
  | n + 1, .whileLoop b c, s =>
    if bEval b s then
      match evalFuel n c s with
      | none => none
      | some m => evalFuel n (.whileLoop b c) m
    else
      some s

/-- Monotonicity of `evalFuel` in the fuel budget: once `evalFuel n c s = some t`, any larger
fuel `m ≥ n` yields the same store `some t`. -/
theorem evalFuel_mono {n m : ℕ} {c : Stmt} {s t : State}
    (hnm : n ≤ m) (h : evalFuel n c s = some t) :
    evalFuel m c s = some t := by
  induction n generalizing m c s t with
  | zero => simp [evalFuel] at h
  | succ n ih =>
    cases m with
    | zero => exact absurd hnm (Nat.not_succ_le_zero n)
    | succ m =>
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      cases c with
      | skip => simpa [evalFuel] using h
      | assign x a => simpa [evalFuel] using h
      | seq c₁ c₂ =>
        simp only [evalFuel] at h ⊢
        cases h1 : evalFuel n c₁ s with
        | none => simp [h1] at h
        | some mid =>
          simp only [h1] at h
          rw [ih hnm' h1]
          exact ih hnm' h
      | ifElse b c₁ c₂ =>
        simp only [evalFuel] at h ⊢
        cases hb : bEval b s with
        | true => simp only [hb, ↓reduceIte] at h ⊢; exact ih hnm' h
        | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih hnm' h
      | whileLoop b body =>
        simp only [evalFuel] at h ⊢
        cases hb : bEval b s with
        | false => simpa [hb] using h
        | true =>
          simp only [hb, ↓reduceIte] at h ⊢
          cases h1 : evalFuel n body s with
          | none => simp [h1] at h
          | some mid =>
            simp only [h1] at h
            rw [ih hnm' h1]
            exact ih hnm' h

/-- Soundness of `evalFuel`: every `some t` result is witnessed by `BigStep c s t`. -/
theorem evalFuel_sound {n : ℕ} {c : Stmt} {s t : State} (h : evalFuel n c s = some t) :
    BigStep c s t := by
  induction n generalizing c s t with
  | zero => simp [evalFuel] at h
  | succ n ih =>
    cases c with
    | skip =>
      simp only [evalFuel, Option.some.injEq] at h
      exact h ▸ .skip s
    | assign x a =>
      simp only [evalFuel, Option.some.injEq] at h
      exact h ▸ .assign x a s
    | seq c₁ c₂ =>
      simp only [evalFuel] at h
      cases h1 : evalFuel n c₁ s with
      | none => simp [h1] at h
      | some mid =>
        simp only [h1] at h
        exact .seq (ih h1) (ih h)
    | ifElse b c₁ c₂ =>
      simp only [evalFuel] at h
      cases hb : bEval b s with
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact .ifTrue hb (ih h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact .ifFalse hb (ih h)
    | whileLoop b body =>
      simp only [evalFuel] at h
      cases hb : bEval b s with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ .whileFalse hb
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases h1 : evalFuel n body s with
        | none => simp [h1] at h
        | some mid =>
          simp only [h1] at h
          exact .whileTrue hb (ih h1) (ih h)

/-- Completeness of `evalFuel`: every `BigStep c s t` succeeds for some finite fuel `n`. -/
theorem bigStep_implies_exists_fuel {c : Stmt} {s t : State} (h : BigStep c s t) :
    ∃ n, evalFuel n c s = some t := by
  induction h with
  | skip s => exact ⟨1, rfl⟩
  | assign x a s => exact ⟨1, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    refine ⟨max n₁ n₂ + 1, ?_⟩
    simp only [evalFuel, evalFuel_mono (Nat.le_max_left n₁ n₂) hn₁]
    exact evalFuel_mono (Nat.le_max_right n₁ n₂) hn₂
  | ifTrue hb _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    simp [evalFuel, hb, hn]
  | ifFalse hb _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    simp [evalFuel, hb, hn]
  | whileFalse hb =>
    exact ⟨1, by simp [evalFuel, hb]⟩
  | whileTrue hb _ _ ihBody ihRest =>
    obtain ⟨n₁, hn₁⟩ := ihBody
    obtain ⟨n₂, hn₂⟩ := ihRest
    refine ⟨max n₁ n₂ + 1, ?_⟩
    simp only [evalFuel, hb, ↓reduceIte, evalFuel_mono (Nat.le_max_left n₁ n₂) hn₁]
    exact evalFuel_mono (Nat.le_max_right n₁ n₂) hn₂

/-- Exact equivalence between big-step operational semantics and fuel-bounded evaluation. -/
theorem bigStep_iff_exists_fuel {c : Stmt} {s t : State} :
    BigStep c s t ↔ ∃ n, evalFuel n c s = some t :=
  ⟨bigStep_implies_exists_fuel, fun ⟨_, hn⟩ => evalFuel_sound hn⟩

/-! ## Section 7: Assertions, Partial/Total Validity, and Predicate Transformers -/

/-- Semantic assertion: a predicate over program stores. -/
abbrev Assertion : Type := State → Prop

/-- Semantic entailment `P ⟹ Q` (truth in the standard interpretation `Th(ℕ)`). -/
def ValidImpl (P Q : Assertion) : Prop := ∀ s, P s → Q s

/-- Always-true assertion `⊤`. -/
def trueAssn : Assertion := fun _ => True

/-- Always-false assertion `⊥`. -/
def falseAssn : Assertion := fun _ => False

/-- Assertion lifting a Boolean guard `b` to `bEval b s = true`. -/
def bAssn (b : BExpr) : Assertion := fun s => bEval b s = true

/-- Pointwise negation of an assertion. -/
def notAssn (P : Assertion) : Assertion := fun s => ¬ P s

/-- Pointwise conjunction of two assertions. -/
def andAssn (P Q : Assertion) : Assertion := fun s => P s ∧ Q s

/-- Pointwise disjunction of two assertions. -/
def orAssn (P Q : Assertion) : Assertion := fun s => P s ∨ Q s

/-- Pointwise implication of two assertions. -/
def impAssn (P Q : Assertion) : Assertion := fun s => P s → Q s

/-- Semantic assignment substitution `Q[x := a]`: evaluates `Q` after updating `x` to `aEval a s`. -/
def substAssn (Q : Assertion) (x : Var) (a : AExpr) : Assertion :=
  fun s => Q (s.update x (aEval a s))

/-- Existential quantification over a single program variable `x`. -/
def existsVar (x : Var) (P : Assertion) : Assertion :=
  fun s => ∃ v : ℕ, P (s.update x v)

/-- Universal quantification over a single program variable `x`. -/
def forallVar (x : Var) (P : Assertion) : Assertion :=
  fun s => ∀ v : ℕ, P (s.update x v)

/-- Program termination predicate from initial store `s`. -/
def Terminates (c : Stmt) (s : State) : Prop :=
  ∃ t, BigStep c s t

/-- Semantic partial-correctness validity of a Hoare triple `{P} c {Q}`:
every terminating execution of `c` starting from a `P`-store ends in a `Q`-store. -/
def ValidTriple (P : Assertion) (c : Stmt) (Q : Assertion) : Prop :=
  ∀ s t, P s → BigStep c s t → Q t

/-- Semantic total-correctness validity `[P] c [Q]`:
every `P`-store terminates under `c` and ends in a `Q`-store. -/
def ValidTotal (P : Assertion) (c : Stmt) (Q : Assertion) : Prop :=
  ∀ s, P s → ∃ t, BigStep c s t ∧ Q t

/-- Total correctness is equivalent to partial correctness plus termination on `P`. -/
theorem validTotal_iff_validTriple_and_terminates (P : Assertion) (c : Stmt) (Q : Assertion) :
    ValidTotal P c Q ↔ ValidTriple P c Q ∧ ∀ s, P s → Terminates c s := by
  constructor
  · intro hTot
    refine ⟨fun s t hP hStep => ?_, fun s hP => ?_⟩
    · obtain ⟨t', hStep', hQ'⟩ := hTot s hP
      have heq := bigStep_deterministic hStep hStep'
      exact heq ▸ hQ'
    · obtain ⟨t, hStep, _⟩ := hTot s hP
      exact ⟨t, hStep⟩
  · rintro ⟨hPart, hTerm⟩ s hP
    obtain ⟨t, hStep⟩ := hTerm s hP
    exact ⟨t, hStep, hPart s t hP hStep⟩

/-- Weakest liberal precondition `wlp c Q`: the largest precondition guaranteeing partial
correctness `{P} c {Q}`. -/
def wlp (c : Stmt) (Q : Assertion) : Assertion :=
  fun s => ∀ t, BigStep c s t → Q t

/-- Weakest precondition `wp c Q`: the largest precondition guaranteeing total correctness
`[P] c [Q]`. -/
def wp (c : Stmt) (Q : Assertion) : Assertion :=
  fun s => ∃ t, BigStep c s t ∧ Q t

/-- Strongest postcondition `sp P c`: the smallest postcondition guaranteed after executing `c`
from a `P`-store. -/
def sp (P : Assertion) (c : Stmt) : Assertion :=
  fun t => ∃ s, P s ∧ BigStep c s t

/-- Exact characterization of partial-correctness validity via `wlp`. -/
theorem validTriple_iff_subset_wlp (P : Assertion) (c : Stmt) (Q : Assertion) :
    ValidTriple P c Q ↔ ValidImpl P (wlp c Q) :=
  ⟨fun h s hP t hStep => h s t hP hStep, fun h s t hP hStep => h s hP t hStep⟩

/-- Exact characterization of partial-correctness validity via `sp`. -/
theorem validTriple_iff_sp_subset (P : Assertion) (c : Stmt) (Q : Assertion) :
    ValidTriple P c Q ↔ ValidImpl (sp P c) Q := by
  constructor
  · intro h t ⟨s, hP, hStep⟩
    exact h s t hP hStep
  · intro h s t hP hStep
    exact h t ⟨s, hP, hStep⟩

/-- Exact Galois connection (`sp · c ⊣ wlp c ·`) between strongest postconditions and weakest
liberal preconditions. -/
theorem sp_wlp_galois (P : Assertion) (c : Stmt) (Q : Assertion) :
    ValidImpl (sp P c) Q ↔ ValidImpl P (wlp c Q) :=
  (validTriple_iff_sp_subset P c Q).symm.trans (validTriple_iff_subset_wlp P c Q)

/-- Exact characterization of total-correctness validity via `wp`. -/
theorem validTotal_iff_subset_wp (P : Assertion) (c : Stmt) (Q : Assertion) :
    ValidTotal P c Q ↔ ValidImpl P (wp c Q) :=
  Iff.rfl

/-- Monotonicity of `wlp` in the postcondition. -/
theorem wlp_mono {c : Stmt} {Q₁ Q₂ : Assertion} (h : ValidImpl Q₁ Q₂) :
    ValidImpl (wlp c Q₁) (wlp c Q₂) :=
  fun _ hW t hStep => h t (hW t hStep)

/-- Monotonicity of `wp` in the postcondition. -/
theorem wp_mono {c : Stmt} {Q₁ Q₂ : Assertion} (h : ValidImpl Q₁ Q₂) :
    ValidImpl (wp c Q₁) (wp c Q₂) :=
  fun _ ⟨t, hStep, hQ₁⟩ => ⟨t, hStep, h t hQ₁⟩

/-- Monotonicity of `sp` in the precondition. -/
theorem sp_mono {P₁ P₂ : Assertion} {c : Stmt} (h : ValidImpl P₁ P₂) :
    ValidImpl (sp P₁ c) (sp P₂ c) :=
  fun _ ⟨s, hP₁, hStep⟩ => ⟨s, h s hP₁, hStep⟩

/-- `wp` implies `wlp` (by determinism of `BigStep`). -/
theorem wp_implies_wlp (c : Stmt) (Q : Assertion) :
    ValidImpl (wp c Q) (wlp c Q) := by
  intro s ⟨t, hStep, hQ⟩ t' hStep'
  exact bigStep_deterministic hStep' hStep ▸ hQ

/-- Conjunctivity of `wlp`: `wlp c (Q₁ ∧ Q₂) ↔ wlp c Q₁ ∧ wlp c Q₂`. -/
theorem wlp_and (c : Stmt) (Q₁ Q₂ : Assertion) (s : State) :
    wlp c (andAssn Q₁ Q₂) s ↔ andAssn (wlp c Q₁) (wlp c Q₂) s :=
  ⟨fun h => ⟨fun t hs => (h t hs).1, fun t hs => (h t hs).2⟩,
   fun ⟨h₁, h₂⟩ t hs => ⟨h₁ t hs, h₂ t hs⟩⟩

/-- Unit law for `wlp`: `wlp c ⊤` is identically true. -/
theorem wlp_true (c : Stmt) (s : State) : wlp c trueAssn s ↔ trueAssn s :=
  ⟨fun _ => trivial, fun _ _ _ => trivial⟩

/-- Conjunctivity of `wp` (deterministic programs preserve binary conjunction). -/
theorem wp_and (c : Stmt) (Q₁ Q₂ : Assertion) (s : State) :
    wp c (andAssn Q₁ Q₂) s ↔ andAssn (wp c Q₁) (wp c Q₂) s := by
  constructor
  · rintro ⟨t, hStep, h₁, h₂⟩
    exact ⟨⟨t, hStep, h₁⟩, ⟨t, hStep, h₂⟩⟩
  · rintro ⟨⟨t₁, h₁, hQ₁⟩, ⟨t₂, h₂, hQ₂⟩⟩
    have heq := bigStep_deterministic h₁ h₂
    subst heq
    exact ⟨t₁, h₁, hQ₁, hQ₂⟩

/-- Disjunctivity of `wp`. -/
theorem wp_or (c : Stmt) (Q₁ Q₂ : Assertion) (s : State) :
    wp c (orAssn Q₁ Q₂) s ↔ orAssn (wp c Q₁) (wp c Q₂) s := by
  constructor
  · rintro ⟨t, hStep, h₁ | h₂⟩
    · exact Or.inl ⟨t, hStep, h₁⟩
    · exact Or.inr ⟨t, hStep, h₂⟩
  · rintro (⟨t, hStep, h₁⟩ | ⟨t, hStep, h₂⟩)
    · exact ⟨t, hStep, Or.inl h₁⟩
    · exact ⟨t, hStep, Or.inr h₂⟩

/-- Disjunctivity of `sp`. -/
theorem sp_or (P₁ P₂ : Assertion) (c : Stmt) (t : State) :
    sp (orAssn P₁ P₂) c t ↔ orAssn (sp P₁ c) (sp P₂ c) t := by
  constructor
  · rintro ⟨s, h₁ | h₂, hStep⟩
    · exact Or.inl ⟨s, h₁, hStep⟩
    · exact Or.inr ⟨s, h₂, hStep⟩
  · rintro (⟨s, h₁, hStep⟩ | ⟨s, h₂, hStep⟩)
    · exact ⟨s, Or.inl h₁, hStep⟩
    · exact ⟨s, Or.inr h₂, hStep⟩

/-- Bottom law for `sp`: `sp ⊥ c` is identically false. -/
theorem sp_false (c : Stmt) (t : State) : sp falseAssn c t ↔ falseAssn t :=
  ⟨fun ⟨_, hF, _⟩ => hF, fun hF => False.elim hF⟩

/-- Duality between `wp` and `wlp` on deterministic programs:
`wp c Q s ↔ ¬ wlp c (¬ Q) s`. -/
theorem wp_iff_not_wlp_not (c : Stmt) (Q : Assertion) (s : State) :
    wp c Q s ↔ ¬ wlp c (notAssn Q) s := by
  constructor
  · rintro ⟨t, hStep, hQ⟩ hW
    exact hW t hStep hQ
  · intro hNot
    by_contra hNo
    apply hNot
    intro t hStep hQ
    exact hNo ⟨t, hStep, hQ⟩

/-! ## Section 8: Compositional `wlp`, `wp`, and `sp` Equations -/

/-- Compositional `wlp` equation for `skip`. -/
@[simp] theorem wlp_skip (Q : Assertion) : wlp .skip Q = Q := by
  funext s
  exact propext ⟨fun h => h s (.skip s), fun hQ t hStep => by cases hStep; exact hQ⟩

/-- Compositional `wlp` equation for assignment `assign x a`. -/
@[simp] theorem wlp_assign (x : Var) (a : AExpr) (Q : Assertion) :
    wlp (.assign x a) Q = substAssn Q x a := by
  funext s
  exact propext ⟨fun h => h _ (.assign x a s), fun hQ t hStep => by cases hStep; exact hQ⟩

/-- Compositional `wlp` equation for sequential composition `seq c₁ c₂`. -/
theorem wlp_seq (c₁ c₂ : Stmt) (Q : Assertion) :
    wlp (.seq c₁ c₂) Q = wlp c₁ (wlp c₂ Q) := by
  funext s
  exact propext
    ⟨fun h m h₁ t h₂ => h t (.seq h₁ h₂),
     fun h t hSeq => by cases hSeq with | seq h₁ h₂ => exact h _ h₁ _ h₂⟩

/-- Compositional `wlp` equation for conditional branching `ifElse b c₁ c₂`. -/
theorem wlp_ifElse (b : BExpr) (c₁ c₂ : Stmt) (Q : Assertion) :
    wlp (.ifElse b c₁ c₂) Q =
      andAssn (impAssn (bAssn b) (wlp c₁ Q)) (impAssn (notAssn (bAssn b)) (wlp c₂ Q)) := by
  funext s
  refine propext ⟨?_, ?_⟩
  · intro h
    refine ⟨fun hb t h₁ => h t (.ifTrue hb h₁), fun hnb t h₂ => ?_⟩
    have hb : bEval b s = false := Bool.eq_false_iff.mpr hnb
    exact h t (.ifFalse hb h₂)
  · rintro ⟨h₁, h₂⟩ t hIf
    cases hIf with
    | ifTrue hb hStep => exact h₁ hb t hStep
    | ifFalse hb hStep =>
      have hnb : ¬ bAssn b s := by simp [bAssn, hb]
      exact h₂ hnb t hStep

/-- Exact fixed-point unfolding equation for `wlp (.whileLoop b c) Q`. -/
theorem wlp_while_unfold (b : BExpr) (c : Stmt) (Q : Assertion) (s : State) :
    wlp (.whileLoop b c) Q s ↔
      (bEval b s = true → wlp c (wlp (.whileLoop b c) Q) s) ∧
      (bEval b s = false → Q s) := by
  constructor
  · intro h
    refine ⟨fun hb m hBody t hRest => h t (.whileTrue hb hBody hRest),
            fun hb => h s (.whileFalse hb)⟩
  · rintro ⟨hT, hF⟩ t hW
    cases hW with
    | whileFalse hb => exact hF hb
    | whileTrue hb hBody hRest => exact hT hb _ hBody t hRest

/-- Greatest fixed-point characterization of `wlp (.whileLoop b c) Q`: any post-fixpoint `I` of the
loop transformer lies below `wlp (.whileLoop b c) Q`. -/
theorem wlp_while_gfp {b : BExpr} {c : Stmt} {Q I : Assertion}
    (hInv : ∀ s, I s →
      (bEval b s = true → wlp c I s) ∧ (bEval b s = false → Q s)) :
    ValidImpl I (wlp (.whileLoop b c) Q) := by
  intro s hI t hW
  obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hW
  have hgen : ∀ k s t, WhileIter b c k s t → I s → Q t := by
    intro k s t hIter
    induction hIter with
    | zero hb => intro hIs; exact (hInv _ hIs).2 hb
    | succ hb hBody _ ih =>
      intro hIs
      exact ih ((hInv _ hIs).1 hb _ hBody)
  exact hgen k s t hk hI

/-- Finite-iteration `wlp` approximant `wlpWhileIter b c Q k`: holds on `s` if whenever the loop
terminates in `k` iterations, the exit store satisfies `Q`. -/
def wlpWhileIter (b : BExpr) (c : Stmt) (Q : Assertion) : ℕ → Assertion
  | 0 => impAssn (notAssn (bAssn b)) Q
  | k + 1 => impAssn (bAssn b) (wlp c (wlpWhileIter b c Q k))

/-- Exact pointwise characterization of `wlpWhileIter b c Q k` via `WhileIter`. -/
theorem wlpWhileIter_iff (b : BExpr) (c : Stmt) (Q : Assertion) (k : ℕ) (s : State) :
    wlpWhileIter b c Q k s ↔ ∀ t, WhileIter b c k s t → Q t := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro h t ht
      cases ht with
      | zero hb =>
        have hnb : ¬ bAssn b s := by simp [bAssn, hb]
        exact h hnb
    · intro h hnb
      have hb : bEval b s = false := Bool.eq_false_iff.mpr hnb
      exact h s (.zero hb)
  | succ k ih =>
    constructor
    · intro h t ht
      cases ht with
      | succ hb hBody hRest =>
        exact (ih _).mp (h hb _ hBody) t hRest
    · intro h hb m hBody
      exact (ih m).mpr (fun t hRest => h t (.succ hb hBody hRest))

/-- `wlp (.whileLoop b c) Q` is the countable intersection of all finite-iteration approximants
`wlpWhileIter b c Q k`. -/
theorem wlp_while_iff_forall_iter (b : BExpr) (c : Stmt) (Q : Assertion) (s : State) :
    wlp (.whileLoop b c) Q s ↔ ∀ k, wlpWhileIter b c Q k s := by
  constructor
  · intro h k
    exact (wlpWhileIter_iff b c Q k s).mpr
      (fun t ht => h t (bigStep_while_iff_exists_iter.mpr ⟨k, ht⟩))
  · intro h t hW
    obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hW
    exact (wlpWhileIter_iff b c Q k s).mp (h k) t hk

/-- Compositional `wp` equation for `skip`. -/
@[simp] theorem wp_skip (Q : Assertion) : wp .skip Q = Q := by
  funext s
  exact propext ⟨fun ⟨t, h, hQ⟩ => by cases h; exact hQ, fun hQ => ⟨s, .skip s, hQ⟩⟩

/-- Compositional `wp` equation for assignment `assign x a`. -/
@[simp] theorem wp_assign (x : Var) (a : AExpr) (Q : Assertion) :
    wp (.assign x a) Q = substAssn Q x a := by
  funext s
  exact propext
    ⟨fun ⟨t, h, hQ⟩ => by cases h; exact hQ,
     fun hQ => ⟨s.update x (aEval a s), .assign x a s, hQ⟩⟩

/-- Compositional `wp` equation for sequential composition `seq c₁ c₂`. -/
theorem wp_seq (c₁ c₂ : Stmt) (Q : Assertion) :
    wp (.seq c₁ c₂) Q = wp c₁ (wp c₂ Q) := by
  funext s
  exact propext
    ⟨fun ⟨t, hSeq, hQ⟩ => by
      cases hSeq with | seq h₁ h₂ => exact ⟨_, h₁, t, h₂, hQ⟩,
     fun ⟨m, h₁, t, h₂, hQ⟩ => ⟨t, .seq h₁ h₂, hQ⟩⟩

/-- Compositional `wp` equation for conditional branching `ifElse b c₁ c₂`. -/
theorem wp_ifElse (b : BExpr) (c₁ c₂ : Stmt) (Q : Assertion) :
    wp (.ifElse b c₁ c₂) Q =
      orAssn (andAssn (bAssn b) (wp c₁ Q)) (andAssn (notAssn (bAssn b)) (wp c₂ Q)) := by
  funext s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, hIf, hQ⟩
    cases hIf with
    | ifTrue hb h₁ => exact Or.inl ⟨hb, t, h₁, hQ⟩
    | ifFalse hb h₂ =>
      have hnb : notAssn (bAssn b) s := by simp [notAssn, bAssn, hb]
      exact Or.inr ⟨hnb, t, h₂, hQ⟩
  · rintro (⟨hb, t, h₁, hQ⟩ | ⟨hnb, t, h₂, hQ⟩)
    · exact ⟨t, .ifTrue hb h₁, hQ⟩
    · have hb : bEval b s = false := Bool.eq_false_iff.mpr hnb
      exact ⟨t, .ifFalse hb h₂, hQ⟩

/-- Exact fixed-point unfolding equation for `wp (.whileLoop b c) Q`. -/
theorem wp_while_unfold (b : BExpr) (c : Stmt) (Q : Assertion) (s : State) :
    wp (.whileLoop b c) Q s ↔
      (bEval b s = false ∧ Q s) ∨
      (bEval b s = true ∧ wp c (wp (.whileLoop b c) Q) s) := by
  constructor
  · rintro ⟨t, hW, hQ⟩
    cases hW with
    | whileFalse hb => exact Or.inl ⟨hb, hQ⟩
    | whileTrue hb hBody hRest => exact Or.inr ⟨hb, _, hBody, t, hRest, hQ⟩
  · rintro (⟨hb, hQ⟩ | ⟨hb, m, hBody, t, hRest, hQ⟩)
    · exact ⟨s, .whileFalse hb, hQ⟩
    · exact ⟨t, .whileTrue hb hBody hRest, hQ⟩

/-- Least fixed-point characterization of `wp (.whileLoop b c) Q`: any pre-fixpoint `I` of the
total loop transformer lies above `wp (.whileLoop b c) Q`. -/
theorem wp_while_lfp {b : BExpr} {c : Stmt} {Q I : Assertion}
    (hPre : ∀ s, ((bEval b s = false ∧ Q s) ∨ (bEval b s = true ∧ wp c I s)) → I s) :
    ValidImpl (wp (.whileLoop b c) Q) I := by
  intro s ⟨t, hW, hQ⟩
  obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hW
  have hgen : ∀ k s t, WhileIter b c k s t → Q t → I s := by
    intro k s t hIter
    induction hIter with
    | zero hb => intro hQt; exact hPre _ (Or.inl ⟨hb, hQt⟩)
    | succ hb hBody _ ih => intro hQt; exact hPre _ (Or.inr ⟨hb, _, hBody, ih hQt⟩)
  exact hgen k s t hk hQ

/-- Compositional `sp` equation for `skip`. -/
@[simp] theorem sp_skip (P : Assertion) : sp P .skip = P := by
  funext t
  exact propext ⟨fun ⟨s, hP, h⟩ => by cases h; exact hP, fun hP => ⟨t, hP, .skip t⟩⟩

/-- Compositional `sp` equation for assignment `assign x a` (Floyd's strongest postcondition). -/
theorem sp_assign (P : Assertion) (x : Var) (a : AExpr) (t : State) :
    sp P (.assign x a) t ↔ ∃ v : ℕ, P (t.update x v) ∧ t x = aEval a (t.update x v) := by
  constructor
  · rintro ⟨s, hP, h⟩
    cases h
    refine ⟨s x, ?_, ?_⟩
    · rw [State.update_overwrite, State.update_same]; exact hP
    · rw [State.update_overwrite, State.update_same, State.update_eq]
  · rintro ⟨v, hP, hEq⟩
    refine ⟨t.update x v, hP, ?_⟩
    have hStep : BigStep (.assign x a) (t.update x v)
        ((t.update x v).update x (aEval a (t.update x v))) := .assign x a (t.update x v)
    have hupd : (t.update x v).update x (aEval a (t.update x v)) = t := by
      rw [State.update_overwrite, ← hEq, State.update_same]
    rwa [hupd] at hStep

/-- Compositional `sp` equation for sequential composition `seq c₁ c₂`. -/
theorem sp_seq (P : Assertion) (c₁ c₂ : Stmt) :
    sp P (.seq c₁ c₂) = sp (sp P c₁) c₂ := by
  funext t
  exact propext
    ⟨fun ⟨s, hP, hSeq⟩ => by cases hSeq with | seq h₁ h₂ => exact ⟨_, ⟨s, hP, h₁⟩, h₂⟩,
     fun ⟨m, ⟨s, hP, h₁⟩, h₂⟩ => ⟨s, hP, .seq h₁ h₂⟩⟩

/-- Compositional `sp` equation for conditional branching `ifElse b c₁ c₂`. -/
theorem sp_ifElse (P : Assertion) (b : BExpr) (c₁ c₂ : Stmt) :
    sp P (.ifElse b c₁ c₂) =
      orAssn (sp (andAssn P (bAssn b)) c₁) (sp (andAssn P (notAssn (bAssn b))) c₂) := by
  funext t
  refine propext ⟨?_, ?_⟩
  · rintro ⟨s, hP, hIf⟩
    cases hIf with
    | ifTrue hb h₁ => exact Or.inl ⟨s, ⟨hP, hb⟩, h₁⟩
    | ifFalse hb h₂ =>
      have hnb : notAssn (bAssn b) s := by simp [notAssn, bAssn, hb]
      exact Or.inr ⟨s, ⟨hP, hnb⟩, h₂⟩
  · rintro (⟨s, ⟨hP, hb⟩, h₁⟩ | ⟨s, ⟨hP, hnb⟩, h₂⟩)
    · exact ⟨s, hP, .ifTrue hb h₁⟩
    · have hb : bEval b s = false := Bool.eq_false_iff.mpr hnb
      exact ⟨s, hP, .ifFalse hb h₂⟩

/-- Every store in `sp P (.whileLoop b c)` falsifies the loop guard `b`. -/
theorem sp_while_guard_false (P : Assertion) (b : BExpr) (c : Stmt) {t : State}
    (ht : sp P (.whileLoop b c) t) : bEval b t = false := by
  obtain ⟨s, _, hW⟩ := ht
  obtain ⟨k, hk⟩ := bigStep_while_iff_exists_iter.mp hW
  have hgen : ∀ k s t, WhileIter b c k s t → bEval b t = false := by
    intro k s t hIter
    induction hIter with
    | zero hb => exact hb
    | succ _ _ _ ih => exact ih
  exact hgen k s t hk

end PNP.Cook78WhileSemanticsCore
