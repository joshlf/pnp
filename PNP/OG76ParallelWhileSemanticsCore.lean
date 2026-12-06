/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Shared-Memory Parallel `While` Language & Interleaving Semantics (Owicki & Gries 1976)

This module formalizes the concrete shared-memory parallel `While` language with annotated
commands, atomic conditional critical sections (`await b do c end`), parallel composition
(`cobegin c₁ ‖ ... ‖ c_n coend`), and interleaving small-step operational semantics from
Susan Owicki and David Gries (*An axiomatic proof technique for parallel programs I*,
*Acta Informatica* **6**(4):319–340, 1976, `doi:10.1007/bf00268134`).

## Main Components

1. **Stores, Expressions, and Assertions (`Section 1`):**
   - Program variables (`Var := Nat`), values (`Val := Nat`), shared-memory states
     (`State := Var → Val`), functional state update (`updateState`), and agreement off a
     variable list (`AgreeOff`).
   - Arithmetic expressions (`AExpr`) and Boolean expressions (`BExpr`) with evaluators,
     syntactic variable sets, and coincidence theorems under `AgreeOff`.
   - Shallowly embedded state assertions (`Assn := State → Prop`), entailment (`aEntails`),
     syntactic substitution (`aSubst`), and variable independence (`AssnIndep`, `AssnIndepSet`,
     `OnlyDependsOn`).
2. **Sequential Atomic Bodies (`Section 2`):**
   - Sequential commands `SeqCmd` (`skip`, `assign`, `seq`, `ite`, `whileLoop`) executed
     atomically inside `await b do body end` blocks, with big-step operational semantics
     `SeqEval`, determinism (`seqEval_deterministic`), non-modified-variable preservation
     (`seqEval_preserves_unmodified`), and a sound fuel-bounded computable evaluator
     (`seqEvalFuel`, `seqEvalFuel_sound`).
3. **Annotated Parallel Commands & Interleaving Small-Step Semantics (`Section 3`):**
   - Annotated commands `AnnCmd` (`skip`, `assign`, `seq`, `ite`, `whileLoop`, `await`,
     `cobegin`), where every atomic action and control point carries its precondition assertion
     and every thread in `cobegin` carries its target postcondition.
   - Interleaving small-step semantics `PStep` and its reflexive-transitive closure `PStepStar`
     on `(AnnCmd × State)`, together with `entryPre`, `PartialCorrect`, and structural
     congruence lemmas (`pStepStar_seq_left`, `pStepStar_cobegin_thread`).
4. **Atomicity, Frame-Variable Preservation, & Executable Schedules (`Section 4`):**
   - **Await Atomicity (`og76_await_atomicity`):** an `await` statement blocks whenever its guard
     is false and otherwise executes its entire sequential body in one indivisible step directly
     to `skip`, with zero observable intermediate states.
   - **Modified-Variable Preservation (`pStep_preserves_unmodified`,
     `pStepStar_preserves_unmodified`):** every small step and multi-step interleaving leaves
     every variable outside `AnnCmd.modVars` unchanged.
   - **Annotation Independence (`SameSkeleton`, `pStepStar_sameSkeleton`):** operational
     execution depends strictly on command structure and ignores proof annotations.
   - **Sound Computable Schedule Executor (`execStep`, `execSchedule`, `execSchedule_sound`):**
     enables kernel-checked concrete interleaving witnesses via `rfl` / `decide`.

## Prior Art

The parallel `While` language with `await` conditional critical sections and `cobegin ... coend`
originates in Hoare (1969, 1972) and Owicki and Gries (1976, `doi:10.1007/bf00268134`), with
compositional extensions in Jones (1983) Rely-Guarantee. Notable prior mechanizations of
Owicki–Gries semantics and proof systems include Nieto's Isabelle/HOL `HOL-Hoare_Parallel`
library, Preoteasa's PVS/Isabelle formalizations, and Coq and Lean Owicki–Gries developments.
-/

set_option autoImplicit false

namespace PNP.OG76ParallelWhileSemanticsCore

/-! ## Section 1: Variables, States, Expressions, and Assertions -/

/-- Program variable identifier. -/
abbrev Var := Nat

/-- Shared-memory value domain. -/
abbrev Val := Nat

/-- Shared-memory state mapping each variable to its current value. -/
abbrev State := Var → Val

/-- Functional state update replacing the value of variable `x` with `v`. -/
def updateState (σ : State) (x : Var) (v : Val) : State :=
  fun y => if y = x then v else σ y

/-- Reading back the updated variable returns the newly written value. -/
@[simp] theorem updateState_eq (σ : State) (x : Var) (v : Val) :
    updateState σ x v x = v := by
  simp [updateState]

/-- Reading a variable distinct from the updated variable returns its prior value. -/
@[simp] theorem updateState_ne (σ : State) {x y : Var} (h : y ≠ x) (v : Val) :
    updateState σ x v y = σ y := by
  simp [updateState, h]

/-- Updating variable `x` to its existing value leaves the state unchanged. -/
theorem updateState_same (σ : State) (x : Var) :
    updateState σ x (σ x) = σ := by
  funext y
  by_cases h : y = x <;> simp [updateState, h]

/-- A second update to the same variable overwrites the first update. -/
@[simp] theorem updateState_shadow (σ : State) (x : Var) (v₁ v₂ : Val) :
    updateState (updateState σ x v₁) x v₂ = updateState σ x v₂ := by
  funext y
  by_cases h : y = x <;> simp [updateState, h]

/-- Updates to distinct variables commute. -/
theorem updateState_comm (σ : State) {x y : Var} (h : x ≠ y) (v₁ v₂ : Val) :
    updateState (updateState σ x v₁) y v₂ = updateState (updateState σ y v₂) x v₁ := by
  funext z
  by_cases hzx : z = x <;> by_cases hzy : z = y
  · exfalso; exact h (hzx.symm.trans hzy)
  · simp [updateState, hzx, h]
  · simp [updateState, hzy, h.symm]
  · simp [updateState, hzx, hzy]

/-- Two states agree off a finite variable list `A` if they have identical values on all `v ∉ A`. -/
def AgreeOff (A : List Var) (σ₁ σ₂ : State) : Prop :=
  ∀ v : Var, v ∉ A → σ₁ v = σ₂ v

/-- `AgreeOff A` is reflexive. -/
theorem agreeOff_refl (A : List Var) (σ : State) : AgreeOff A σ σ :=
  fun _ _ => rfl

/-- `AgreeOff A` is symmetric. -/
theorem agreeOff_symm {A : List Var} {σ₁ σ₂ : State} (h : AgreeOff A σ₁ σ₂) :
    AgreeOff A σ₂ σ₁ :=
  fun v hv => (h v hv).symm

/-- `AgreeOff A` is transitive. -/
theorem agreeOff_trans {A : List Var} {σ₁ σ₂ σ₃ : State}
    (h₁ : AgreeOff A σ₁ σ₂) (h₂ : AgreeOff A σ₂ σ₃) : AgreeOff A σ₁ σ₃ :=
  fun v hv => (h₁ v hv).trans (h₂ v hv)

/-- `AgreeOff` is monotone in the excluded variable list `A`. -/
theorem agreeOff_mono {A B : List Var} {σ₁ σ₂ : State}
    (hsub : ∀ v ∈ A, v ∈ B) (h : AgreeOff A σ₁ σ₂) : AgreeOff B σ₁ σ₂ :=
  fun v hv => h v (fun hA => hv (hsub v hA))

/-- Updating a variable belonging to `A` preserves `AgreeOff A`. -/
theorem agreeOff_update_left {A : List Var} {σ₁ σ₂ : State} {x : Var} (hx : x ∈ A) (v : Val)
    (h : AgreeOff A σ₁ σ₂) : AgreeOff A (updateState σ₁ x v) σ₂ := by
  intro y hy
  have hne : y ≠ x := fun heq => hy (heq ▸ hx)
  rw [updateState_ne _ hne]
  exact h y hy

/-- Updating the same variable to the same value in both states preserves `AgreeOff A`. -/
theorem agreeOff_update_both {A : List Var} {σ₁ σ₂ : State} (x : Var) (v : Val)
    (h : AgreeOff A σ₁ σ₂) : AgreeOff A (updateState σ₁ x v) (updateState σ₂ x v) := by
  intro y hy
  by_cases hne : y = x
  · subst hne; simp
  · simp [updateState_ne, hne, h y hy]

/-- Agreement off the empty list is extensional state equality. -/
theorem agreeOff_nil_iff {σ₁ σ₂ : State} : AgreeOff [] σ₁ σ₂ ↔ σ₁ = σ₂ := by
  constructor
  · intro h; funext v; exact h v (by simp)
  · intro h; subst h; exact agreeOff_refl [] σ₁

/-- Arithmetic expressions over shared-memory variables. -/
inductive AExpr : Type where
  | const (n : Val) : AExpr
  | var (x : Var) : AExpr
  | add (e₁ e₂ : AExpr) : AExpr
  | sub (e₁ e₂ : AExpr) : AExpr
  | mul (e₁ e₂ : AExpr) : AExpr
  deriving DecidableEq, Repr

/-- Evaluates an arithmetic expression in state `σ`. -/
def AExpr.eval : AExpr → State → Val
  | .const n, _ => n
  | .var x, σ => σ x
  | .add e₁ e₂, σ => e₁.eval σ + e₂.eval σ
  | .sub e₁ e₂, σ => e₁.eval σ - e₂.eval σ
  | .mul e₁ e₂, σ => e₁.eval σ * e₂.eval σ

/-- Syntactic list of variables occurring in an arithmetic expression. -/
def AExpr.vars : AExpr → List Var
  | .const _ => []
  | .var x => [x]
  | .add e₁ e₂ => e₁.vars ++ e₂.vars
  | .sub e₁ e₂ => e₁.vars ++ e₂.vars
  | .mul e₁ e₂ => e₁.vars ++ e₂.vars

/-- Coincidence lemma: arithmetic expression evaluation ignores variables outside `e.vars`. -/
theorem AExpr.eval_congr_agreeOff (e : AExpr) {A : List Var} {σ₁ σ₂ : State}
    (hdisj : ∀ v ∈ e.vars, v ∉ A) (hag : AgreeOff A σ₁ σ₂) :
    e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | const n => rfl
  | var x =>
    exact hag x (hdisj x (by simp [AExpr.vars]))
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [AExpr.eval]
    rw [ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [AExpr.eval]
    rw [ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv))]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [AExpr.eval]
    rw [ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv))]

/-- Boolean expressions used in conditionals, loops, and `await` guards. -/
inductive BExpr : Type where
  | btrue : BExpr
  | bfalse : BExpr
  | eq (e₁ e₂ : AExpr) : BExpr
  | lt (e₁ e₂ : AExpr) : BExpr
  | le (e₁ e₂ : AExpr) : BExpr
  | not (b : BExpr) : BExpr
  | and (b₁ b₂ : BExpr) : BExpr
  | or (b₁ b₂ : BExpr) : BExpr
  deriving DecidableEq, Repr

/-- Evaluates a Boolean expression in state `σ`. -/
def BExpr.eval : BExpr → State → Bool
  | .btrue, _ => true
  | .bfalse, _ => false
  | .eq e₁ e₂, σ => decide (e₁.eval σ = e₂.eval σ)
  | .lt e₁ e₂, σ => decide (e₁.eval σ < e₂.eval σ)
  | .le e₁ e₂, σ => decide (e₁.eval σ ≤ e₂.eval σ)
  | .not b, σ => !(b.eval σ)
  | .and b₁ b₂, σ => b₁.eval σ && b₂.eval σ
  | .or b₁ b₂, σ => b₁.eval σ || b₂.eval σ

/-- Syntactic list of variables occurring in a Boolean expression. -/
def BExpr.vars : BExpr → List Var
  | .btrue => []
  | .bfalse => []
  | .eq e₁ e₂ => e₁.vars ++ e₂.vars
  | .lt e₁ e₂ => e₁.vars ++ e₂.vars
  | .le e₁ e₂ => e₁.vars ++ e₂.vars
  | .not b => b.vars
  | .and b₁ b₂ => b₁.vars ++ b₂.vars
  | .or b₁ b₂ => b₁.vars ++ b₂.vars

/-- Coincidence lemma: Boolean expression evaluation ignores variables outside `b.vars`. -/
theorem BExpr.eval_congr_agreeOff (b : BExpr) {A : List Var} {σ₁ σ₂ : State}
    (hdisj : ∀ v ∈ b.vars, v ∉ A) (hag : AgreeOff A σ₁ σ₂) :
    b.eval σ₁ = b.eval σ₂ := by
  induction b with
  | btrue => rfl
  | bfalse => rfl
  | eq e₁ e₂ =>
    simp only [BExpr.eval]
    rw [e₁.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_left _ hv)) hag,
        e₂.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_right _ hv)) hag]
  | lt e₁ e₂ =>
    simp only [BExpr.eval]
    rw [e₁.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_left _ hv)) hag,
        e₂.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_right _ hv)) hag]
  | le e₁ e₂ =>
    simp only [BExpr.eval]
    rw [e₁.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_left _ hv)) hag,
        e₂.eval_congr_agreeOff (fun v hv => hdisj v (List.mem_append_right _ hv)) hag]
  | not b ih =>
    simp only [BExpr.eval]
    rw [ih hdisj]
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [BExpr.eval]
    rw [ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv))]
  | or b₁ b₂ ih₁ ih₂ =>
    simp only [BExpr.eval]
    rw [ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv))]

/-- Shallowly embedded state assertions over shared memory. -/
abbrev Assn := State → Prop

/-- Constant true assertion. -/
def aTrue : Assn := fun _ => True

/-- Constant false assertion. -/
def aFalse : Assn := fun _ => False

/-- Conjunction of two assertions. -/
def aAnd (P Q : Assn) : Assn := fun σ => P σ ∧ Q σ

/-- Disjunction of two assertions. -/
def aOr (P Q : Assn) : Assn := fun σ => P σ ∨ Q σ

/-- Negation of an assertion. -/
def aNot (P : Assn) : Assn := fun σ => ¬ P σ

/-- Implication between two assertions. -/
def aImp (P Q : Assn) : Assn := fun σ => P σ → Q σ

/-- Assertion stating that Boolean guard `b` evaluates to `true`. -/
def aBExpr (b : BExpr) : Assn := fun σ => b.eval σ = true

/-- Assertion stating that Boolean guard `b` evaluates to `false`. -/
def aBNot (b : BExpr) : Assn := fun σ => b.eval σ = false

/-- Semantic substitution `P[e/x]`, evaluating `P` after updating `x` to `e.eval σ`. -/
def aSubst (P : Assn) (x : Var) (e : AExpr) : Assn :=
  fun σ => P (updateState σ x (e.eval σ))

/-- Semantic entailment between assertions (`P ⊢ Q`). -/
def aEntails (P Q : Assn) : Prop :=
  ∀ σ : State, P σ → Q σ

/-- Semantic independence of assertion `P` from a single variable `x`. -/
def AssnIndep (P : Assn) (x : Var) : Prop :=
  ∀ (σ : State) (v : Val), P (updateState σ x v) ↔ P σ

/-- Semantic independence of assertion `P` from a finite variable list `A`. -/
def AssnIndepSet (P : Assn) (A : List Var) : Prop :=
  ∀ (σ₁ σ₂ : State), AgreeOff A σ₁ σ₂ → (P σ₁ ↔ P σ₂)

/-- Predicate stating that assertion `P` depends solely on the value of variable `x`. -/
def OnlyDependsOn (x : Var) (P : Assn) : Prop :=
  ∀ (σ₁ σ₂ : State), σ₁ x = σ₂ x → (P σ₁ ↔ P σ₂)

/-- Every assertion is independent of the empty variable list. -/
theorem assnIndepSet_nil (P : Assn) : AssnIndepSet P [] := by
  intro σ₁ σ₂ hag
  rw [agreeOff_nil_iff.mp hag]

/-- Independence from a finite list `A` is equivalent to pointwise independence from every `x ∈ A`. -/
theorem assnIndepSet_iff_forall_indep (P : Assn) (A : List Var) :
    AssnIndepSet P A ↔ ∀ x ∈ A, AssnIndep P x := by
  constructor
  · intro h x hx σ v
    exact h (updateState σ x v) σ (agreeOff_update_left hx v (agreeOff_refl A σ))
  · induction A with
    | nil =>
      intro _
      exact assnIndepSet_nil P
    | cons a as ih =>
      intro hall σ₁ σ₂ hag
      have ha : AssnIndep P a := hall a (List.mem_cons_self ..)
      have has : AssnIndepSet P as := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
      have hag' : AgreeOff as (updateState σ₁ a (σ₂ a)) σ₂ := by
        intro v hv
        by_cases hva : v = a
        · subst hva; simp
        · rw [updateState_ne _ hva]
          exact hag v (by simp [hva, hv])
      exact (ha σ₁ (σ₂ a)).symm.trans (has (updateState σ₁ a (σ₂ a)) σ₂ hag')

/-- An assertion depending solely on `x` is independent of any variable list not containing `x`. -/
theorem assnIndepSet_of_onlyDependsOn {x : Var} {P : Assn} {A : List Var}
    (hdep : OnlyDependsOn x P) (hx : x ∉ A) : AssnIndepSet P A := by
  intro σ₁ σ₂ hag
  exact hdep σ₁ σ₂ (hag x hx)

/-- An assertion depending solely on `x` is independent of every variable `y ≠ x`. -/
theorem assnIndep_of_onlyDependsOn {x y : Var} {P : Assn}
    (hdep : OnlyDependsOn x P) (hne : y ≠ x) : AssnIndep P y := by
  intro σ v
  exact hdep (updateState σ y v) σ (updateState_ne σ hne.symm v)

/-- `aTrue` is independent of any variable list. -/
theorem assnIndepSet_aTrue (A : List Var) : AssnIndepSet aTrue A :=
  fun _ _ _ => Iff.rfl

/-- `aAnd` preserves independence from `A`. -/
theorem assnIndepSet_aAnd {P Q : Assn} {A : List Var}
    (hP : AssnIndepSet P A) (hQ : AssnIndepSet Q A) : AssnIndepSet (aAnd P Q) A :=
  fun σ₁ σ₂ hag => and_congr (hP σ₁ σ₂ hag) (hQ σ₁ σ₂ hag)

/-- `aBExpr b` is independent of `A` whenever `b.vars` is disjoint from `A`. -/
theorem assnIndepSet_aBExpr {b : BExpr} {A : List Var}
    (hdisj : ∀ v ∈ b.vars, v ∉ A) : AssnIndepSet (aBExpr b) A := by
  intro σ₁ σ₂ hag
  simp only [aBExpr, b.eval_congr_agreeOff hdisj hag]

/-! ## Section 2: Sequential Atomic Bodies (`SeqCmd`) and Big-Step Semantics -/

/-- Sequential `While` commands executed atomically inside `await b do body end` blocks. -/
inductive SeqCmd : Type where
  | skip : SeqCmd
  | assign (x : Var) (e : AExpr) : SeqCmd
  | seq (s₁ s₂ : SeqCmd) : SeqCmd
  | ite (b : BExpr) (s₁ s₂ : SeqCmd) : SeqCmd
  | whileLoop (b : BExpr) (body : SeqCmd) : SeqCmd
  deriving DecidableEq, Repr

/-- Syntactic list of variables potentially modified by a sequential command. -/
def SeqCmd.modVars : SeqCmd → List Var
  | .skip => []
  | .assign x _ => [x]
  | .seq s₁ s₂ => s₁.modVars ++ s₂.modVars
  | .ite _ s₁ s₂ => s₁.modVars ++ s₂.modVars
  | .whileLoop _ body => body.modVars

/-- Syntactic list of all variables read or written by a sequential command. -/
def SeqCmd.usedVars : SeqCmd → List Var
  | .skip => []
  | .assign x e => x :: e.vars
  | .seq s₁ s₂ => s₁.usedVars ++ s₂.usedVars
  | .ite b s₁ s₂ => b.vars ++ s₁.usedVars ++ s₂.usedVars
  | .whileLoop b body => b.vars ++ body.usedVars

/-- Big-step operational semantics for sequential commands inside atomic `await` blocks. -/
inductive SeqEval : SeqCmd → State → State → Prop where
  | skip {σ : State} : SeqEval .skip σ σ
  | assign {x : Var} {e : AExpr} {σ : State} :
      SeqEval (.assign x e) σ (updateState σ x (e.eval σ))
  | seq {s₁ s₂ : SeqCmd} {σ₁ σ₂ σ₃ : State} :
      SeqEval s₁ σ₁ σ₂ → SeqEval s₂ σ₂ σ₃ → SeqEval (.seq s₁ s₂) σ₁ σ₃
  | iteTrue {b : BExpr} {s₁ s₂ : SeqCmd} {σ σ' : State} :
      b.eval σ = true → SeqEval s₁ σ σ' → SeqEval (.ite b s₁ s₂) σ σ'
  | iteFalse {b : BExpr} {s₁ s₂ : SeqCmd} {σ σ' : State} :
      b.eval σ = false → SeqEval s₂ σ σ' → SeqEval (.ite b s₁ s₂) σ σ'
  | whileFalse {b : BExpr} {body : SeqCmd} {σ : State} :
      b.eval σ = false → SeqEval (.whileLoop b body) σ σ
  | whileTrue {b : BExpr} {body : SeqCmd} {σ₁ σ₂ σ₃ : State} :
      b.eval σ₁ = true →
      SeqEval body σ₁ σ₂ →
      SeqEval (.whileLoop b body) σ₂ σ₃ →
      SeqEval (.whileLoop b body) σ₁ σ₃

/-- Big-step evaluation of `SeqCmd` is deterministic. -/
theorem seqEval_deterministic {s : SeqCmd} {σ σ₁ σ₂ : State}
    (h₁ : SeqEval s σ σ₁) (h₂ : SeqEval s σ σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | skip =>
    cases h₂; rfl
  | assign =>
    cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₂a h₂b =>
      have heq := ih₁ h₂a
      subst heq
      exact ih₂ h₂b
  | iteTrue hb _ ih =>
    cases h₂ with
    | iteTrue _ h₂' => exact ih h₂'
    | iteFalse hb' _ => rw [hb] at hb'; cases hb'
  | iteFalse hb _ ih =>
    cases h₂ with
    | iteTrue hb' _ => rw [hb] at hb'; cases hb'
    | iteFalse _ h₂' => exact ih h₂'
  | whileFalse hb =>
    cases h₂ with
    | whileFalse _ => rfl
    | whileTrue hb' _ _ => rw [hb] at hb'; cases hb'
  | whileTrue hb _ _ ih₁ ih₂ =>
    cases h₂ with
    | whileFalse hb' => rw [hb] at hb'; cases hb'
    | whileTrue _ h₂a h₂b =>
      have heq := ih₁ h₂a
      subst heq
      exact ih₂ h₂b

/-- Big-step sequential execution leaves every variable outside `s.modVars` unchanged. -/
theorem seqEval_preserves_unmodified {s : SeqCmd} {σ σ' : State}
    (h : SeqEval s σ σ') : ∀ v : Var, v ∉ s.modVars → σ' v = σ v := by
  induction h with
  | skip =>
    intro _ _; rfl
  | @assign x _ _ =>
    intro v hv
    have hne : v ≠ x := fun heq => hv (by simp [SeqCmd.modVars, heq])
    exact updateState_ne _ hne _
  | seq _ _ ih₁ ih₂ =>
    intro v hv
    have hv₁ : v ∉ _ := fun h => hv (List.mem_append_left _ h)
    have hv₂ : v ∉ _ := fun h => hv (List.mem_append_right _ h)
    exact (ih₂ v hv₂).trans (ih₁ v hv₁)
  | iteTrue _ _ ih =>
    intro v hv
    exact ih v (fun h => hv (List.mem_append_left _ h))
  | iteFalse _ _ ih =>
    intro v hv
    exact ih v (fun h => hv (List.mem_append_right _ h))
  | whileFalse _ =>
    intro _ _; rfl
  | whileTrue _ _ _ ih₁ ih₂ =>
    intro v hv
    exact (ih₂ v hv).trans (ih₁ v hv)

/-- Equivalence formulation: `SeqEval s σ σ'` implies `AgreeOff s.modVars σ' σ`. -/
theorem seqEval_agreeOff_modVars {s : SeqCmd} {σ σ' : State}
    (h : SeqEval s σ σ') : AgreeOff s.modVars σ' σ :=
  seqEval_preserves_unmodified h

/-- Left identity of `SeqCmd.skip` for `SeqEval`. -/
theorem seqEval_seq_skip_left_iff {s : SeqCmd} {σ σ' : State} :
    SeqEval (.seq .skip s) σ σ' ↔ SeqEval s σ σ' := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => cases h₁; exact h₂
  · intro h
    exact .seq .skip h

/-- Right identity of `SeqCmd.skip` for `SeqEval`. -/
theorem seqEval_seq_skip_right_iff {s : SeqCmd} {σ σ' : State} :
    SeqEval (.seq s .skip) σ σ' ↔ SeqEval s σ σ' := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => cases h₂; exact h₁
  · intro h
    exact .seq h .skip

/-- Fuel-bounded computable evaluator for `SeqCmd`, used in executable interleaving traces. -/
def seqEvalFuel : Nat → SeqCmd → State → Option State
  | 0, _, _ => none
  | _ + 1, .skip, σ => some σ
  | _ + 1, .assign x e, σ => some (updateState σ x (e.eval σ))
  | fuel + 1, .seq s₁ s₂, σ =>
      match seqEvalFuel fuel s₁ σ with
      | none => none
      | some σ₁ => seqEvalFuel fuel s₂ σ₁
  | fuel + 1, .ite b s₁ s₂, σ =>
      if b.eval σ then seqEvalFuel fuel s₁ σ else seqEvalFuel fuel s₂ σ
  | fuel + 1, .whileLoop b body, σ =>
      if b.eval σ then
        match seqEvalFuel fuel body σ with
        | none => none
        | some σ₁ => seqEvalFuel fuel (.whileLoop b body) σ₁
      else
        some σ

/-- Soundness of the computable `seqEvalFuel` evaluator with respect to `SeqEval`. -/
theorem seqEvalFuel_sound :
    ∀ {fuel : Nat} {s : SeqCmd} {σ σ' : State},
      seqEvalFuel fuel s σ = some σ' → SeqEval s σ σ'
  | 0, _, _, _, h => by cases h
  | _ + 1, .skip, σ, σ', h => by
      simp only [seqEvalFuel, Option.some.injEq] at h
      subst h
      exact .skip
  | _ + 1, .assign x e, σ, σ', h => by
      simp only [seqEvalFuel, Option.some.injEq] at h
      subst h
      exact .assign
  | fuel + 1, .seq s₁ s₂, σ, σ', h => by
      simp only [seqEvalFuel] at h
      cases h₁ : seqEvalFuel fuel s₁ σ with
      | none => rw [h₁] at h; cases h
      | some σ₁ =>
        rw [h₁] at h
        exact .seq (seqEvalFuel_sound h₁) (seqEvalFuel_sound h)
  | fuel + 1, .ite b s₁ s₂, σ, σ', h => by
      simp only [seqEvalFuel] at h
      cases hb : b.eval σ with
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact .iteTrue hb (seqEvalFuel_sound h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact .iteFalse hb (seqEvalFuel_sound h)
  | fuel + 1, .whileLoop b body, σ, σ', h => by
      simp only [seqEvalFuel] at h
      cases hb : b.eval σ with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .whileFalse hb
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases h₁ : seqEvalFuel fuel body σ with
        | none => rw [h₁] at h; cases h
        | some σ₁ =>
          rw [h₁] at h
          exact .whileTrue hb (seqEvalFuel_sound h₁) (seqEvalFuel_sound h)

/-! ## Section 3: Annotated Parallel Commands (`AnnCmd`) & Interleaving Semantics -/

/-- Annotated commands of the Owicki–Gries parallel `While` language.

Every atomic action (`assign`, `await`) and branching/loop construct (`ite`, `whileLoop`)
carries its precondition or invariant assertion inline; every parallel component in `cobegin`
is paired with its target postcondition assertion. Operational execution (`PStep`) ignores all
annotations. -/
inductive AnnCmd : Type where
  | skip : AnnCmd
  | assign (pre : Assn) (x : Var) (e : AExpr) : AnnCmd
  | seq (c₁ c₂ : AnnCmd) : AnnCmd
  | ite (pre : Assn) (b : BExpr) (c₁ c₂ : AnnCmd) : AnnCmd
  | whileLoop (inv : Assn) (b : BExpr) (body : AnnCmd) : AnnCmd
  | await (pre : Assn) (b : BExpr) (body : SeqCmd) : AnnCmd
  | cobegin (threads : List (AnnCmd × Assn)) : AnnCmd

/-- Boolean check testing whether an annotated command has terminated at `AnnCmd.skip`. -/
def AnnCmd.isSkip : AnnCmd → Bool
  | .skip => true
  | _ => false

mutual
/-- Entry precondition assertion of an annotated command `c` with respect to postcondition `post`.

For `skip`, the current assertion is its postcondition `post`. For a parallel composition
`cobegin ts`, the entry assertion is the conjunction of the current entry assertions of all
component threads. -/
def entryPre : AnnCmd → Assn → Assn
  | .skip, post => post
  | .assign pre _ _, _ => pre
  | .seq c₁ c₂, post => entryPre c₁ (entryPre c₂ post)
  | .ite pre _ _ _, _ => pre
  | .whileLoop inv _ _, _ => inv
  | .await pre _ _, _ => pre
  | .cobegin ts, _ => entryPreList ts

/-- Conjunction of `entryPre` across a list of parallel `(command, postcondition)` pairs. -/
def entryPreList : List (AnnCmd × Assn) → Assn
  | [] => aTrue
  | (c, Q) :: rest => fun σ => entryPre c Q σ ∧ entryPreList rest σ
end

/-- `entryPreList ts σ` holds iff `entryPre t.1 t.2 σ` holds for every thread `t ∈ ts`. -/
theorem entryPreList_iff (ts : List (AnnCmd × Assn)) (σ : State) :
    entryPreList ts σ ↔ ∀ t ∈ ts, entryPre t.1 t.2 σ := by
  induction ts with
  | nil => simp [entryPreList, aTrue]
  | cons hd tl ih =>
    rcases hd with ⟨c, Q⟩
    simp only [entryPreList, ih, List.mem_cons, forall_eq_or_imp]

/-- Simplification of `entryPre` on `AnnCmd.skip`. -/
@[simp] theorem entryPre_skip (post : Assn) : entryPre .skip post = post := rfl

/-- Simplification of `entryPre` on `AnnCmd.assign`. -/
@[simp] theorem entryPre_assign (pre : Assn) (x : Var) (e : AExpr) (post : Assn) :
    entryPre (.assign pre x e) post = pre := rfl

/-- Simplification of `entryPre` on `AnnCmd.seq`. -/
@[simp] theorem entryPre_seq (c₁ c₂ : AnnCmd) (post : Assn) :
    entryPre (.seq c₁ c₂) post = entryPre c₁ (entryPre c₂ post) := rfl

/-- Simplification of `entryPre` on `AnnCmd.ite`. -/
@[simp] theorem entryPre_ite (pre : Assn) (b : BExpr) (c₁ c₂ : AnnCmd) (post : Assn) :
    entryPre (.ite pre b c₁ c₂) post = pre := rfl

/-- Simplification of `entryPre` on `AnnCmd.whileLoop`. -/
@[simp] theorem entryPre_whileLoop (inv : Assn) (b : BExpr) (body : AnnCmd) (post : Assn) :
    entryPre (.whileLoop inv b body) post = inv := rfl

/-- Simplification of `entryPre` on `AnnCmd.await`. -/
@[simp] theorem entryPre_await (pre : Assn) (b : BExpr) (body : SeqCmd) (post : Assn) :
    entryPre (.await pre b body) post = pre := rfl

/-- Characterization of `entryPre` on `AnnCmd.cobegin`. -/
theorem entryPre_cobegin_iff (ts : List (AnnCmd × Assn)) (post : Assn) (σ : State) :
    entryPre (.cobegin ts) post σ ↔ ∀ t ∈ ts, entryPre t.1 t.2 σ :=
  entryPreList_iff ts σ

mutual
/-- Syntactic list of variables potentially modified by an annotated parallel command. -/
def AnnCmd.modVars : AnnCmd → List Var
  | .skip => []
  | .assign _ x _ => [x]
  | .seq c₁ c₂ => c₁.modVars ++ c₂.modVars
  | .ite _ _ c₁ c₂ => c₁.modVars ++ c₂.modVars
  | .whileLoop _ _ body => body.modVars
  | .await _ _ body => body.modVars
  | .cobegin ts => modVarsList ts

/-- Syntactic list of variables potentially modified across a list of parallel threads. -/
def modVarsList : List (AnnCmd × Assn) → List Var
  | [] => []
  | (c, _) :: rest => c.modVars ++ modVarsList rest
end

/-- Membership characterization for `modVarsList`. -/
theorem mem_modVarsList_iff (ts : List (AnnCmd × Assn)) (v : Var) :
    v ∈ modVarsList ts ↔ ∃ t ∈ ts, v ∈ t.1.modVars := by
  induction ts with
  | nil => simp [modVarsList]
  | cons hd tl ih =>
    rcases hd with ⟨c, Q⟩
    simp only [modVarsList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- Interleaving small-step operational semantics `PStep` on `(AnnCmd × State)`.

Atomic assignments and `await` blocks execute in a single indivisible step directly to `skip`.
In `cobegin ts`, any non-terminated thread `i` may take one small step (arbitrary nondeterministic
interleaving), and once all threads have reached `skip`, `cobegin ts` joins to `skip`. -/
inductive PStep : (AnnCmd × State) → (AnnCmd × State) → Prop where
  | assign {P : Assn} {x : Var} {e : AExpr} {σ : State} :
      PStep (.assign P x e, σ) (.skip, updateState σ x (e.eval σ))
  | seqStep {c₁ c₁' c₂ : AnnCmd} {σ σ' : State} :
      PStep (c₁, σ) (c₁', σ') →
      PStep (.seq c₁ c₂, σ) (.seq c₁' c₂, σ')
  | seqSkip {c₂ : AnnCmd} {σ : State} :
      PStep (.seq .skip c₂, σ) (c₂, σ)
  | iteTrue {P : Assn} {b : BExpr} {c₁ c₂ : AnnCmd} {σ : State} :
      b.eval σ = true →
      PStep (.ite P b c₁ c₂, σ) (c₁, σ)
  | iteFalse {P : Assn} {b : BExpr} {c₁ c₂ : AnnCmd} {σ : State} :
      b.eval σ = false →
      PStep (.ite P b c₁ c₂, σ) (c₂, σ)
  | whileTrue {inv : Assn} {b : BExpr} {body : AnnCmd} {σ : State} :
      b.eval σ = true →
      PStep (.whileLoop inv b body, σ) (.seq body (.whileLoop inv b body), σ)
  | whileFalse {inv : Assn} {b : BExpr} {body : AnnCmd} {σ : State} :
      b.eval σ = false →
      PStep (.whileLoop inv b body, σ) (.skip, σ)
  | awaitStep {P : Assn} {b : BExpr} {body : SeqCmd} {σ σ' : State} :
      b.eval σ = true →
      SeqEval body σ σ' →
      PStep (.await P b body, σ) (.skip, σ')
  | cobeginStep {ts : List (AnnCmd × Assn)} {i : Nat} {cᵢ cᵢ' : AnnCmd} {Qᵢ : Assn}
      {σ σ' : State} :
      ts[i]? = some (cᵢ, Qᵢ) →
      PStep (cᵢ, σ) (cᵢ', σ') →
      PStep (.cobegin ts, σ) (.cobegin (ts.set i (cᵢ', Qᵢ)), σ')
  | cobeginJoin {ts : List (AnnCmd × Assn)} {σ : State} :
      (∀ t ∈ ts, t.1 = .skip) →
      PStep (.cobegin ts, σ) (.skip, σ)

/-- Reflexive-transitive closure of the interleaving small-step relation `PStep`. -/
inductive PStepStar : (AnnCmd × State) → (AnnCmd × State) → Prop where
  | refl (cfg : AnnCmd × State) : PStepStar cfg cfg
  | step {cfg₁ cfg₂ cfg₃ : AnnCmd × State} :
      PStep cfg₁ cfg₂ → PStepStar cfg₂ cfg₃ → PStepStar cfg₁ cfg₃

/-- A single `PStep` embeds into `PStepStar`. -/
theorem pStepStar_single {cfg₁ cfg₂ : AnnCmd × State} (h : PStep cfg₁ cfg₂) :
    PStepStar cfg₁ cfg₂ :=
  .step h (.refl cfg₂)

/-- Transitivity of `PStepStar`. -/
theorem pStepStar_trans {cfg₁ cfg₂ cfg₃ : AnnCmd × State}
    (h₁ : PStepStar cfg₁ cfg₂) (h₂ : PStepStar cfg₂ cfg₃) : PStepStar cfg₁ cfg₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hstep _ ih => exact .step hstep (ih h₂)

/-- Semantic partial correctness over all possible interleavings of `c`. -/
def PartialCorrect (P : Assn) (c : AnnCmd) (Q : Assn) : Prop :=
  ∀ σ σ' : State, P σ → PStepStar (c, σ) (.skip, σ') → Q σ'

/-- Left congruence of `PStepStar` through sequential composition. -/
theorem pStepStar_seq_left {c₁ c₁' c₂ : AnnCmd} {σ σ' : State}
    (h : PStepStar (c₁, σ) (c₁', σ')) : PStepStar (.seq c₁ c₂, σ) (.seq c₁' c₂, σ') := by
  generalize hcfg₁ : (c₁, σ) = cfg₁ at h
  generalize hcfg₂ : (c₁', σ') = cfg₂ at h
  induction h generalizing c₁ σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    exact .refl _
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    exact .step (.seqStep hstep) (ih rfl hcfg₂)

/-- Composing a complete run of `c₁` with a run of `c₂` yields a run of `seq c₁ c₂`. -/
theorem pStepStar_seq_comp {c₁ c₂ c₂' : AnnCmd} {σ₁ σ₂ σ₃ : State}
    (h₁ : PStepStar (c₁, σ₁) (.skip, σ₂)) (h₂ : PStepStar (c₂, σ₂) (c₂', σ₃)) :
    PStepStar (.seq c₁ c₂, σ₁) (c₂', σ₃) :=
  pStepStar_trans (pStepStar_seq_left h₁) (.step .seqSkip h₂)

/-- Lifting a multi-step run of thread `i` into a multi-step run of `cobegin ts`. -/
theorem pStepStar_cobegin_thread {ts : List (AnnCmd × Assn)} {i : Nat} {cᵢ cᵢ' : AnnCmd}
    {Qᵢ : Assn} {σ σ' : State}
    (hget : ts[i]? = some (cᵢ, Qᵢ))
    (hrun : PStepStar (cᵢ, σ) (cᵢ', σ')) :
    PStepStar (.cobegin ts, σ) (.cobegin (ts.set i (cᵢ', Qᵢ)), σ') := by
  generalize hcfg₁ : (cᵢ, σ) = cfg₁ at hrun
  generalize hcfg₂ : (cᵢ', σ') = cfg₂ at hrun
  induction hrun generalizing ts cᵢ σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    have hset : ts.set i (cᵢ', Qᵢ) = ts := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j = i
      · subst hj
        have hlt : j < ts.length := (List.getElem?_eq_some_iff.mp hget).1
        rw [List.getElem?_set_self hlt, hget]
      · rw [List.getElem?_set_ne (Ne.symm hj)]
    rw [hset]
    exact .refl _
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    have hlt : i < ts.length := (List.getElem?_eq_some_iff.mp hget).1
    have hstep' : PStep (.cobegin ts, σ) (.cobegin (ts.set i (c_mid, Qᵢ)), σ_mid) :=
      .cobeginStep hget hstep
    have hget' : (ts.set i (c_mid, Qᵢ))[i]? = some (c_mid, Qᵢ) :=
      List.getElem?_set_self hlt
    have hrest := ih hget' rfl hcfg₂
    have hset_set : (ts.set i (c_mid, Qᵢ)).set i (cᵢ', Qᵢ) = ts.set i (cᵢ', Qᵢ) := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j = i
      · subst hj
        rw [List.getElem?_set_self (by simpa using hlt), List.getElem?_set_self hlt]
      · rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_set_ne (Ne.symm hj),
            List.getElem?_set_ne (Ne.symm hj)]
    rw [hset_set] at hrest
    exact .step hstep' hrest

/-- Decomposition of a complete sequential run `PStepStar (.seq c₁ c₂, σ) (.skip, σ')`
into an intermediate state `σ₁` where `c₁` terminates and `c₂` runs to completion. -/
theorem pStepStar_seq_elim {c₁ c₂ : AnnCmd} {σ σ' : State}
    (h : PStepStar (.seq c₁ c₂, σ) (.skip, σ')) :
    ∃ σ₁ : State, PStepStar (c₁, σ) (.skip, σ₁) ∧ PStepStar (c₂, σ₁) (.skip, σ') := by
  generalize hcfg₁ : (AnnCmd.seq c₁ c₂, σ) = cfg₁ at h
  generalize hcfg₂ : (AnnCmd.skip, σ') = cfg₂ at h
  induction h generalizing c₁ σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
  | @step _ cfg_mid _ hstep hrest ih =>
    subst hcfg₁
    cases hstep with
    | seqStep h₁ =>
      obtain ⟨σ₁, hrun₁, hrun₂⟩ := ih rfl hcfg₂
      exact ⟨σ₁, .step h₁ hrun₁, hrun₂⟩
    | seqSkip =>
      subst hcfg₂
      exact ⟨σ, .refl _, hrest⟩

/-! ## Section 4: Atomicity, Modified-Variable Preservation, & Executable Schedules -/

/-- `AnnCmd.skip` is strictly terminal and admits no outgoing `PStep`. -/
theorem pStep_skip_false (σ : State) (cfg : AnnCmd × State) : ¬ PStep (.skip, σ) cfg := by
  intro h
  cases h

/-- Multi-step runs starting at `AnnCmd.skip` are strictly reflexive. -/
theorem pStepStar_skip_iff {σ σ' : State} {c' : AnnCmd} :
    PStepStar (.skip, σ) (c', σ') ↔ c' = .skip ∧ σ' = σ := by
  constructor
  · intro h
    cases h with
    | refl _ => exact ⟨rfl, rfl⟩
    | step hstep _ => exact False.elim (pStep_skip_false σ _ hstep)
  · rintro ⟨rfl, rfl⟩
    exact .refl _

/-- Exact one-step characterization of `await`: fires iff `b.eval σ = true` and `SeqEval body σ σ'`,
stepping directly to `.skip`. -/
theorem pStep_await_iff {P : Assn} {b : BExpr} {body : SeqCmd} {σ σ' : State} {c' : AnnCmd} :
    PStep (.await P b body, σ) (c', σ') ↔
      c' = .skip ∧ b.eval σ = true ∧ SeqEval body σ σ' := by
  constructor
  · intro h
    cases h with
    | awaitStep hb heval => exact ⟨rfl, hb, heval⟩
  · rintro ⟨rfl, hb, heval⟩
    exact .awaitStep hb heval

/-- An `await` whose Boolean guard evaluates to `false` is completely blocked. -/
theorem pStep_await_blocked {P : Assn} {b : BExpr} {body : SeqCmd} {σ : State}
    (hb : b.eval σ = false) (cfg : AnnCmd × State) :
    ¬ PStep (.await P b body, σ) cfg := by
  intro h
  cases h with
  | awaitStep hb' _ => rw [hb] at hb'; cases hb'

/-- **Await Atomicity Theorem:** Any multi-step interleaving starting from `await P b body` is
either at the initial unexecuted state or has atomically completed `SeqEval body` and terminated
at `skip`; no intermediate command state inside `body` is ever exposed to concurrent threads. -/
theorem og76_await_atomicity {P : Assn} {b : BExpr} {body : SeqCmd} {σ σ' : State} {c' : AnnCmd}
    (h : PStepStar (.await P b body, σ) (c', σ')) :
    (c' = .await P b body ∧ σ' = σ) ∨
      (c' = .skip ∧ b.eval σ = true ∧ SeqEval body σ σ') := by
  cases h with
  | refl _ => exact Or.inl ⟨rfl, rfl⟩
  | step hstep hrest =>
    cases hstep with
    | awaitStep hb heval =>
      obtain ⟨rfl, rfl⟩ := pStepStar_skip_iff.mp hrest
      exact Or.inr ⟨rfl, hb, heval⟩

/-- One small step never introduces new variables into `AnnCmd.modVars`. -/
theorem pStep_modVars_subset {c c' : AnnCmd} {σ σ' : State}
    (h : PStep (c, σ) (c', σ')) : ∀ v ∈ c'.modVars, v ∈ c.modVars := by
  generalize hcfg₁ : (c, σ) = cfg₁ at h
  generalize hcfg₂ : (c', σ') = cfg₂ at h
  induction h generalizing c c' σ σ' with
  | assign =>
    cases hcfg₁; cases hcfg₂
    intro v hv; cases hv
  | seqStep _ ih =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    simp only [AnnCmd.modVars, List.mem_append] at hv ⊢
    rcases hv with hv₁ | hv₂
    · exact Or.inl (ih rfl rfl v hv₁)
    · exact Or.inr hv₂
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    exact List.mem_append_right _ hv
  | iteTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    exact List.mem_append_left _ hv
  | iteFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    exact List.mem_append_right _ hv
  | whileTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    simp only [AnnCmd.modVars, List.mem_append] at hv ⊢
    rcases hv with h₁ | h₂
    · exact h₁
    · exact h₂
  | whileFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv; cases hv
  | awaitStep _ _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv; cases hv
  | @cobeginStep ts i cᵢ cᵢ' Qᵢ _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    simp only [AnnCmd.modVars, mem_modVarsList_iff] at hv ⊢
    obtain ⟨t, ht, hvt⟩ := hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [List.length_set] at hj
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self] at hvt
      exact ⟨(cᵢ, Qᵢ), List.mem_of_getElem? hget, ih rfl rfl v hvt⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hvt
      exact ⟨ts[j], List.getElem_mem hj, hvt⟩
  | cobeginJoin _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv; cases hv

/-- Every small step preserves all variables outside `c.modVars`. -/
theorem pStep_preserves_unmodified {c c' : AnnCmd} {σ σ' : State}
    (h : PStep (c, σ) (c', σ')) : ∀ v : Var, v ∉ c.modVars → σ' v = σ v := by
  generalize hcfg₁ : (c, σ) = cfg₁ at h
  generalize hcfg₂ : (c', σ') = cfg₂ at h
  induction h generalizing c c' σ σ' with
  | @assign _ x _ _ =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    have hne : v ≠ x := fun heq => hv (by simp [AnnCmd.modVars, heq])
    exact updateState_ne _ hne _
  | seqStep _ ih =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    exact ih rfl rfl v (fun h₁ => hv (List.mem_append_left _ h₁))
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl
  | iteTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl
  | iteFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl
  | whileTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl
  | whileFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl
  | awaitStep _ heval =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    exact seqEval_preserves_unmodified heval v hv
  | @cobeginStep ts i cᵢ cᵢ' Qᵢ _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    intro v hv
    apply ih rfl rfl v
    intro hci
    apply hv
    rw [AnnCmd.modVars, mem_modVarsList_iff]
    exact ⟨(cᵢ, Qᵢ), List.mem_of_getElem? hget, hci⟩
  | cobeginJoin _ =>
    cases hcfg₁; cases hcfg₂
    intro _ _; rfl

/-- Multi-step interleaving execution preserves all variables outside `c.modVars`. -/
theorem pStepStar_preserves_unmodified {c c' : AnnCmd} {σ σ' : State}
    (h : PStepStar (c, σ) (c', σ')) : ∀ v : Var, v ∉ c.modVars → σ' v = σ v := by
  generalize hcfg₁ : (c, σ) = cfg₁ at h
  generalize hcfg₂ : (c', σ') = cfg₂ at h
  induction h generalizing c σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    intro _ _; rfl
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    intro v hv
    have hvmid : v ∉ c_mid.modVars := fun hmem => hv (pStep_modVars_subset hstep v hmem)
    exact (ih rfl hcfg₂ v hvmid).trans (pStep_preserves_unmodified hstep v hv)

mutual
/-- Two annotated commands have the same operational skeleton if they differ only in proof
annotations (`pre`, `inv`, and thread postconditions). -/
inductive SameSkeleton : AnnCmd → AnnCmd → Prop where
  | skip : SameSkeleton .skip .skip
  | assign {P₁ P₂ : Assn} {x : Var} {e : AExpr} :
      SameSkeleton (.assign P₁ x e) (.assign P₂ x e)
  | seq {c₁ c₁' c₂ c₂' : AnnCmd} :
      SameSkeleton c₁ c₁' → SameSkeleton c₂ c₂' → SameSkeleton (.seq c₁ c₂) (.seq c₁' c₂')
  | ite {P₁ P₂ : Assn} {b : BExpr} {c₁ c₁' c₂ c₂' : AnnCmd} :
      SameSkeleton c₁ c₁' → SameSkeleton c₂ c₂' →
      SameSkeleton (.ite P₁ b c₁ c₂) (.ite P₂ b c₁' c₂')
  | whileLoop {inv₁ inv₂ : Assn} {b : BExpr} {body body' : AnnCmd} :
      SameSkeleton body body' →
      SameSkeleton (.whileLoop inv₁ b body) (.whileLoop inv₂ b body')
  | await {P₁ P₂ : Assn} {b : BExpr} {body : SeqCmd} :
      SameSkeleton (.await P₁ b body) (.await P₂ b body)
  | cobegin {ts₁ ts₂ : List (AnnCmd × Assn)} :
      SameSkeletonList ts₁ ts₂ →
      SameSkeleton (.cobegin ts₁) (.cobegin ts₂)

/-- Pointwise skeleton equivalence over lists of parallel `(command, postcondition)` threads. -/
inductive SameSkeletonList : List (AnnCmd × Assn) → List (AnnCmd × Assn) → Prop where
  | nil : SameSkeletonList [] []
  | cons {c₁ c₂ : AnnCmd} {Q₁ Q₂ : Assn} {ts₁ ts₂ : List (AnnCmd × Assn)} :
      SameSkeleton c₁ c₂ → SameSkeletonList ts₁ ts₂ →
      SameSkeletonList ((c₁, Q₁) :: ts₁) ((c₂, Q₂) :: ts₂)
end

mutual
/-- `SameSkeleton` is reflexive. -/
theorem sameSkeleton_refl : ∀ c : AnnCmd, SameSkeleton c c
  | .skip => .skip
  | .assign _ _ _ => .assign
  | .seq c₁ c₂ => .seq (sameSkeleton_refl c₁) (sameSkeleton_refl c₂)
  | .ite _ _ c₁ c₂ => .ite (sameSkeleton_refl c₁) (sameSkeleton_refl c₂)
  | .whileLoop _ _ body => .whileLoop (sameSkeleton_refl body)
  | .await _ _ _ => .await
  | .cobegin ts => .cobegin (sameSkeletonList_refl ts)

/-- `SameSkeletonList` is reflexive. -/
theorem sameSkeletonList_refl : ∀ ts : List (AnnCmd × Assn), SameSkeletonList ts ts
  | [] => .nil
  | (c, _) :: tl => .cons (sameSkeleton_refl c) (sameSkeletonList_refl tl)
end

mutual
/-- `SameSkeleton` is symmetric. -/
theorem sameSkeleton_symm {c₁ c₂ : AnnCmd} : SameSkeleton c₁ c₂ → SameSkeleton c₂ c₁
  | .skip => .skip
  | .assign => .assign
  | .seq h₁ h₂ => .seq (sameSkeleton_symm h₁) (sameSkeleton_symm h₂)
  | .ite h₁ h₂ => .ite (sameSkeleton_symm h₁) (sameSkeleton_symm h₂)
  | .whileLoop hb => .whileLoop (sameSkeleton_symm hb)
  | .await => .await
  | .cobegin hlist => .cobegin (sameSkeletonList_symm hlist)

/-- `SameSkeletonList` is symmetric. -/
theorem sameSkeletonList_symm {ts₁ ts₂ : List (AnnCmd × Assn)} :
    SameSkeletonList ts₁ ts₂ → SameSkeletonList ts₂ ts₁
  | .nil => .nil
  | .cons hhd htl => .cons (sameSkeleton_symm hhd) (sameSkeletonList_symm htl)
end

private theorem sameSkeletonList_getElem?_left :
    ∀ {ts₁ ts₂ : List (AnnCmd × Assn)},
      SameSkeletonList ts₁ ts₂ →
      ∀ {i : Nat} {c₁ : AnnCmd} {Q₁ : Assn},
        ts₁[i]? = some (c₁, Q₁) →
        ∃ c₂ Q₂, ts₂[i]? = some (c₂, Q₂) ∧ SameSkeleton c₁ c₂
  | [], [], .nil, _, _, _, ha => by simp at ha
  | (_, _) :: _, (_, _) :: _, .cons hhd htl, 0, _, _, ha => by
    simp at ha; obtain ⟨rfl, rfl⟩ := ha; exact ⟨_, _, rfl, hhd⟩
  | (_, _) :: _, (_, _) :: _, .cons _ htl, i + 1, _, _, ha => by
    simp at ha; exact sameSkeletonList_getElem?_left htl ha

private theorem sameSkeletonList_set :
    ∀ {ts₁ ts₂ : List (AnnCmd × Assn)},
      SameSkeletonList ts₁ ts₂ →
      ∀ (i : Nat) {c₁ c₂ : AnnCmd} {Q₁ Q₂ : Assn},
        SameSkeleton c₁ c₂ →
        SameSkeletonList (ts₁.set i (c₁, Q₁)) (ts₂.set i (c₂, Q₂))
  | [], [], .nil, _, _, _, _, _, _ => .nil
  | (_, _) :: _, (_, _) :: _, .cons _ htl, 0, _, _, _, _, hc => .cons hc htl
  | (_, _) :: _, (_, _) :: _, .cons hhd htl, i + 1, _, _, _, _, hc =>
    .cons hhd (sameSkeletonList_set htl i hc)

private theorem sameSkeletonList_all_skip :
    ∀ {ts₁ ts₂ : List (AnnCmd × Assn)},
      SameSkeletonList ts₁ ts₂ →
      (∀ t ∈ ts₁, t.1 = .skip) →
      ∀ t ∈ ts₂, t.1 = .skip
  | [], [], .nil, _, _, ht => by cases ht
  | (c₁, Q₁) :: _, (_, _) :: _, .cons hhd htl, hall, t, ht => by
    have h1 : c₁ = .skip := hall (c₁, Q₁) (List.mem_cons_self ..)
    subst h1
    cases hhd
    rcases List.mem_cons.mp ht with rfl | ht'
    · rfl
    · exact sameSkeletonList_all_skip htl (fun u hu => hall u (List.mem_cons_of_mem _ hu)) t ht'

/-- Single-step bisimulation: commands with the same skeleton take identical operational steps. -/
theorem pStep_sameSkeleton {c₁ c₂ c₁' : AnnCmd} {σ σ' : State}
    (hsk : SameSkeleton c₁ c₂) (hstep : PStep (c₁, σ) (c₁', σ')) :
    ∃ c₂' : AnnCmd, PStep (c₂, σ) (c₂', σ') ∧ SameSkeleton c₁' c₂' := by
  generalize hcfg₁ : (c₁, σ) = cfg₁ at hstep
  generalize hcfg₂ : (c₁', σ') = cfg₂ at hstep
  induction hstep generalizing c₁ c₁' c₂ σ σ' with
  | assign =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | assign => exact ⟨.skip, .assign, .skip⟩
  | seqStep _ ih =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | seq hsk₁ hsk₂ =>
      obtain ⟨d₂, hd₂, hsk'⟩ := ih hsk₁ rfl rfl
      exact ⟨.seq d₂ _, .seqStep hd₂, .seq hsk' hsk₂⟩
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | seq hsk₁ hsk₂ =>
      cases hsk₁
      exact ⟨_, .seqSkip, hsk₂⟩
  | iteTrue hb =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | ite hsk₁ _ => exact ⟨_, .iteTrue hb, hsk₁⟩
  | iteFalse hb =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | ite _ hsk₂ => exact ⟨_, .iteFalse hb, hsk₂⟩
  | whileTrue hb =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | whileLoop hskb => exact ⟨_, .whileTrue hb, .seq hskb (.whileLoop hskb)⟩
  | whileFalse hb =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | whileLoop _ => exact ⟨.skip, .whileFalse hb, .skip⟩
  | awaitStep hb heval =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | await => exact ⟨.skip, .awaitStep hb heval, .skip⟩
  | @cobeginStep ts₁ i ci ci' Qi _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | @cobegin _ ts₂ hlist =>
      obtain ⟨c2i, Q2i, hget₂, hski⟩ := sameSkeletonList_getElem?_left hlist hget
      obtain ⟨c2i', hstep₂, hski'⟩ := ih hski rfl rfl
      exact ⟨.cobegin (ts₂.set i (c2i', Q2i)), .cobeginStep hget₂ hstep₂,
        .cobegin (sameSkeletonList_set hlist i hski')⟩
  | @cobeginJoin ts₁ _ hall =>
    cases hcfg₁; cases hcfg₂
    cases hsk with
    | @cobegin _ ts₂ hlist =>
      exact ⟨.skip, .cobeginJoin (sameSkeletonList_all_skip hlist hall), .skip⟩

/-- Multi-step bisimulation: commands with the same skeleton have identical `PStepStar` runs. -/
theorem pStepStar_sameSkeleton {c₁ c₂ c₁' : AnnCmd} {σ σ' : State}
    (hsk : SameSkeleton c₁ c₂) (hrun : PStepStar (c₁, σ) (c₁', σ')) :
    ∃ c₂' : AnnCmd, PStepStar (c₂, σ) (c₂', σ') ∧ SameSkeleton c₁' c₂' := by
  generalize hcfg₁ : (c₁, σ) = cfg₁ at hrun
  generalize hcfg₂ : (c₁', σ') = cfg₂ at hrun
  induction hrun generalizing c₁ c₂ σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    exact ⟨c₂, .refl _, hsk⟩
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    obtain ⟨d₂, hd₂, hsk_mid⟩ := pStep_sameSkeleton hsk hstep
    obtain ⟨c₂', hrest₂, hsk_end⟩ := ih hsk_mid rfl hcfg₂
    exact ⟨c₂', .step hd₂ hrest₂, hsk_end⟩

/-- Partial correctness depends only on the operational skeleton, not on annotations. -/
theorem partialCorrect_of_sameSkeleton {P Q : Assn} {c₁ c₂ : AnnCmd}
    (hsk : SameSkeleton c₁ c₂) (hpc : PartialCorrect P c₁ Q) : PartialCorrect P c₂ Q := by
  intro σ σ' hP hrun
  obtain ⟨d₁, hrun₁, hsk_end⟩ := pStepStar_sameSkeleton (sameSkeleton_symm hsk) hrun
  cases hsk_end
  exact hpc σ σ' hP hrun₁

/-- Deterministic scheduler choice directing one small step of an annotated command. -/
inductive StepChoice : Type where
  | localStep : StepChoice
  | seqLeft (ch : StepChoice) : StepChoice
  | thread (idx : Nat) (ch : StepChoice) : StepChoice
  deriving DecidableEq, Repr

/-- Computable single-step interpreter guided by `StepChoice` (using `fuel` for `await` bodies). -/
def execStep (fuel : Nat) : StepChoice → AnnCmd → State → Option (AnnCmd × State)
  | .localStep, .assign _ x e, σ => some (.skip, updateState σ x (e.eval σ))
  | .localStep, .seq .skip c₂, σ => some (c₂, σ)
  | .localStep, .ite _ b c₁ c₂, σ =>
      if b.eval σ then some (c₁, σ) else some (c₂, σ)
  | .localStep, .whileLoop inv b body, σ =>
      if b.eval σ then some (.seq body (.whileLoop inv b body), σ) else some (.skip, σ)
  | .localStep, .await _ b body, σ =>
      if b.eval σ then
        match seqEvalFuel fuel body σ with
        | none => none
        | some σ' => some (.skip, σ')
      else
        none
  | .localStep, .cobegin ts, σ =>
      if ts.all (fun t => t.1.isSkip) then some (.skip, σ) else none
  | .seqLeft ch, .seq c₁ c₂, σ =>
      match execStep fuel ch c₁ σ with
      | none => none
      | some (c₁', σ') => some (.seq c₁' c₂, σ')
  | .thread i ch, .cobegin ts, σ =>
      match ts[i]? with
      | none => none
      | some (cᵢ, Qᵢ) =>
          match execStep fuel ch cᵢ σ with
          | none => none
          | some (cᵢ', σ') => some (.cobegin (ts.set i (cᵢ', Qᵢ)), σ')
  | _, _, _ => none

/-- Executes a finite sequence of scheduled small steps from `(c, σ)`. -/
def execSchedule (fuel : Nat) : List StepChoice → AnnCmd → State → Option (AnnCmd × State)
  | [], c, σ => some (c, σ)
  | ch :: rest, c, σ =>
      match execStep fuel ch c σ with
      | none => none
      | some (c', σ') => execSchedule fuel rest c' σ'

private theorem eq_skip_of_isSkip {c : AnnCmd} (h : c.isSkip = true) : c = .skip := by
  cases c <;> simp [AnnCmd.isSkip] at h ⊢

/-- Soundness of `execStep`: every computable step corresponds to a valid `PStep`. -/
theorem execStep_sound {fuel : Nat} {ch : StepChoice} {c c' : AnnCmd} {σ σ' : State}
    (h : execStep fuel ch c σ = some (c', σ')) : PStep (c, σ) (c', σ') := by
  induction ch generalizing c c' σ σ' with
  | localStep =>
    cases c with
    | skip => cases h
    | assign P x e =>
      simp only [execStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .assign
    | seq c₁ c₂ =>
      cases c₁ with
      | skip =>
        simp only [execStep, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .seqSkip
      | assign _ _ _ | seq _ _ | ite _ _ _ _ | whileLoop _ _ _ | await _ _ _ | cobegin _ =>
        cases h
    | ite P b c₁ c₂ =>
      simp only [execStep] at h
      cases hb : b.eval σ with
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .iteTrue hb
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .iteFalse hb
    | whileLoop inv b body =>
      simp only [execStep] at h
      cases hb : b.eval σ with
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .whileTrue hb
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .whileFalse hb
    | await P b body =>
      simp only [execStep] at h
      cases hb : b.eval σ with
      | false => simp [hb] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases hev : seqEvalFuel fuel body σ with
        | none => rw [hev] at h; cases h
        | some σ₁ =>
          rw [hev] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .awaitStep hb (seqEvalFuel_sound hev)
    | cobegin ts =>
      simp only [execStep] at h
      cases hall : ts.all (fun t => t.1.isSkip) with
      | false => simp [hall] at h
      | true =>
        simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        apply PStep.cobeginJoin
        intro t ht
        exact eq_skip_of_isSkip (List.all_eq_true.mp hall t ht)
  | seqLeft ch ih =>
    cases c with
    | seq c₁ c₂ =>
      simp only [execStep] at h
      cases h₁ : execStep fuel ch c₁ σ with
      | none => rw [h₁] at h; cases h
      | some p =>
        rw [h₁] at h
        rcases p with ⟨c₁', σ₁⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .seqStep (ih h₁)
    | skip | assign _ _ _ | ite _ _ _ _ | whileLoop _ _ _ | await _ _ _ | cobegin _ =>
      cases h
  | thread i ch ih =>
    cases c with
    | cobegin ts =>
      simp only [execStep] at h
      cases hget : ts[i]? with
      | none => rw [hget] at h; cases h
      | some p =>
        rcases p with ⟨cᵢ, Qᵢ⟩
        rw [hget] at h
        dsimp only at h
        cases h₁ : execStep fuel ch cᵢ σ with
        | none => rw [h₁] at h; cases h
        | some p' =>
          rcases p' with ⟨cᵢ', σ₁⟩
          rw [h₁] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .cobeginStep hget (ih h₁)
    | skip | assign _ _ _ | seq _ _ | ite _ _ _ _ | whileLoop _ _ _ | await _ _ _ =>
      cases h

/-- Soundness of `execSchedule`: any computable schedule execution witnesses a `PStepStar` run. -/
theorem execSchedule_sound {fuel : Nat} {sched : List StepChoice} {c c' : AnnCmd} {σ σ' : State}
    (h : execSchedule fuel sched c σ = some (c', σ')) : PStepStar (c, σ) (c', σ') := by
  induction sched generalizing c σ with
  | nil =>
    simp only [execSchedule, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _
  | cons ch rest ih =>
    simp only [execSchedule] at h
    cases h₁ : execStep fuel ch c σ with
    | none => rw [h₁] at h; cases h
    | some p =>
      rw [h₁] at h
      rcases p with ⟨c₁, σ₁⟩
      exact .step (execStep_sound h₁) (ih h)

end PNP.OG76ParallelWhileSemanticsCore
