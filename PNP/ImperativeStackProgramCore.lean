/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BinaryMachine

/-!
# Kristiansen–Niggl Imperative Stack Programs & Garland (`μ`) Measure Core

This module mechanizes the syntax, operational semantics, data-flow matrix calculus, and syntactic
garland `μ`-measure of imperative stack programs from Kristiansen & Niggl (*Theoretical Computer
Science* 318(1–2):139–161, 2004; *ENTCS* 90, 2003).

## Main Components

1. **Syntax & Operational Semantics (`Section 1`):**
   - `StackStmt n` over `n` binary stack registers (`Word := List Bool`): `nop`, `nil`, `push`,
     `pop`, `seq`, `ifTop`, and bounded iteration `loop r body` (executing `body` a number of times
     equal to the entry stack length `(s r).length` without modifying the loop bound during execution).
   - Constructive big-step evaluator `evalStackStmt`, step-counting evaluator `evalStackWithSteps`,
     inductive execution relation `StackExec`, and total termination (`stackStmt_terminates`).
2. **Data-Flow Weight Semiring & Reachability (`Section 2`):**
   - Three-element semiring `DFWeight` (`zero`, `one`, `inf`) with `⊕` (`add`), `⊔` (`join`), and
     `⊗` (`mul`), lifting `(Nat, +, *)` homomorphically.
   - `DFMatrix n` operations (`idMatrix`, `nilMatrix`, `matMul`, `matJoin`) and constructive
     transitive reachability `reachMat` with exact path characterization (`reachMat_iff_dfPath`)
     and cycle-branching detection (`hasBranchingCycle`).
3. **Syntactic Garland `μ`-Measure & Complexity Classes (`Section 3`):**
   - `dfAnalyze : StackStmt n → DFAnalysis n` computing `(mat, constPush)` and
     `garlandMeasure : StackStmt n → Nat` (`μ`-measure), distinguishing safe `μ = 0` loops from
     multiplicative/exponential `μ ≥ 1` nesting.
   - Complexity predicates `InStackMuK`, `InStackMuZero`, and `InStackMuOne`, together with
     structural data-flow soundness (`stack_df_zero_preserves_empty`, `garlandMeasure_loopFree`).
-/

set_option autoImplicit false

namespace PNP.ImperativeStackPrograms

open PNP.BinaryMachine

/-! ## Section 1: Stack Program Syntax & Operational Semantics -/

/-- Imperative stack programs over `n` binary stack registers (`Word := List Bool`).
Every loop `loop r body` evaluates the entry length `(s r).length` once and iterates `body`
that fixed number of times. -/
inductive StackStmt (n : Nat) : Type where
  | nop : StackStmt n
  | nil (r : Fin n) : StackStmt n
  | push (r : Fin n) (b : Bool) : StackStmt n
  | pop (r : Fin n) : StackStmt n
  | seq (p₁ p₂ : StackStmt n) : StackStmt n
  | ifTop (r : Fin n) (pE p₀ p₁ : StackStmt n) : StackStmt n
  | loop (r : Fin n) (body : StackStmt n) : StackStmt n
  deriving DecidableEq, Repr

/-- Register state mapping each of `n` stack registers to a binary word. -/
abbrev StackState (n : Nat) : Type := Fin n → Word

/-- Functional update of register `r` to word `w` in state `s`. -/
def updateStack {n : Nat} (s : StackState n) (r : Fin n) (w : Word) : StackState n :=
  fun i => if i = r then w else s i

/-- Updating `r` and reading `r` yields the new word. -/
@[simp] theorem updateStack_self {n : Nat} (s : StackState n) (r : Fin n) (w : Word) :
    updateStack s r w r = w := by
  simp [updateStack]

/-- Updating `r` preserves every distinct register `i ≠ r`. -/
@[simp] theorem updateStack_ne {n : Nat} (s : StackState n) {i r : Fin n} (h : i ≠ r) (w : Word) :
    updateStack s r w i = s i := by
  simp [updateStack, h]

/-- Updating the same register twice keeps the outer value. -/
@[simp] theorem updateStack_idem {n : Nat} (s : StackState n) (r : Fin n) (u v : Word) :
    updateStack (updateStack s r u) r v = updateStack s r v := by
  funext i
  by_cases h : i = r <;> simp [updateStack, h]

/-- Updating `r` to its existing value leaves the state unchanged. -/
@[simp] theorem updateStack_same {n : Nat} (s : StackState n) (r : Fin n) :
    updateStack s r (s r) = s := by
  funext i
  by_cases h : i = r <;> simp [updateStack, h]

/-- Initial `(n + 1)`-register stack state with input `w` in register `0` and `[]` elsewhere. -/
def initStackState (n : Nat) (w : Word) : StackState (n + 1) :=
  fun i => if i.val = 0 then w else []

/-- Register `0` of `initStackState n w` holds `w`. -/
@[simp] theorem initStackState_zero (n : Nat) (w : Word) :
    initStackState n w 0 = w := rfl

/-- Nonzero registers of `initStackState n w` are initially empty. -/
@[simp] theorem initStackState_succ (n : Nat) (w : Word) (i : Fin n) :
    initStackState n w i.succ = [] := by
  simp [initStackState]

/-- Sum of all stack lengths across `Fin n`. -/
def totalStackLen {n : Nat} (s : StackState n) : Nat :=
  ((List.finRange n).map (fun i => (s i).length)).sum

private theorem list_le_sum_of_mem : ∀ {xs : List Nat} {a : Nat}, a ∈ xs → a ≤ xs.sum
  | x :: xs, a, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · exact Nat.le_trans (list_le_sum_of_mem hmem) (Nat.le_add_left _ _)

/-- Length of each individual register is bounded by `totalStackLen`. -/
theorem len_le_totalStackLen {n : Nat} (s : StackState n) (r : Fin n) :
    (s r).length ≤ totalStackLen s := by
  unfold totalStackLen
  exact list_le_sum_of_mem (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

private theorem sum_list_eq_add_split {n : Nat} (f : Fin n → Nat) :
    ∀ (xs : List (Fin n)) (r : Fin n), xs.Nodup → r ∈ xs →
      (xs.map f).sum = f r + (xs.map (fun i => if i = r then 0 else f i)).sum
  | [], _, _, h => by cases h
  | x :: xs, r, hnd, hmem => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with hxr | hmem_xs
      · subst hxr
        have hnot : r ∉ xs := (List.nodup_cons.mp hnd).1
        have hzero : (xs.map (fun i => if i = r then 0 else f i)).sum = (xs.map f).sum := by
          congr 1
          exact List.map_congr_left fun i hi => by
            have hne : i ≠ r := fun he => hnot (he ▸ hi)
            simp [hne]
        simp [hzero]
      · have hne : x ≠ r := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hmem_xs)
        have ih := sum_list_eq_add_split f xs r (List.nodup_cons.mp hnd).2 hmem_xs
        simp only [hne, ↓reduceIte]
        omega

private theorem sum_finRange_eq_add_split {n : Nat} (f : Fin n → Nat) (r : Fin n) :
    ((List.finRange n).map f).sum =
      f r + ((List.finRange n).map (fun i => if i = r then 0 else f i)).sum :=
  sum_list_eq_add_split f (List.finRange n) r (List.nodup_finRange n) (List.mem_finRange r)

/-- Total stack length update identity for `updateStack`. -/
theorem totalStackLen_updateStack {n : Nat} (s : StackState n) (r : Fin n) (w : Word) :
    totalStackLen (updateStack s r w) + (s r).length = totalStackLen s + w.length := by
  unfold totalStackLen
  have h1 := sum_finRange_eq_add_split (fun i => (updateStack s r w i).length) r
  have h2 := sum_finRange_eq_add_split (fun i => (s i).length) r
  have htail :
      ((List.finRange n).map (fun i => if i = r then 0 else (updateStack s r w i).length)).sum =
      ((List.finRange n).map (fun i => if i = r then 0 else (s i).length)).sum := by
    congr 1
    exact List.map_congr_left fun i _ => by
      by_cases hi : i = r <;> simp [updateStack, hi]
  rw [h1, h2, htail, updateStack_self]
  omega

/-- Deterministic big-step evaluator for `StackStmt n`, structurally total by recursion on syntax. -/
def evalStackStmt {n : Nat} : StackStmt n → StackState n → StackState n
  | .nop, s => s
  | .nil r, s => updateStack s r []
  | .push r b, s => updateStack s r (b :: s r)
  | .pop r, s => updateStack s r (s r).tail
  | .seq p₁ p₂, s => evalStackStmt p₂ (evalStackStmt p₁ s)
  | .ifTop r pE p₀ p₁, s =>
      match s r with
      | [] => evalStackStmt pE s
      | false :: _ => evalStackStmt p₀ s
      | true :: _ => evalStackStmt p₁ s
  | .loop r body, s => Nat.rec s (fun _ acc => evalStackStmt body acc) (s r).length

/-- Iterated execution helper matching `evalStackStmt (.loop r body)`. -/
def iterEval {n : Nat} (body : StackStmt n) : Nat → StackState n → StackState n
  | 0, s => s
  | k + 1, s => evalStackStmt body (iterEval body k s)

/-- `evalStackStmt (.loop r body) s` equals `iterEval body (s r).length s`. -/
theorem evalStackStmt_loop {n : Nat} (r : Fin n) (body : StackStmt n) (s : StackState n) :
    evalStackStmt (.loop r body) s = iterEval body (s r).length s := by
  unfold evalStackStmt
  induction (s r).length with
  | zero => rfl
  | succ k ih => simp [iterEval, ih]

/-- `iterEval` satisfies the composition shift
`iterEval body (k + 1) s = iterEval body k (evalStackStmt body s)`. -/
theorem iterEval_succ_right {n : Nat} (body : StackStmt n) :
    ∀ (k : Nat) (s : StackState n),
      iterEval body (k + 1) s = iterEval body k (evalStackStmt body s)
  | 0, _ => rfl
  | k + 1, s => by
      change evalStackStmt body (iterEval body (k + 1) s) =
        evalStackStmt body (iterEval body k (evalStackStmt body s))
      rw [iterEval_succ_right body k s]

/-- Iterated execution with step accumulation for a single-iteration step function `stepFn`. -/
def iterWithSteps {n : Nat} (stepFn : StackState n → StackState n × Nat) :
    Nat → StackState n → StackState n × Nat
  | 0, s => (s, 0)
  | k + 1, s =>
      let prev := iterWithSteps stepFn k s
      let stepRes := stepFn prev.1
      (stepRes.1, prev.2 + stepRes.2)

/-- Step-counting operational evaluator returning `(finalState, steps)`. -/
def evalStackWithSteps {n : Nat} : StackStmt n → StackState n → StackState n × Nat
  | .nop, s => (s, 1)
  | .nil r, s => (updateStack s r [], 1)
  | .push r b, s => (updateStack s r (b :: s r), 1)
  | .pop r, s => (updateStack s r (s r).tail, 1)
  | .seq p₁ p₂, s =>
      let r₁ := evalStackWithSteps p₁ s
      let r₂ := evalStackWithSteps p₂ r₁.1
      (r₂.1, r₁.2 + r₂.2)
  | .ifTop r pE p₀ p₁, s =>
      let res := match s r with
        | [] => evalStackWithSteps pE s
        | false :: _ => evalStackWithSteps p₀ s
        | true :: _ => evalStackWithSteps p₁ s
      (res.1, res.2 + 1)
  | .loop r body, s =>
      let res := iterWithSteps (evalStackWithSteps body) (s r).length s
      (res.1, res.2 + 1)

/-- Exact step count of executing `p` from state `s`. -/
def evalStackSteps {n : Nat} (p : StackStmt n) (s : StackState n) : Nat :=
  (evalStackWithSteps p s).2

/-- First component of `evalStackWithSteps` agrees identically with `evalStackStmt`. -/
theorem evalStackWithSteps_fst {n : Nat} (p : StackStmt n) (s : StackState n) :
    (evalStackWithSteps p s).1 = evalStackStmt p s := by
  induction p generalizing s with
  | nop | nil _ | push _ _ | pop _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [evalStackWithSteps, evalStackStmt, ih₁, ih₂]
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [evalStackWithSteps, evalStackStmt]
      cases h : s r with
      | nil => simp [ihE]
      | cons b _ => cases b <;> simp [ih₀, ih₁]
  | loop r body ih =>
      simp only [evalStackWithSteps, evalStackStmt_loop]
      suffices h : ∀ k : Nat,
          (iterWithSteps (evalStackWithSteps body) k s).1 = iterEval body k s from
        h (s r).length
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp only [iterWithSteps, iterEval, ih, ihk]

/-- Step-count recurrence for sequential composition. -/
theorem evalStackSteps_seq {n : Nat} (p₁ p₂ : StackStmt n) (s : StackState n) :
    evalStackSteps (.seq p₁ p₂) s =
      evalStackSteps p₁ s + evalStackSteps p₂ (evalStackStmt p₁ s) := by
  unfold evalStackSteps
  simp only [evalStackWithSteps, evalStackWithSteps_fst]

/-- Iterated step-count helper matching `evalStackSteps (.loop r body)`. -/
def iterEvalSteps {n : Nat} (body : StackStmt n) : Nat → StackState n → Nat
  | 0, _ => 0
  | k + 1, s => iterEvalSteps body k s + evalStackSteps body (iterEval body k s)

private theorem iterWithSteps_eq_iter {n : Nat} (body : StackStmt n) (s : StackState n) :
    ∀ k : Nat,
      iterWithSteps (evalStackWithSteps body) k s = (iterEval body k s, iterEvalSteps body k s)
  | 0 => rfl
  | k + 1 => by
      have ih := iterWithSteps_eq_iter body s k
      simp only [iterWithSteps, ih, iterEval, iterEvalSteps, evalStackWithSteps_fst, evalStackSteps]

/-- Exact step count for `loop r body` expressed via `iterEvalSteps`. -/
theorem evalStackSteps_loop {n : Nat} (r : Fin n) (body : StackStmt n) (s : StackState n) :
    evalStackSteps (.loop r body) s = iterEvalSteps body (s r).length s + 1 := by
  unfold evalStackSteps
  simp only [evalStackWithSteps, iterWithSteps_eq_iter]

/-- Every stack program executes at least `1` step. -/
theorem evalStackSteps_pos {n : Nat} (p : StackStmt n) (s : StackState n) :
    1 ≤ evalStackSteps p s := by
  unfold evalStackSteps
  induction p generalizing s with
  | nop | nil _ | push _ _ | pop _ => exact le_rfl
  | seq p₁ p₂ ih₁ _ =>
      simp only [evalStackWithSteps]
      exact Nat.le_add_right_of_le (ih₁ s)
  | ifTop r pE p₀ p₁ _ _ _ =>
      simp only [evalStackWithSteps]
      exact Nat.le_add_left 1 _
  | loop r body _ =>
      simp only [evalStackWithSteps]
      exact Nat.le_add_left 1 _

mutual
/-- Inductive big-step operational semantics `StackExec p s s' steps`. -/
inductive StackExec {n : Nat} : StackStmt n → StackState n → StackState n → Nat → Prop where
  | nop (s : StackState n) : StackExec .nop s s 1
  | nil (r : Fin n) (s : StackState n) : StackExec (.nil r) s (updateStack s r []) 1
  | push (r : Fin n) (b : Bool) (s : StackState n) :
      StackExec (.push r b) s (updateStack s r (b :: s r)) 1
  | pop (r : Fin n) (s : StackState n) :
      StackExec (.pop r) s (updateStack s r (s r).tail) 1
  | seq {p₁ p₂ : StackStmt n} {s s₁ s₂ : StackState n} {t₁ t₂ : Nat} :
      StackExec p₁ s s₁ t₁ → StackExec p₂ s₁ s₂ t₂ → StackExec (.seq p₁ p₂) s s₂ (t₁ + t₂)
  | ifEmpty {r : Fin n} {pE p₀ p₁ : StackStmt n} {s s' : StackState n} {t : Nat} :
      s r = [] → StackExec pE s s' t → StackExec (.ifTop r pE p₀ p₁) s s' (t + 1)
  | ifZero {r : Fin n} {bs : Word} {pE p₀ p₁ : StackStmt n} {s s' : StackState n} {t : Nat} :
      s r = false :: bs → StackExec p₀ s s' t → StackExec (.ifTop r pE p₀ p₁) s s' (t + 1)
  | ifOne {r : Fin n} {bs : Word} {pE p₀ p₁ : StackStmt n} {s s' : StackState n} {t : Nat} :
      s r = true :: bs → StackExec p₁ s s' t → StackExec (.ifTop r pE p₀ p₁) s s' (t + 1)
  | loopIter {r : Fin n} {body : StackStmt n} {s s' : StackState n} {t : Nat} :
      StackLoopExec body (s r).length s s' t → StackExec (.loop r body) s s' (t + 1)

/-- Bounded iteration helper relation for `StackExec (.loop r body)`. -/
inductive StackLoopExec {n : Nat} :
    StackStmt n → Nat → StackState n → StackState n → Nat → Prop where
  | zero (body : StackStmt n) (s : StackState n) : StackLoopExec body 0 s s 0
  | succ {body : StackStmt n} {k : Nat} {s s₁ s₂ : StackState n} {t₁ t₂ : Nat} :
      StackLoopExec body k s s₁ t₁ → StackExec body s₁ s₂ t₂ →
      StackLoopExec body (k + 1) s s₂ (t₁ + t₂)
end

/-- `evalStackWithSteps` produces a valid `StackExec` derivation. -/
theorem evalStackWithSteps_exec {n : Nat} (p : StackStmt n) (s : StackState n) :
    StackExec p s (evalStackWithSteps p s).1 (evalStackWithSteps p s).2 := by
  induction p generalizing s with
  | nop => exact .nop s
  | nil r => exact .nil r s
  | push r b => exact .push r b s
  | pop r => exact .pop r s
  | seq p₁ p₂ ih₁ ih₂ =>
      exact .seq (ih₁ s) (ih₂ (evalStackWithSteps p₁ s).1)
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [evalStackWithSteps]
      cases h : s r with
      | nil => exact .ifEmpty h (ihE s)
      | cons b bs =>
          cases b with
          | false => exact .ifZero h (ih₀ s)
          | true => exact .ifOne h (ih₁ s)
  | loop r body ih =>
      simp only [evalStackWithSteps]
      apply StackExec.loopIter
      suffices h : ∀ k : Nat,
          StackLoopExec body k s
            (iterWithSteps (evalStackWithSteps body) k s).1
            (iterWithSteps (evalStackWithSteps body) k s).2 from
        h (s r).length
      intro k
      induction k with
      | zero => exact .zero body s
      | succ k ihk => exact .succ ihk (ih _)

/-- Total termination: every stack program terminates in finitely many steps from every state. -/
theorem stackStmt_terminates {n : Nat} (p : StackStmt n) (s : StackState n) :
    ∃ s' t, StackExec p s s' t :=
  ⟨(evalStackWithSteps p s).1, (evalStackWithSteps p s).2, evalStackWithSteps_exec p s⟩

/-- Determinism and exact agreement of `StackExec` with `evalStackWithSteps`. -/
theorem stackExec_eq_evalStackWithSteps {n : Nat} (p : StackStmt n) :
    ∀ {s s' : StackState n} {t : Nat},
      StackExec p s s' t → evalStackWithSteps p s = (s', t) := by
  induction p with
  | nop =>
      intro s s' t h
      cases h; rfl
  | nil r =>
      intro s s' t h
      cases h; rfl
  | push r b =>
      intro s s' t h
      cases h; rfl
  | pop r =>
      intro s s' t h
      cases h; rfl
  | seq p₁ p₂ ih₁ ih₂ =>
      intro s s' t h
      cases h with
      | seq h₁ h₂ =>
          simp only [evalStackWithSteps, ih₁ h₁, ih₂ h₂]
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      intro s s' t h
      cases h with
      | ifEmpty hr hE => simp only [evalStackWithSteps, hr, ihE hE]
      | ifZero hr h₀ => simp only [evalStackWithSteps, hr, ih₀ h₀]
      | ifOne hr h₁ => simp only [evalStackWithSteps, hr, ih₁ h₁]
  | loop r body ih =>
      intro s s' t h
      cases h with
      | loopIter hl =>
          simp only [evalStackWithSteps]
          let rec loopAux : ∀ {k : Nat} {u u' : StackState n} {tk : Nat},
              StackLoopExec body k u u' tk →
              iterWithSteps (evalStackWithSteps body) k u = (u', tk)
            | _, _, _, _, .zero _ _ => rfl
            | _, _, _, _, .succ hl₁ hb => by
                simp only [iterWithSteps, loopAux hl₁, ih hb]
          simp only [loopAux hl]

/-- Exact characterization `StackExec p s s' t ↔ evalStackStmt p s = s' ∧ evalStackSteps p s = t`. -/
theorem stackExec_iff {n : Nat} (p : StackStmt n) (s s' : StackState n) (t : Nat) :
    StackExec p s s' t ↔ evalStackStmt p s = s' ∧ evalStackSteps p s = t := by
  constructor
  · intro h
    have heq := stackExec_eq_evalStackWithSteps p h
    refine ⟨?_, ?_⟩
    · rw [← evalStackWithSteps_fst, heq]
    · unfold evalStackSteps; rw [heq]
  · rintro ⟨rfl, rfl⟩
    rw [← evalStackWithSteps_fst]
    exact evalStackWithSteps_exec p s

/-! ## Section 2: Data-Flow Semiring (`DFWeight`), Matrices, & Reachability -/

/-- Three-element data-flow dependency weight semiring `{0, 1, ∞}`:
- `zero`: no length flow;
- `one`: non-size-increasing (at most unit-coefficient) linear flow;
- `inf`: super-unit / polynomial / multiplicative dependency flow. -/
inductive DFWeight : Type where
  | zero : DFWeight
  | one : DFWeight
  | inf : DFWeight
  deriving DecidableEq, Repr

namespace DFWeight

/-- Numeric rank ordering `zero < one < inf`. -/
def toNat : DFWeight → Nat
  | .zero => 0
  | .one => 1
  | .inf => 2

/-- Ordering relation `zero ≤ one ≤ inf`. -/
def le (a b : DFWeight) : Bool := a.toNat ≤ b.toNat

/-- Semiring addition (`⊕`, homomorphic image of `Nat.add`): `1 ⊕ 1 = ∞`. -/
def add : DFWeight → DFWeight → DFWeight
  | .zero, b => b
  | a, .zero => a
  | _, _ => .inf

/-- Branch join (`⊔`, homomorphic image of `max`). -/
def join : DFWeight → DFWeight → DFWeight
  | .inf, _ => .inf
  | _, .inf => .inf
  | .one, _ => .one
  | _, .one => .one
  | .zero, .zero => .zero

/-- Semiring multiplication (`⊗`, homomorphic image of `Nat.mul`). -/
def mul : DFWeight → DFWeight → DFWeight
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | .inf, .inf => .inf

/-- Homomorphic projection `φ : Nat → DFWeight` mapping `0 ↦ zero`, `1 ↦ one`, `n+2 ↦ inf`. -/
def fromNat : Nat → DFWeight
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .inf

/-- `add` is associative. -/
theorem add_assoc (a b c : DFWeight) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `add` is commutative. -/
theorem add_comm (a b : DFWeight) : add a b = add b a := by
  cases a <;> cases b <;> rfl

/-- `zero` is the left identity of `add`. -/
@[simp] theorem zero_add (a : DFWeight) : add .zero a = a := by cases a <;> rfl

/-- `zero` is the right identity of `add`. -/
@[simp] theorem add_zero (a : DFWeight) : add a .zero = a := by cases a <;> rfl

/-- `mul` is associative. -/
theorem mul_assoc (a b c : DFWeight) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `one` is the left identity of `mul`. -/
@[simp] theorem one_mul (a : DFWeight) : mul .one a = a := by cases a <;> rfl

/-- `one` is the right identity of `mul`. -/
@[simp] theorem mul_one (a : DFWeight) : mul a .one = a := by cases a <;> rfl

/-- `zero` annihilates on the left of `mul`. -/
@[simp] theorem zero_mul (a : DFWeight) : mul .zero a = .zero := by cases a <;> rfl

/-- `zero` annihilates on the right of `mul`. -/
@[simp] theorem mul_zero (a : DFWeight) : mul a .zero = .zero := by cases a <;> rfl

/-- `mul` distributes over `add` on the left. -/
theorem mul_add (a b c : DFWeight) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `mul` distributes over `add` on the right. -/
theorem add_mul (a b c : DFWeight) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `join` is commutative. -/
theorem join_comm (a b : DFWeight) : join a b = join b a := by
  cases a <;> cases b <;> rfl

/-- `join` is associative. -/
theorem join_assoc (a b c : DFWeight) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `le` is reflexive. -/
@[simp] theorem le_refl (a : DFWeight) : le a a = true := by cases a <;> rfl

/-- `le` is transitive. -/
theorem le_trans {a b c : DFWeight} (h₁ : le a b = true) (h₂ : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le, toNat]

/-- Left operand is `≤` `join`. -/
theorem le_join_left (a b : DFWeight) : le a (join a b) = true := by
  cases a <;> cases b <;> rfl

/-- Right operand is `≤` `join`. -/
theorem le_join_right (a b : DFWeight) : le b (join a b) = true := by
  cases a <;> cases b <;> rfl

/-- `fromNat` preserves addition (`fromNat (m + n) = add (fromNat m) (fromNat n)`). -/
theorem fromNat_add (m n : Nat) : fromNat (m + n) = add (fromNat m) (fromNat n) := by
  rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp [fromNat, add]

/-- `fromNat` preserves multiplication (`fromNat (m * n) = mul (fromNat m) (fromNat n)`). -/
theorem fromNat_mul (m n : Nat) : fromNat (m * n) = mul (fromNat m) (fromNat n) := by
  rcases m with _ | _ | m <;> rcases n with _ | _ | n <;>
    simp [fromNat, mul, Nat.mul_add, Nat.add_mul, Nat.add_assoc]

end DFWeight

/-- `n × n` data-flow dependency matrix over `DFWeight`. -/
abbrev DFMatrix (n : Nat) : Type := Fin n → Fin n → DFWeight

/-- Identity data-flow matrix (`I[i, j] = one` if `i = j` else `zero`). -/
def idMatrix {n : Nat} : DFMatrix n :=
  fun i j => if i = j then .one else .zero

/-- Register-reset data-flow matrix for `nil r` (`I` with column `r` zeroed). -/
def nilMatrix {n : Nat} (r : Fin n) : DFMatrix n :=
  fun i j => if i = j ∧ j ≠ r then .one else .zero

/-- Entrywise branch join (`max`) of two data-flow matrices. -/
def matJoin {n : Nat} (A B : DFMatrix n) : DFMatrix n :=
  fun i j => DFWeight.join (A i j) (B i j)

/-- Sum of `DFWeight` values over a list of indices using `DFWeight.add`. -/
def sumWeights : List DFWeight → DFWeight
  | [] => .zero
  | w :: ws => DFWeight.add w (sumWeights ws)

/-- Matrix multiplication `(A ⊗ B) i j = ⊕_k A i k ⊗ B k j` over `DFWeight`. -/
def matMul {n : Nat} (A B : DFMatrix n) : DFMatrix n :=
  fun i j => sumWeights ((List.finRange n).map fun k => DFWeight.mul (A i k) (B k j))

/-- `sumWeights` vanishes iff every element in the list is `.zero`. -/
theorem sumWeights_eq_zero_iff (ws : List DFWeight) :
    sumWeights ws = .zero ↔ ∀ w ∈ ws, w = .zero := by
  induction ws with
  | nil => simp [sumWeights]
  | cons w ws ih =>
      simp only [sumWeights, List.mem_cons, forall_eq_or_imp]
      cases w with
      | zero => simp [ih]
      | one => cases sumWeights ws <;> simp [DFWeight.add]
      | inf => cases sumWeights ws <;> simp [DFWeight.add]

/-- A matrix product entry `(matMul A B) i j` is nonzero iff some intermediate `k` has both
`A i k ≠ .zero` and `B k j ≠ .zero`. -/
theorem matMul_ne_zero_iff {n : Nat} (A B : DFMatrix n) (i j : Fin n) :
    matMul A B i j ≠ .zero ↔ ∃ k : Fin n, A i k ≠ .zero ∧ B k j ≠ .zero := by
  unfold matMul
  rw [ne_eq, sumWeights_eq_zero_iff]
  constructor
  · intro h
    by_contra hnone
    apply h
    intro w hw
    rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
    cases ha : A i k <;> cases hb : B k j
    · rfl
    · rfl
    · rfl
    · rfl
    · exfalso; exact hnone ⟨k, by simp [ha], by simp [hb]⟩
    · exfalso; exact hnone ⟨k, by simp [ha], by simp [hb]⟩
    · rfl
    · exfalso; exact hnone ⟨k, by simp [ha], by simp [hb]⟩
    · exfalso; exact hnone ⟨k, by simp [ha], by simp [hb]⟩
  · rintro ⟨k, ha, hb⟩ hall
    have hmem : DFWeight.mul (A i k) (B k j) ∈
        (List.finRange n).map fun k => DFWeight.mul (A i k) (B k j) :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hz := hall _ hmem
    cases ha' : A i k <;> cases hb' : B k j <;>
      simp only [ha', hb', DFWeight.mul] at ha hb hz <;>
      contradiction

/-- One step of transitive boolean reachability closure over matrix `M`. -/
def reachStep {n : Nat} (M : DFMatrix n) (R : Fin n → Fin n → Bool) :
    Fin n → Fin n → Bool :=
  fun u v => R u v || (List.finRange n).any (fun k => R u k && (M k v != .zero))

/-- Iterated reachability up to path length `t + 1`. -/
def reachIter {n : Nat} (M : DFMatrix n) : Nat → (Fin n → Fin n → Bool)
  | 0 => fun u v => M u v != .zero
  | t + 1 => reachStep M (reachIter M t)

/-- Constructive boolean transitive closure (`u →^+ v`) of the positive edges of `M`. -/
def reachMat {n : Nat} (M : DFMatrix n) : Fin n → Fin n → Bool :=
  reachIter M n

/-- Constructive non-empty directed walk `u →^+ v` in the positive-edge graph of `M`. -/
inductive DFPath {n : Nat} (M : DFMatrix n) : Fin n → Fin n → Type where
  | single {u v : Fin n} : M u v ≠ .zero → DFPath M u v
  | step {u k v : Fin n} : DFPath M u k → M k v ≠ .zero → DFPath M u v

/-- Length (number of edges, `≥ 1`) of a `DFPath`. -/
def DFPath.len {n : Nat} {M : DFMatrix n} {u v : Fin n} : DFPath M u v → Nat
  | .single _ => 1
  | .step p _ => p.len + 1

/-- Tail vertices visited along a `DFPath` (excluding the start vertex `u`, length = `p.len`). -/
def DFPath.tailVerts {n : Nat} {M : DFMatrix n} {u v : Fin n} : DFPath M u v → List (Fin n)
  | .single _ => [v]
  | .step p _ => p.tailVerts ++ [v]

/-- Every `DFPath` has `len ≥ 1`. -/
theorem DFPath.len_pos {n : Nat} {M : DFMatrix n} {u v : Fin n} (p : DFPath M u v) :
    1 ≤ p.len := by
  cases p <;> simp [DFPath.len]

/-- Length of `tailVerts` equals `p.len`. -/
theorem DFPath.tailVerts_length {n : Nat} {M : DFMatrix n} {u v : Fin n} (p : DFPath M u v) :
    p.tailVerts.length = p.len := by
  induction p with
  | single _ => rfl
  | step _ _ ih => simp [DFPath.tailVerts, DFPath.len, ih]

/-- Soundness of `reachIter`: if `reachIter M t u v = true`, there exists a `DFPath M u v`. -/
theorem reachIter_to_dfPath {n : Nat} (M : DFMatrix n) :
    ∀ (t : Nat) (u v : Fin n), reachIter M t u v = true → Nonempty (DFPath M u v)
  | 0, u, v, h => by
      simp only [reachIter, bne_iff_ne, ne_eq] at h
      exact ⟨.single h⟩
  | t + 1, u, v, h => by
      simp only [reachIter, reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        bne_iff_ne, ne_eq] at h
      rcases h with hprev | ⟨k, _, hk, hkv⟩
      · exact reachIter_to_dfPath M t u v hprev
      · obtain ⟨p⟩ := reachIter_to_dfPath M t u k hk
        exact ⟨.step p hkv⟩

/-- Any `DFPath` of length `≤ t + 1` is witnessed by `reachIter M t`. -/
theorem dfPath_to_reachIter {n : Nat} (M : DFMatrix n) :
    ∀ (t : Nat) {u v : Fin n} (p : DFPath M u v),
      p.len ≤ t + 1 → reachIter M t u v = true
  | 0, u, v, p, hlen => by
      cases p with
      | single h => simp [reachIter, h]
      | step q _ =>
          have hq := q.len_pos
          simp [DFPath.len] at hlen
          omega
  | t + 1, u, v, p, hlen => by
      cases p with
      | single h =>
          simp only [reachIter, reachStep, Bool.or_eq_true]
          left
          exact dfPath_to_reachIter M t (.single h) (by simp [DFPath.len])
      | step q hkv =>
          simp only [reachIter, reachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            bne_iff_ne, ne_eq]
          right
          refine ⟨_, List.mem_finRange _, dfPath_to_reachIter M t q ?_, hkv⟩
          simp [DFPath.len] at hlen
          omega

/-- Monotonicity of `reachIter` in the step count `t`. -/
theorem reachIter_mono {n : Nat} (M : DFMatrix n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    {u v : Fin n} (h : reachIter M t₁ u v = true) : reachIter M t₂ u v = true := by
  induction hle with
  | refl => exact h
  | step _ ih =>
      simp only [reachIter, reachStep, Bool.or_eq_true]
      left; exact ih

/-- Transitivity of `DFPath`. -/
def DFPath.trans {n : Nat} {M : DFMatrix n} {u v w : Fin n}
    (p : DFPath M u v) (q : DFPath M v w) : DFPath M u w :=
  match q with
  | .single h => .step p h
  | .step q' h => .step (p.trans q') h

private def dfPath_prefix_of_mem_tailVerts {n : Nat} {M : DFMatrix n} {u : Fin n} :
    ∀ {k : Fin n} (q : DFPath M u k) (v : Fin n),
      v ∈ q.tailVerts → Σ' (r : DFPath M u v), r.len ≤ q.len
  | _, .single h, v, hv => by
      have hveq : v = _ := List.mem_singleton.mp hv
      subst hveq
      exact ⟨.single h, le_rfl⟩
  | k, .step q' h, v, hv =>
      if hvk : v = k then by
        subst hvk
        exact ⟨.step q' h, le_rfl⟩
      else
        let hv' : v ∈ q'.tailVerts := by
          simp only [DFPath.tailVerts, List.mem_append, List.mem_singleton] at hv
          exact hv.resolve_right hvk
        let ⟨r, hr⟩ := dfPath_prefix_of_mem_tailVerts q' v hv'
        ⟨r, Nat.le_trans hr (Nat.le_succ _)⟩

private theorem dfPath_shrink_of_not_nodup {n : Nat} {M : DFMatrix n} {u : Fin n} :
    ∀ {v : Fin n} (p : DFPath M u v), ¬ p.tailVerts.Nodup → ∃ q : DFPath M u v, q.len < p.len
  | _, .single _, hnd => by
      simp [DFPath.tailVerts] at hnd
  | v, .step q h, hnd => by
      simp only [DFPath.tailVerts, List.nodup_append, List.nodup_singleton, true_and, not_and] at hnd
      by_cases hqnd : q.tailVerts.Nodup
      · have hv_mem : v ∈ q.tailVerts := by
          by_contra hnot
          apply hnd hqnd
          intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact fun he => hnot (he ▸ hx)
        obtain ⟨r, hr⟩ := dfPath_prefix_of_mem_tailVerts q v hv_mem
        exact ⟨r, by simp [DFPath.len]; omega⟩
      · obtain ⟨q', hq'⟩ := dfPath_shrink_of_not_nodup q hqnd
        exact ⟨.step q' h, by simp [DFPath.len]; omega⟩

private theorem nodup_fin_length_le {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup) :
    xs.length ≤ n := by
  have hsub : xs ⊆ List.finRange n := fun x _ => List.mem_finRange x
  have hle := hnd.length_le_of_subset hsub
  simpa using hle

private theorem dfPath_compress {n : Nat} {M : DFMatrix n} :
    ∀ (L : Nat) {u v : Fin n} (p : DFPath M u v),
      p.len ≤ L → ∃ q : DFPath M u v, q.len ≤ n
  | 0, _, _, p, hL => by
      have := p.len_pos; omega
  | L + 1, u, v, p, hL => by
      by_cases hle : p.len ≤ n
      · exact ⟨p, hle⟩
      · have hnot : ¬ p.tailVerts.Nodup := by
          intro hnd
          have := nodup_fin_length_le p.tailVerts hnd
          rw [p.tailVerts_length] at this
          omega
        obtain ⟨q, hq⟩ := dfPath_shrink_of_not_nodup p hnot
        exact dfPath_compress L q (by omega)

/-- Exact constructive equivalence between boolean reachability `reachMat M u v = true` and
existence of a non-empty directed walk `DFPath M u v`. -/
theorem reachMat_iff_dfPath {n : Nat} (M : DFMatrix n) (u v : Fin n) :
    reachMat M u v = true ↔ Nonempty (DFPath M u v) := by
  constructor
  · exact reachIter_to_dfPath M n u v
  · rintro ⟨p⟩
    obtain ⟨q, hq⟩ := dfPath_compress p.len p le_rfl
    exact dfPath_to_reachIter M n q (Nat.le_trans hq (Nat.le_succ n))

/-- Every nonzero matrix entry induces reachability. -/
theorem reachMat_of_ne_zero {n : Nat} {M : DFMatrix n} {u v : Fin n} (h : M u v ≠ .zero) :
    reachMat M u v = true :=
  (reachMat_iff_dfPath M u v).mpr ⟨.single h⟩

/-- `reachMat` is transitive. -/
theorem reachMat_trans {n : Nat} {M : DFMatrix n} {u v w : Fin n}
    (h₁ : reachMat M u v = true) (h₂ : reachMat M v w = true) :
    reachMat M u w = true := by
  obtain ⟨p⟩ := (reachMat_iff_dfPath M u v).mp h₁
  obtain ⟨q⟩ := (reachMat_iff_dfPath M v w).mp h₂
  exact (reachMat_iff_dfPath M u w).mpr ⟨p.trans q⟩

/-- Prepending a nonzero edge to `reachMat`. -/
theorem reachMat_step_left {n : Nat} {M : DFMatrix n} {u v w : Fin n}
    (h₁ : M u v ≠ .zero) (h₂ : reachMat M v w = true) :
    reachMat M u w = true :=
  reachMat_trans (reachMat_of_ne_zero h₁) h₂

/-- Appending a nonzero edge to `reachMat`. -/
theorem reachMat_step_right {n : Nat} {M : DFMatrix n} {u v w : Fin n}
    (h₁ : reachMat M u v = true) (h₂ : M v w ≠ .zero) :
    reachMat M u w = true :=
  reachMat_trans h₁ (reachMat_of_ne_zero h₂)

private theorem dfWeight_ne_zero_of_le {a b : DFWeight} (hle : DFWeight.le a b = true)
    (ha : a ≠ .zero) : b ≠ .zero := by
  cases a <;> cases b <;> simp_all [DFWeight.le, DFWeight.toNat]

private def liftDFPath {n : Nat} {A B : DFMatrix n}
    (hle : ∀ i j, DFWeight.le (A i j) (B i j) = true) :
    ∀ {x y : Fin n}, DFPath A x y → DFPath B x y
  | x, y, .single hxy => .single (dfWeight_ne_zero_of_le (hle x y) hxy)
  | _, y, .step (k := k) q hky => .step (liftDFPath hle q) (dfWeight_ne_zero_of_le (hle k y) hky)

/-- Monotonicity of `reachMat` under entrywise weight dominance. -/
theorem reachMat_mono {n : Nat} {A B : DFMatrix n}
    (hle : ∀ i j, DFWeight.le (A i j) (B i j) = true)
    {u v : Fin n} (h : reachMat A u v = true) : reachMat B u v = true := by
  obtain ⟨p⟩ := (reachMat_iff_dfPath A u v).mp h
  exact (reachMat_iff_dfPath B u v).mpr ⟨liftDFPath hle p⟩

/-- Decidable check detecting whether `M` contains either an `∞`-weighted edge inside a strongly
connected component or a node with two distinct outgoing edges into its own strongly connected
component. -/
def hasBranchingCycle {n : Nat} (M : DFMatrix n) : Bool :=
  let R := reachMat M
  (List.finRange n).any fun u =>
    (List.finRange n).any (fun v => (M u v == .inf) && R v u) ||
    (List.finRange n).any (fun v₁ =>
      (List.finRange n).any (fun v₂ =>
        (v₁ != v₂) && (M u v₁ != .zero) && (M u v₂ != .zero) && R v₁ u && R v₂ u))

/-- Propositional specification of `hasBranchingCycle M = true`. -/
def HasBranchingCycleProp {n : Nat} (M : DFMatrix n) : Prop :=
  (∃ u v : Fin n, M u v = .inf ∧ reachMat M v u = true) ∨
  (∃ u v₁ v₂ : Fin n, v₁ ≠ v₂ ∧ M u v₁ ≠ .zero ∧ M u v₂ ≠ .zero ∧
    reachMat M v₁ u = true ∧ reachMat M v₂ u = true)

/-- Exact equivalence between the computable `hasBranchingCycle` predicate and
`HasBranchingCycleProp`. -/
theorem hasBranchingCycle_iff {n : Nat} (M : DFMatrix n) :
    hasBranchingCycle M = true ↔ HasBranchingCycleProp M := by
  unfold hasBranchingCycle HasBranchingCycleProp
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, List.mem_finRange, true_and, and_assoc]
  constructor
  · rintro ⟨u, ⟨v, huv, hvu⟩ | ⟨v₁, v₂, hne, hv₁, hv₂, hr₁, hr₂⟩⟩
    · left; exact ⟨u, v, huv, hvu⟩
    · right; exact ⟨u, v₁, v₂, hne, hv₁, hv₂, hr₁, hr₂⟩
  · rintro (⟨u, v, huv, hvu⟩ | ⟨u, v₁, v₂, hne, hv₁, hv₂, hr₁, hr₂⟩)
    · exact ⟨u, Or.inl ⟨v, huv, hvu⟩⟩
    · exact ⟨u, Or.inr ⟨v₁, v₂, hne, hv₁, hv₂, hr₁, hr₂⟩⟩

/-- When `hasBranchingCycle M = false`, every strongly connected component has at most one outgoing
edge per vertex, and all intra-SCC edges have weight `.one`. -/
theorem of_hasBranchingCycle_false {n : Nat} {M : DFMatrix n} (h : hasBranchingCycle M = false) :
    (∀ u v : Fin n, reachMat M v u = true → M u v ≠ .inf) ∧
    (∀ u v₁ v₂ : Fin n, M u v₁ ≠ .zero → M u v₂ ≠ .zero →
      reachMat M v₁ u = true → reachMat M v₂ u = true → v₁ = v₂) := by
  have hnot : ¬ HasBranchingCycleProp M := by
    intro hp
    have ht := (hasBranchingCycle_iff M).mpr hp
    rw [h] at ht
    cases ht
  refine ⟨?_, ?_⟩
  · intro u v hvu hinf
    exact hnot (Or.inl ⟨u, v, hinf, hvu⟩)
  · intro u v₁ v₂ h₁ h₂ hr₁ hr₂
    by_contra hne
    exact hnot (Or.inr ⟨u, v₁, v₂, hne, h₁, h₂, hr₁, hr₂⟩)

/-! ## Section 3: Garland (`μ`) Measure, Data-Flow Analysis, & Complexity Classes -/

/-- Summary of static data-flow analysis for a stack program `StackStmt n`. -/
structure DFAnalysis (n : Nat) : Type where
  -- Input-to-output length dependency matrix over `DFWeight`.
  mat : DFMatrix n
  -- Registers that may receive a nonzero constant additive increment (`push`).
  constPush : Fin n → Bool

/-- Whether register `j` receives a constant `push` directly or via dependency flow in `M`. -/
def cReach {n : Nat} (M : DFMatrix n) (C : Fin n → Bool) (j : Fin n) : Bool :=
  C j || (List.finRange n).any (fun m => C m && reachMat M m j)

/-- Whether register `j` belongs to a singleton strongly connected component of `M`. -/
def isSingletonSCC {n : Nat} (M : DFMatrix n) (j : Fin n) : Bool :=
  let R := reachMat M
  (List.finRange n).all (fun u => !(R u j && R j u) || (u == j))

/-- Whether register `j` depends on any constant push or any distinct incoming edge in `M`. -/
def hasDepOnEarlierOrConst {n : Nat} (M : DFMatrix n) (C : Fin n → Bool) (j : Fin n) : Bool :=
  cReach M C j || (List.finRange n).any (fun u => (u != j) && reachMat M u j)

/-- Whether any register in `j`'s strongly connected component (including `j`) satisfies
`hasDepOnEarlierOrConst`. -/
def sccHasDep {n : Nat} (M : DFMatrix n) (C : Fin n → Bool) (j : Fin n) : Bool :=
  let R := reachMat M
  hasDepOnEarlierOrConst M C j ||
    (List.finRange n).any (fun j' => R j' j && R j j' && hasDepOnEarlierOrConst M C j')

/-- Data-flow matrix and constant-push summary across `loop r body`. -/
def loopDFAnalysis {n : Nat} (r : Fin n) (df : DFAnalysis n) : DFAnalysis n :=
  let B := df.mat
  let C := df.constPush
  let R := reachMat B
  let M' : DFMatrix n := fun i j =>
    if hasBranchingCycle B then
      if (i == j) || R i j || (i == r) then .inf else .zero
    else if isSingletonSCC B j then
      if i == j then
        if (j == r) && hasDepOnEarlierOrConst B C j then .inf else .one
      else if R i j || ((i == r) && hasDepOnEarlierOrConst B C j) then .inf
      else .zero
    else
      if (i == j) || R i j || ((i == r) && sccHasDep B C j) then .inf else .zero
  ⟨M', fun _ => false⟩

/-- Static data-flow analysis computing `(mat, constPush)` for every `StackStmt n`. -/
def dfAnalyze {n : Nat} : StackStmt n → DFAnalysis n
  | .nop => ⟨idMatrix, fun _ => false⟩
  | .nil r => ⟨nilMatrix r, fun _ => false⟩
  | .push r _ => ⟨idMatrix, fun j => j == r⟩
  | .pop _ => ⟨idMatrix, fun _ => false⟩
  | .seq p₁ p₂ =>
      let d₁ := dfAnalyze p₁
      let d₂ := dfAnalyze p₂
      let c₂ : Fin n → Bool := fun j =>
        d₂.constPush j ||
          (List.finRange n).any (fun k => d₁.constPush k && (d₂.mat k j != .zero))
      ⟨matMul d₁.mat d₂.mat, c₂⟩
  | .ifTop _ pE p₀ p₁ =>
      let dE := dfAnalyze pE
      let d₀ := dfAnalyze p₀
      let d₁ := dfAnalyze p₁
      ⟨matJoin dE.mat (matJoin d₀.mat d₁.mat),
        fun j => dE.constPush j || d₀.constPush j || d₁.constPush j⟩
  | .loop r body => loopDFAnalysis r (dfAnalyze body)

/-- Kristiansen–Niggl syntactic **garland `μ`-measure (`garlandMeasure`)**:
- `μ = 0` iff no `loop` body contains a branching or `∞`-weighted data-flow cycle;
- `μ(loop r body)` increments `μ(body)` whenever `hasBranchingCycle (dfAnalyze body).mat` holds. -/
def garlandMeasure {n : Nat} : StackStmt n → Nat
  | .nop | .nil _ | .push _ _ | .pop _ => 0
  | .seq p₁ p₂ => max (garlandMeasure p₁) (garlandMeasure p₂)
  | .ifTop _ pE p₀ p₁ =>
      max (garlandMeasure pE) (max (garlandMeasure p₀) (garlandMeasure p₁))
  | .loop _ body =>
      if hasBranchingCycle (dfAnalyze body).mat then garlandMeasure body + 1
      else garlandMeasure body

/-- Predicate identifying loop-free stack programs (`nop`, `nil`, `push`, `pop`, `seq`, `ifTop`). -/
def isLoopFree {n : Nat} : StackStmt n → Bool
  | .nop | .nil _ | .push _ _ | .pop _ => true
  | .seq p₁ p₂ => isLoopFree p₁ && isLoopFree p₂
  | .ifTop _ pE p₀ p₁ => isLoopFree pE && isLoopFree p₀ && isLoopFree p₁
  | .loop _ _ => false

/-- Entrywise dominance `A ≤ B` on `DFMatrix n`. -/
def dfMatLe {n : Nat} (A B : DFMatrix n) : Prop :=
  ∀ i j : Fin n, DFWeight.le (A i j) (B i j) = true

/-- `dfMatLe` is reflexive. -/
theorem dfMatLe_refl {n : Nat} (A : DFMatrix n) : dfMatLe A A :=
  fun i j => DFWeight.le_refl (A i j)

/-- `dfMatLe` is transitive. -/
theorem dfMatLe_trans {n : Nat} {A B C : DFMatrix n} (h₁ : dfMatLe A B) (h₂ : dfMatLe B C) :
    dfMatLe A C :=
  fun i j => DFWeight.le_trans (h₁ i j) (h₂ i j)

/-- `nilMatrix r` is dominated by `idMatrix`. -/
theorem nilMatrix_le_id {n : Nat} (r : Fin n) : dfMatLe (nilMatrix r) idMatrix := by
  intro i j
  unfold nilMatrix idMatrix
  by_cases hij : i = j
  · by_cases hjr : j = r <;> simp [hij, hjr, DFWeight.le, DFWeight.toNat]
  · simp [hij, DFWeight.le, DFWeight.toNat]

/-- Dominance is preserved by `matMul`. -/
theorem matMul_le_id_of_le_id {n : Nat} {A B : DFMatrix n}
    (hA : dfMatLe A idMatrix) (hB : dfMatLe B idMatrix) :
    dfMatLe (matMul A B) idMatrix := by
  intro i j
  unfold matMul
  have hall : ∀ k : Fin n, DFWeight.mul (A i k) (B k j) = .zero ∨
      (i = j ∧ k = i ∧ DFWeight.le (DFWeight.mul (A i k) (B k j)) .one = true) := by
    intro k
    have ha := hA i k
    have hb := hB k j
    by_cases hik : i = k
    · subst hik
      by_cases hkj : i = j
      · subst hkj
        right
        refine ⟨rfl, rfl, ?_⟩
        unfold idMatrix at ha hb
        simp only [↓reduceIte] at ha hb
        cases hai : A i i <;> cases hbi : B i i <;> simp_all [DFWeight.le, DFWeight.toNat, DFWeight.mul]
      · left
        unfold idMatrix at hb
        simp only [hkj, ↓reduceIte] at hb
        have hbz : B i j = .zero := by
          cases hb' : B i j <;> simp_all [DFWeight.le, DFWeight.toNat]
        simp [hbz]
    · left
      unfold idMatrix at ha
      simp only [hik, ↓reduceIte] at ha
      have haz : A i k = .zero := by
        cases ha' : A i k <;> simp_all [DFWeight.le, DFWeight.toNat]
      simp [haz]
  have hsum_le : ∀ ws : List (Fin n),
      (∀ k ∈ ws, DFWeight.mul (A i k) (B k j) = .zero ∨
        (i = j ∧ k = i ∧ DFWeight.le (DFWeight.mul (A i k) (B k j)) .one = true)) →
      ws.Nodup →
      DFWeight.le (sumWeights (ws.map fun k => DFWeight.mul (A i k) (B k j))) (idMatrix i j) = true := by
    intro ws
    induction ws with
    | nil =>
        intro _ _
        simp only [List.map_nil, sumWeights]
        cases hij : idMatrix i j <;> rfl
    | cons k ks ih =>
        intro hks hnd
        simp only [List.map_cons, sumWeights]
        rcases hks k List.mem_cons_self with hz | ⟨hij, hki, hle⟩
        · rw [hz, DFWeight.zero_add]
          exact ih (fun x hx => hks x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd).2
        · subst hij; subst hki
          have hrest : sumWeights (ks.map fun m => DFWeight.mul (A k m) (B m k)) = .zero := by
            rw [sumWeights_eq_zero_iff]
            intro w hw
            rcases List.mem_map.mp hw with ⟨m, hm, rfl⟩
            rcases hks m (List.mem_cons_of_mem _ hm) with hmz | ⟨_, hmk, _⟩
            · exact hmz
            · exfalso; exact (List.nodup_cons.mp hnd).1 (hmk ▸ hm)
          rw [hrest, DFWeight.add_zero]
          simpa [idMatrix] using hle
  exact hsum_le (List.finRange n) (fun k _ => hall k) (List.nodup_finRange n)

/-- Every loop-free program satisfies `(dfAnalyze p).mat ≤ idMatrix` and `garlandMeasure p = 0`. -/
theorem garlandMeasure_loopFree {n : Nat} (p : StackStmt n) (hp : isLoopFree p = true) :
    garlandMeasure p = 0 ∧ dfMatLe (dfAnalyze p).mat idMatrix := by
  induction p with
  | nop | push _ _ | pop _ =>
      exact ⟨rfl, dfMatLe_refl idMatrix⟩
  | nil r =>
      exact ⟨rfl, nilMatrix_le_id r⟩
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [isLoopFree, Bool.and_eq_true] at hp
      obtain ⟨hm₁, hd₁⟩ := ih₁ hp.1
      obtain ⟨hm₂, hd₂⟩ := ih₂ hp.2
      exact ⟨by simp [garlandMeasure, hm₁, hm₂], matMul_le_id_of_le_id hd₁ hd₂⟩
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [isLoopFree, Bool.and_eq_true] at hp
      obtain ⟨hmE, hdE⟩ := ihE hp.1.1
      obtain ⟨hm₀, hd₀⟩ := ih₀ hp.1.2
      obtain ⟨hm₁, hd₁⟩ := ih₁ hp.2
      refine ⟨by simp [garlandMeasure, hmE, hm₀, hm₁], fun i j => ?_⟩
      simp only [dfAnalyze, matJoin]
      have hE := hdE i j; have h₀ := hd₀ i j; have h₁ := hd₁ i j
      cases a : (dfAnalyze pE).mat i j <;> cases b : (dfAnalyze p₀).mat i j <;>
        cases c : (dfAnalyze p₁).mat i j <;> cases d : idMatrix i j <;>
        simp_all [DFWeight.join, DFWeight.le, DFWeight.toNat]
  | loop _ _ => simp [isLoopFree] at hp

/-- Any matrix dominated by `idMatrix` has `hasBranchingCycle = false`. -/
theorem hasBranchingCycle_of_le_id {n : Nat} {M : DFMatrix n} (hle : dfMatLe M idMatrix) :
    hasBranchingCycle M = false := by
  by_contra h
  have ht : hasBranchingCycle M = true := Bool.eq_true_of_not_eq_false h
  rcases (hasBranchingCycle_iff M).mp ht with ⟨u, v, hinf, _⟩ | ⟨u, v₁, v₂, hne, hv₁, hv₂, _, _⟩
  · have hdom := hle u v
    unfold idMatrix at hdom
    by_cases huv : u = v <;> simp_all [DFWeight.le, DFWeight.toNat]
  · have h1 := hle u v₁
    have h2 := hle u v₂
    unfold idMatrix at h1 h2
    have hu1 : u = v₁ := by
      by_contra hne1
      simp only [hne1, ↓reduceIte] at h1
      cases ha : M u v₁ <;> simp_all [DFWeight.le, DFWeight.toNat]
    have hu2 : u = v₂ := by
      by_contra hne2
      simp only [hne2, ↓reduceIte] at h2
      cases hb : M u v₂ <;> simp_all [DFWeight.le, DFWeight.toNat]
    exact hne (hu1.symm.trans hu2)

/-- Word function `f : Word → Word` is computable by an imperative stack program of garland
measure at most `k` (`μ ≤ k`). -/
def InStackMuK (k : Nat) (f : Word → Word) : Prop :=
  ∃ (n : Nat) (P : StackStmt (n + 1)),
    garlandMeasure P ≤ k ∧ ∀ w : Word, evalStackStmt P (initStackState n w) 0 = f w

/-- Word functions computable by imperative stack programs of garland measure `μ = 0`. -/
def InStackMuZero (f : Word → Word) : Prop := InStackMuK 0 f

/-- Word functions computable by imperative stack programs of garland measure `μ ≤ 1`. -/
def InStackMuOne (f : Word → Word) : Prop := InStackMuK 1 f

/-- Monotonicity of `InStackMuK` in the garland measure bound `k`. -/
theorem inStackMuK_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {f : Word → Word} (h : InStackMuK k₁ f) :
    InStackMuK k₂ f :=
  let ⟨n, P, hm, hs⟩ := h
  ⟨n, P, Nat.le_trans hm hle, hs⟩

private theorem loopDFAnalysis_self_ne_zero {n : Nat} (r : Fin n) (df : DFAnalysis n) (j : Fin n) :
    (loopDFAnalysis r df).mat j j ≠ .zero := by
  dsimp only [loopDFAnalysis]
  by_cases hbc : hasBranchingCycle df.mat = true
  · simp [hbc]
  · simp only [hbc]
    by_cases hs : isSingletonSCC df.mat j = true
    · simp only [hs]
      by_cases hjr : (j == r) && hasDepOnEarlierOrConst df.mat df.constPush j <;> simp [hjr]
    · simp [hs]

private theorem loopDFAnalysis_reach_ne_zero {n : Nat} (r : Fin n) (df : DFAnalysis n)
    {i j : Fin n} (hr : reachMat df.mat i j = true) :
    (loopDFAnalysis r df).mat i j ≠ .zero := by
  unfold loopDFAnalysis
  by_cases hbc : hasBranchingCycle df.mat = true
  · simp only [hbc, hr, Bool.true_or, Bool.or_true, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
  · simp only [hbc]
    by_cases hscc : isSingletonSCC df.mat j = true
    · simp only [hscc]
      by_cases hij : i = j
      · subst hij
        by_cases hjr : (i == r) && hasDepOnEarlierOrConst df.mat df.constPush i <;> simp [hjr]
      · simp [hij, hr]
    · simp [hscc, hr]

private theorem loopDFAnalysis_ctrl_ne_zero {n : Nat} (r : Fin n) (df : DFAnalysis n) {j : Fin n}
    (hscc : sccHasDep df.mat df.constPush j = true) :
    (loopDFAnalysis r df).mat r j ≠ .zero := by
  unfold loopDFAnalysis
  by_cases hbc : hasBranchingCycle df.mat = true
  · simp [hbc]
  · simp only [hbc]
    by_cases hs : isSingletonSCC df.mat j = true
    · have hdep : hasDepOnEarlierOrConst df.mat df.constPush j = true := by
        unfold sccHasDep at hscc
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_finRange,
          true_and] at hscc
        rcases hscc with hd | ⟨j', ⟨h1, h2⟩, hd⟩
        · exact hd
        · have hj'_eq : j' = j := by
            unfold isSingletonSCC at hs
            simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_eq_eq_false_or_eq_false, beq_iff_eq, true_implies] at hs
            rcases hs j' with hbad | heq
            · rcases hbad with h1f | h2f
              · exact absurd h1 (by simp [h1f])
              · exact absurd h2 (by simp [h2f])
            · exact heq
          subst hj'_eq
          exact hd
      simp only [hs]
      by_cases hrj : r = j
      · subst hrj; simp [hdep]
      · simp [hrj, hdep]
    · simp [hs, hscc]

/-- **Structural Zero-Preservation Soundness (`stack_df_zero_preserves_empty`):**
If register `j` has no constant-push flow (`(dfAnalyze p).constPush j = false`) and every register
`i` with nonzero dependency `(dfAnalyze p).mat i j ≠ .zero` is initially empty (`s i = []`), then
register `j` remains empty after executing `p`. -/
theorem stack_df_zero_preserves_empty {n : Nat} (p : StackStmt n) :
    ∀ (s : StackState n) (j : Fin n),
      (dfAnalyze p).constPush j = false →
      (∀ i : Fin n, (dfAnalyze p).mat i j ≠ .zero → s i = []) →
      evalStackStmt p s j = [] := by
  induction p with
  | nop =>
      intro s j _ hdep
      exact hdep j (by simp [dfAnalyze, idMatrix])
  | nil r =>
      intro s j _ hdep
      by_cases hjr : j = r
      · subst hjr; simp [evalStackStmt]
      · simp only [evalStackStmt, updateStack_ne _ hjr]
        exact hdep j (by simp [dfAnalyze, nilMatrix, hjr])
  | push r b =>
      intro s j hc hdep
      have hjr : j ≠ r := by
        intro heq; subst heq; simp [dfAnalyze] at hc
      simp only [evalStackStmt, updateStack_ne _ hjr]
      exact hdep j (by simp [dfAnalyze, idMatrix])
  | pop r =>
      intro s j _ hdep
      have hsj : s j = [] := hdep j (by simp [dfAnalyze, idMatrix])
      by_cases hjr : j = r
      · subst hjr; simp [evalStackStmt, hsj]
      · simp [evalStackStmt, hjr, hsj]
  | seq p₁ p₂ ih₁ ih₂ =>
      intro s j hc hdep
      simp only [dfAnalyze, Bool.or_eq_false_eq_eq_false_and_eq_false, List.any_eq_false,
        Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hc
      rcases hc with ⟨hc₂, hck⟩
      apply ih₂ (evalStackStmt p₁ s) j hc₂
      intro k hmat₂
      apply ih₁ s k
      · cases hck' : (dfAnalyze p₁).constPush k
        · rfl
        · exfalso; exact hck k (List.mem_finRange k) hck' hmat₂
      · intro i hmat₁
        apply hdep i
        exact (matMul_ne_zero_iff (dfAnalyze p₁).mat (dfAnalyze p₂).mat i j).mpr ⟨k, hmat₁, hmat₂⟩
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      intro s j hc hdep
      simp only [dfAnalyze, Bool.or_eq_false_eq_eq_false_and_eq_false] at hc
      rcases hc with ⟨⟨hcE, hc₀⟩, hc₁⟩
      simp only [evalStackStmt]
      cases s r with
      | nil =>
          apply ihE s j hcE
          intro i hmat
          exact hdep i (dfWeight_ne_zero_of_le (DFWeight.le_join_left _ _) hmat)
      | cons b _ =>
          cases b with
          | false =>
              apply ih₀ s j hc₀
              intro i hmat
              exact hdep i (dfWeight_ne_zero_of_le
                (DFWeight.le_trans (DFWeight.le_join_left _ _) (DFWeight.le_join_right _ _)) hmat)
          | true =>
              apply ih₁ s j hc₁
              intro i hmat
              exact hdep i (dfWeight_ne_zero_of_le
                (DFWeight.le_trans (DFWeight.le_join_right _ _) (DFWeight.le_join_right _ _)) hmat)
  | loop r body ih =>
      intro s j _ hdep
      rw [evalStackStmt_loop]
      let df := dfAnalyze body
      by_cases hdep_j : sccHasDep df.mat df.constPush j = true
      · have hsr : s r = [] := hdep r (loopDFAnalysis_ctrl_ne_zero r df hdep_j)
        have hsj : s j = [] := hdep j (loopDFAnalysis_self_ne_zero r df j)
        simp [hsr, iterEval, hsj]
      · have hnot_scc : sccHasDep df.mat df.constPush j = false :=
          Bool.eq_false_iff.mpr hdep_j
        have hinv : ∀ k : Nat, ∀ m : Fin n,
            (m = j ∨ (reachMat df.mat m j = true ∧ reachMat df.mat j m = true)) →
            iterEval body k s m = [] := by
          intro k
          induction k with
          | zero =>
              intro m hm
              rcases hm with rfl | ⟨hmj, _⟩
              · exact hdep m (loopDFAnalysis_self_ne_zero r df m)
              · exact hdep m (loopDFAnalysis_reach_ne_zero r df hmj)
          | succ k ihk =>
              intro m hm
              have hm_not : hasDepOnEarlierOrConst df.mat df.constPush m = false := by
                unfold sccHasDep at hnot_scc
                simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, List.any_eq_false,
                  Bool.and_eq_true, not_and] at hnot_scc
                rcases hm with rfl | ⟨hmj, hjm⟩
                · exact hnot_scc.1
                · have hfalse := hnot_scc.2 m (List.mem_finRange m) ⟨hmj, hjm⟩
                  exact Bool.eq_false_iff.mpr hfalse
              simp only [hasDepOnEarlierOrConst, Bool.or_eq_false_eq_eq_false_and_eq_false,
                List.any_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hm_not
              have hcm : df.constPush m = false := by
                have hcr := hm_not.1
                unfold cReach at hcr
                simp only [Bool.or_eq_false_eq_eq_false_and_eq_false] at hcr
                exact hcr.1
              simp only [iterEval]
              apply ih (iterEval body k s) m hcm
              intro u hum
              have hu_eq_m : u = m := by
                by_contra hne
                exact hm_not.2 u (List.mem_finRange u) hne (reachMat_of_ne_zero hum)
              subst hu_eq_m
              exact ihk u hm
        exact hinv (s r).length j (Or.inl rfl)

end PNP.ImperativeStackPrograms
