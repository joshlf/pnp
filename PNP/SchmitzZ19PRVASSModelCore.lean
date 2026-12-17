/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# One-Dimensional Pushdown Vector Addition Systems with Resets (1-PRVASS): Model and Encoding

This module formalizes the formal transition semantics, reachability relations, coverability
decision problem, structural decomposition lemmas, and `Primcodable` / primitive-recursive
representations of one-dimensional pushdown vector addition systems with resets (1-PRVASS),
following Section 2 of Sylvain Schmitz and Georg Zetzsche, *"Coverability Is Undecidable in
One-Dimensional Pushdown Vector Addition Systems with Resets"* (*13th RP 2019*, LNCS 11674,
pp. 193–201, `doi:10.1007/978-3-030-30806-3_15`, full version `arXiv:1906.07069v1`).

## Main Components

1. **Stack-Counter Instruction Semantics (`PRVASSInstr`, `execInstr`, `execSeq`):**
   Instruction alphabet `Γ ∪ Γ̄ ∪ {+, -, r}` acting on stack-counter pairs `(w, n) ∈ Γ* × ℕ`,
   using head-as-top-of-stack lists together with an exact equivalence (`execSeq_reverse_iff`)
   to the right-append (bottom-to-top) convention written in the paper.
2. **Iterated Operations and Stack-Prefix Lemmas:**
   Exact characterizations of iterated increments (`+^k`), pushes, pops (`z̄^k`), combined
   pop-and-increment loops (`z̄^p +^c`), and decrement-and-push loops (`- z`).
3. **Concrete 1-PRVASS Systems and Coverability (`OneDimPRVASS`, `OneDimPRVASSInstance`,
   `PRVASSStep`, `PRVASSReach`, `PRVASSReachN`, `PRVASSReachIn`, `OneDimPRVASSCoverable`):**
   Finite-state, finite-alphabet 1-PRVASS transition systems, step-counted and region-restricted
   reachability, monotonicity under action inclusion, and the first-exit decomposition theorem
   (`prvassReachN_first_exit`) used to isolate phases and gadgets.
4. **`Primcodable` Representations (`instPrimcodablePRVASSInstr`, `instPrimcodableOneDimPRVASS`,
   `instPrimcodableOneDimPRVASSInstance`):**
   Explicit primitive-recursive encodings of instructions, systems, and coverability instances
   enabling direct computability transfer for `ComputablePred OneDimPRVASSCoverable`.
-/

set_option autoImplicit false

namespace PNP.SchmitzZ19PRVASSModelCore

/-! ## Section 1: Instruction Alphabet and Single-Step Stack-Counter Semantics -/

/-- Atomic instruction of a 1-PRVASS over stack alphabet `Γ`: push `z`, pop `z`, increment
counter (`+`), non-negative decrement (`-`, blocked at `0`), or reset counter to `0` (`r`). -/
inductive PRVASSInstr (Γ : Type) : Type
  | push (z : Γ)
  | pop (z : Γ)
  | inc
  | dec
  | reset
  deriving DecidableEq, Repr

/-- Deterministic execution of a single instruction on `(w, n) : List Γ × ℕ`, where the head
of `w` represents the top of the pushdown stack. Decrementing `0` or popping a mismatched or
empty stack returns `none`. -/
def execInstr {Γ : Type} [DecidableEq Γ] :
    PRVASSInstr Γ → List Γ × ℕ → Option (List Γ × ℕ)
  | .push z, (w, n) => some (z :: w, n)
  | .pop z, (y :: w, n) => if y = z then some (w, n) else none
  | .pop _, ([], _) => none
  | .inc, (w, n) => some (w, n + 1)
  | .dec, (_, 0) => none
  | .dec, (w, n + 1) => some (w, n)
  | .reset, (w, _) => some (w, 0)

/-- Sequential execution of a finite list of 1-PRVASS instructions on `(w, n)`. -/
def execSeq {Γ : Type} [DecidableEq Γ] :
    List (PRVASSInstr Γ) → List Γ × ℕ → Option (List Γ × ℕ)
  | [], cfg => some cfg
  | x :: xs, cfg => (execInstr x cfg).bind (execSeq xs)

/-- Executing a `push` instruction prepends the pushed symbol onto the stack. -/
@[simp] theorem execInstr_push {Γ : Type} [DecidableEq Γ] (z : Γ) (w : List Γ) (n : ℕ) :
    execInstr (.push z) (w, n) = some (z :: w, n) := rfl

/-- Popping the matching top symbol removes it from the stack. -/
@[simp] theorem execInstr_pop_cons_eq {Γ : Type} [DecidableEq Γ] (z : Γ) (w : List Γ) (n : ℕ) :
    execInstr (.pop z) (z :: w, n) = some (w, n) := by
  simp [execInstr]

/-- Popping a non-matching top symbol fails (`none`). -/
theorem execInstr_pop_cons_ne {Γ : Type} [DecidableEq Γ] {y z : Γ} (h : y ≠ z)
    (w : List Γ) (n : ℕ) :
    execInstr (.pop z) (y :: w, n) = none := by
  simp [execInstr, h]

/-- Popping from an empty stack fails (`none`). -/
@[simp] theorem execInstr_pop_nil {Γ : Type} [DecidableEq Γ] (z : Γ) (n : ℕ) :
    execInstr (.pop z) ([], n) = none := rfl

/-- Executing an increment increases the counter by `1`. -/
@[simp] theorem execInstr_inc {Γ : Type} [DecidableEq Γ] (w : List Γ) (n : ℕ) :
    execInstr .inc (w, n) = some (w, n + 1) := rfl

/-- Executing a decrement at counter `0` fails (`none`). -/
@[simp] theorem execInstr_dec_zero {Γ : Type} [DecidableEq Γ] (w : List Γ) :
    execInstr .dec (w, 0) = none := rfl

/-- Executing a decrement at counter `n + 1` yields `n`. -/
@[simp] theorem execInstr_dec_succ {Γ : Type} [DecidableEq Γ] (w : List Γ) (n : ℕ) :
    execInstr .dec (w, n + 1) = some (w, n) := rfl

/-- Executing a reset sets the counter to `0` without changing the stack. -/
@[simp] theorem execInstr_reset {Γ : Type} [DecidableEq Γ] (w : List Γ) (n : ℕ) :
    execInstr .reset (w, n) = some (w, 0) := rfl

/-- Executing the empty instruction sequence is the identity. -/
@[simp] theorem execSeq_nil {Γ : Type} [DecidableEq Γ] (cfg : List Γ × ℕ) :
    execSeq ([] : List (PRVASSInstr Γ)) cfg = some cfg := rfl

/-- Unfolding `execSeq` on a cons list. -/
@[simp] theorem execSeq_cons {Γ : Type} [DecidableEq Γ]
    (x : PRVASSInstr Γ) (xs : List (PRVASSInstr Γ)) (cfg : List Γ × ℕ) :
    execSeq (x :: xs) cfg = (execInstr x cfg).bind (execSeq xs) := rfl

/-- Executing a singleton instruction list agrees with `execInstr`. -/
@[simp] theorem execSeq_singleton {Γ : Type} [DecidableEq Γ]
    (x : PRVASSInstr Γ) (cfg : List Γ × ℕ) :
    execSeq [x] cfg = execInstr x cfg := by
  simp only [execSeq_cons, execSeq_nil]
  cases execInstr x cfg <;> rfl

/-- Sequential execution distributes over list concatenation via `Option.bind`. -/
theorem execSeq_append {Γ : Type} [DecidableEq Γ]
    (u v : List (PRVASSInstr Γ)) (cfg : List Γ × ℕ) :
    execSeq (u ++ v) cfg = (execSeq u cfg).bind (execSeq v) := by
  induction u generalizing cfg with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, execSeq_cons]
    cases h : execInstr x cfg with
    | none => rfl
    | some mid => exact ih mid

/-- Characterization of `execSeq (u ++ v) cfg = some cfg'` via an intermediate configuration. -/
theorem execSeq_append_eq_some_iff {Γ : Type} [DecidableEq Γ]
    (u v : List (PRVASSInstr Γ)) (cfg cfg' : List Γ × ℕ) :
    execSeq (u ++ v) cfg = some cfg' ↔
      ∃ mid, execSeq u cfg = some mid ∧ execSeq v mid = some cfg' := by
  rw [execSeq_append]
  cases hu : execSeq u cfg with
  | none =>
    simp
  | some mid =>
    simp

/-- Right-append (bottom-to-top) single-instruction semantics matching the left-to-right stack
notation `w ↦ w z` and `w z ↦ w` in Section 2 of Schmitz and Zetzsche (2019). -/
def execInstrRight {Γ : Type} [DecidableEq Γ] (x : PRVASSInstr Γ) (cfg : List Γ × ℕ) :
    Option (List Γ × ℕ) :=
  match x, cfg with
  | .push z, (w, n) => some (w ++ [z], n)
  | .pop z, (w, n) =>
    match w.reverse with
    | y :: rest => if y = z then some (rest.reverse, n) else none
    | [] => none
  | .inc, (w, n) => some (w, n + 1)
  | .dec, (_, 0) => none
  | .dec, (w, n + 1) => some (w, n)
  | .reset, (w, _) => some (w, 0)

/-- Right-append (bottom-to-top) sequential execution of a list of instructions. -/
def execSeqRight {Γ : Type} [DecidableEq Γ] :
    List (PRVASSInstr Γ) → List Γ × ℕ → Option (List Γ × ℕ)
  | [], cfg => some cfg
  | x :: xs, cfg => (execInstrRight x cfg).bind (execSeqRight xs)

/-- Single-instruction equivalence between head-as-top (`execInstr`) and right-append
(`execInstrRight`) stack conventions via `List.reverse`. -/
theorem execInstr_reverse {Γ : Type} [DecidableEq Γ]
    (x : PRVASSInstr Γ) (w : List Γ) (n : ℕ) :
    execInstr x (w.reverse, n) =
      (execInstrRight x (w, n)).map (fun p => (p.1.reverse, p.2)) := by
  cases x with
  | push z =>
    simp [execInstr, execInstrRight]
  | pop z =>
    simp only [execInstrRight]
    cases hrev : w.reverse with
    | nil => rfl
    | cons y rest =>
      by_cases hyz : y = z
      · simp [execInstr, hyz]
      · simp [execInstr, hyz]
  | inc => rfl
  | dec =>
    cases n <;> rfl
  | reset => rfl

/-- Multi-instruction equivalence between head-as-top (`execSeq`) and right-append
(`execSeqRight`) stack conventions via `List.reverse`. -/
theorem execSeq_reverse {Γ : Type} [DecidableEq Γ]
    (u : List (PRVASSInstr Γ)) (w : List Γ) (n : ℕ) :
    execSeq u (w.reverse, n) =
      (execSeqRight u (w, n)).map (fun p => (p.1.reverse, p.2)) := by
  induction u generalizing w n with
  | nil => rfl
  | cons x xs ih =>
    simp only [execSeq_cons, execSeqRight, execInstr_reverse]
    cases hx : execInstrRight x (w, n) with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- Exact relational equivalence between `execSeq` and `execSeqRight` under `List.reverse`. -/
theorem execSeq_reverse_iff {Γ : Type} [DecidableEq Γ]
    (u : List (PRVASSInstr Γ)) (w w' : List Γ) (n n' : ℕ) :
    execSeq u (w.reverse, n) = some (w'.reverse, n') ↔
      execSeqRight u (w, n) = some (w', n') := by
  rw [execSeq_reverse]
  cases h : execSeqRight u (w, n) with
  | none => simp
  | some p =>
    rcases p with ⟨pw, pn⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hr, hn⟩
      exact ⟨List.reverse_injective hr, hn⟩
    · rintro ⟨hw, hn⟩
      exact ⟨congrArg List.reverse hw, hn⟩

/-! ## Section 2: Iterated Instruction Sequences and Stack-Prefix Lemmas -/

/-- Executing `k` increments leaves the stack unchanged and adds `k` to the counter. -/
theorem execSeq_replicate_inc {Γ : Type} [DecidableEq Γ] (k : ℕ) (w : List Γ) (n : ℕ) :
    execSeq (List.replicate k (.inc : PRVASSInstr Γ)) (w, n) = some (w, n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, execSeq_cons, execInstr_inc, Option.bind_some, ih (n + 1)]
    congr 2
    omega

/-- Executing `k` pushes of `z` prepends `List.replicate k z` to the stack. -/
theorem execSeq_replicate_push {Γ : Type} [DecidableEq Γ] (z : Γ) (k : ℕ) (w : List Γ) (n : ℕ) :
    execSeq (List.replicate k (.push z)) (w, n) = some (List.replicate k z ++ w, n) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, execSeq_cons, execInstr_push, Option.bind_some, ih (z :: w)]
    congr 2
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- Executing `k` pops of `z` succeeds iff the stack starts with `k` copies of `z` and the
counter is unchanged. -/
theorem execSeq_replicate_pop_eq_some_iff {Γ : Type} [DecidableEq Γ]
    (z : Γ) (k : ℕ) (w w' : List Γ) (n n' : ℕ) :
    execSeq (List.replicate k (.pop z)) (w, n) = some (w', n') ↔
      w = List.replicate k z ++ w' ∧ n' = n := by
  induction k generalizing w with
  | zero =>
    simp [eq_comm]
  | succ k ih =>
    rw [List.replicate_succ, execSeq_cons]
    cases w with
    | nil =>
      simp
    | cons y rest =>
      by_cases hyz : y = z
      · subst hyz
        rw [execInstr_pop_cons_eq, Option.bind_some, ih rest]
        simp [List.replicate_succ]
      · rw [execInstr_pop_cons_ne hyz, Option.bind_none]
        simp [List.replicate_succ, hyz]

/-- Forward form of `execSeq_replicate_pop_eq_some_iff` on a stack prefixed by `k` copies of `z`. -/
theorem execSeq_replicate_pop_append {Γ : Type} [DecidableEq Γ]
    (z : Γ) (k : ℕ) (w : List Γ) (n : ℕ) :
    execSeq (List.replicate k (.pop z)) (List.replicate k z ++ w, n) = some (w, n) :=
  (execSeq_replicate_pop_eq_some_iff z k (List.replicate k z ++ w) w n n).mpr ⟨rfl, rfl⟩

/-- Exact characterization of the combined instruction `z̄^p +^c`. -/
theorem execSeq_replicate_pop_inc_iff {Γ : Type} [DecidableEq Γ]
    (z : Γ) (p c : ℕ) (w w' : List Γ) (n n' : ℕ) :
    execSeq (List.replicate p (.pop z) ++ List.replicate c .inc) (w, n) = some (w', n') ↔
      w = List.replicate p z ++ w' ∧ n' = n + c := by
  rw [execSeq_append_eq_some_iff]
  constructor
  · rintro ⟨⟨wm, nm⟩, hpop, hinc⟩
    rw [execSeq_replicate_pop_eq_some_iff] at hpop
    rw [execSeq_replicate_inc] at hinc
    cases hinc
    exact ⟨hpop.1, by omega⟩
  · rintro ⟨hw, hn⟩
    refine ⟨(w', n), ?_, ?_⟩
    · exact (execSeq_replicate_pop_eq_some_iff z p w w' n n).mpr ⟨hw, rfl⟩
    · rw [execSeq_replicate_inc, hn]

/-- Exact characterization of the decrement-and-push action `- z`. -/
theorem execSeq_dec_push_iff {Γ : Type} [DecidableEq Γ]
    (z : Γ) (w w' : List Γ) (n n' : ℕ) :
    execSeq ([.dec, .push z] : List (PRVASSInstr Γ)) (w, n) = some (w', n') ↔
      n = n' + 1 ∧ w' = z :: w := by
  cases n with
  | zero =>
    simp [execSeq, execInstr]
  | succ m =>
    simp [execSeq, execInstr, eq_comm, and_comm]

/-- If `z ≠ h` and `z^m ++ h :: rest = z^k ++ tail`, then `k ≤ m` and `tail` retains the
remaining `m - k` copies of `z` followed by `h :: rest`. -/
theorem replicate_append_cons_eq_replicate_append {Γ : Type} {z h : Γ} (hne : z ≠ h)
    {m k : ℕ} {rest tail : List Γ}
    (heq : List.replicate m z ++ h :: rest = List.replicate k z ++ tail) :
    k ≤ m ∧ tail = List.replicate (m - k) z ++ h :: rest := by
  induction k generalizing m with
  | zero =>
    simpa using heq.symm
  | succ k ih =>
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at heq
      exact absurd heq.1.symm hne
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      obtain ⟨hkm, htail⟩ := ih heq.2
      exact ⟨Nat.succ_le_succ hkm, by simpa [Nat.succ_sub_succ] using htail⟩

/-- If `z ≠ h`, then `z^m ++ h :: rest = h :: tail` iff `m = 0` and `tail = rest`. -/
theorem replicate_append_cons_eq_cons_iff {Γ : Type} {z h : Γ} (hne : z ≠ h)
    {m : ℕ} {rest tail : List Γ} :
    List.replicate m z ++ h :: rest = h :: tail ↔ m = 0 ∧ tail = rest := by
  cases m with
  | zero =>
    simp [eq_comm]
  | succ m =>
    simp [List.replicate_succ, hne]

/-- If `z ≠ h`, equality of `z^m ++ h :: rest₁` and `z^n ++ h :: rest₂` implies `m = n` and
`rest₁ = rest₂`. -/
theorem replicate_append_cons_inj {Γ : Type} {z h : Γ} (hne : z ≠ h)
    {m n : ℕ} {rest₁ rest₂ : List Γ}
    (heq : List.replicate m z ++ h :: rest₁ = List.replicate n z ++ h :: rest₂) :
    m = n ∧ rest₁ = rest₂ := by
  obtain ⟨hnm, htail⟩ := replicate_append_cons_eq_replicate_append hne heq
  obtain ⟨hsub, hrest⟩ := (replicate_append_cons_eq_cons_iff hne).mp htail.symm
  exact ⟨by omega, hrest.symm⟩

/-! ## Section 3: Concrete 1-PRVASS Systems, Reachability, and Coverability -/

/-- Instantaneous configuration `(q, w, n)` of a 1-PRVASS with state `q`, stack `w`, and
resettable natural-number counter `n`. -/
structure PRVASSConfig (Q Γ : Type) : Type where
  state : Q
  stack : List Γ
  counter : ℕ
  deriving DecidableEq, Repr

/-- Concrete action `(q, u, q')` of a 1-PRVASS over `ℕ`-indexed states and stack symbols. -/
abbrev PRVASSAction : Type := ℕ × List (PRVASSInstr ℕ) × ℕ

/-- Concrete finite 1-dimensional pushdown VASS with resets `V = (Q, Γ, A)`: states are
`{0, ..., numStates - 1}`, stack symbols are `{0, ..., numSymbols - 1}`, and `actions` is a
finite list of transition triples `(q, u, q')`. -/
structure OneDimPRVASS : Type where
  numStates : ℕ
  numSymbols : ℕ
  actions : List PRVASSAction
  deriving DecidableEq, Repr

/-- Well-formedness of a concrete 1-PRVASS: every action connects states `< numStates` and
pushes or pops only stack symbols `< numSymbols`. -/
def OneDimPRVASS.WellFormed (V : OneDimPRVASS) : Prop :=
  ∀ a ∈ V.actions,
    a.1 < V.numStates ∧ a.2.2 < V.numStates ∧
      ∀ x ∈ a.2.1, match x with
        | .push z => z < V.numSymbols
        | .pop z => z < V.numSymbols
        | _ => True

/-- Decision-problem instance `(V, s, t)` for 1-PRVASS coverability. -/
structure OneDimPRVASSInstance : Type where
  sys : OneDimPRVASS
  src : ℕ
  tgt : ℕ
  deriving DecidableEq, Repr

/-- Well-formedness of a 1-PRVASS coverability instance: the underlying system is well-formed
and both distinguished states `src` and `tgt` belong to `{0, ..., numStates - 1}`. -/
def OneDimPRVASSInstance.WellFormed (inst : OneDimPRVASSInstance) : Prop :=
  inst.sys.WellFormed ∧ inst.src < inst.sys.numStates ∧ inst.tgt < inst.sys.numStates

/-- Single transition step `(q, w, n) →_V (q', w', n')` of a concrete 1-PRVASS `V`. -/
def PRVASSStep (V : OneDimPRVASS) (c₁ c₂ : PRVASSConfig ℕ ℕ) : Prop :=
  ∃ u, (c₁.state, u, c₂.state) ∈ V.actions ∧
    execSeq u (c₁.stack, c₁.counter) = some (c₂.stack, c₂.counter)

/-- Reflexive-transitive reachability `(q, w, n) →*_V (q', w', n')` in a 1-PRVASS `V`. -/
def PRVASSReach (V : OneDimPRVASS) : PRVASSConfig ℕ ℕ → PRVASSConfig ℕ ℕ → Prop :=
  Relation.ReflTransGen (PRVASSStep V)

/-- The coverability problem for 1-PRVASS (`OneDimPRVASSCoverable`): an instance `(V, s, t)` is
a yes-instance iff there exist `w : List ℕ` and `n : ℕ` with `(s, ε, 0) →*_V (t, w, n)`. -/
def OneDimPRVASSCoverable : Set OneDimPRVASSInstance :=
  { inst | ∃ w n, PRVASSReach inst.sys ⟨inst.src, [], 0⟩ ⟨inst.tgt, w, n⟩ }

/-- Step-counted reachability `PRVASSReachN V k c₁ c₂`: `c₂` is reached from `c₁` in exactly
`k` transitions of `V`. -/
inductive PRVASSReachN (V : OneDimPRVASS) :
    ℕ → PRVASSConfig ℕ ℕ → PRVASSConfig ℕ ℕ → Prop
  | zero (c : PRVASSConfig ℕ ℕ) : PRVASSReachN V 0 c c
  | step {k : ℕ} {c₁ c₂ c₃ : PRVASSConfig ℕ ℕ} :
      PRVASSStep V c₁ c₂ → PRVASSReachN V k c₂ c₃ → PRVASSReachN V (k + 1) c₁ c₃

/-- Step-counted reachability restricted to a state region `P : ℕ → Prop`: every visited state
(including both endpoints) satisfies `P`. -/
inductive PRVASSReachIn (V : OneDimPRVASS) (P : ℕ → Prop) :
    ℕ → PRVASSConfig ℕ ℕ → PRVASSConfig ℕ ℕ → Prop
  | zero {c : PRVASSConfig ℕ ℕ} (hc : P c.state) : PRVASSReachIn V P 0 c c
  | step {k : ℕ} {c₁ c₂ c₃ : PRVASSConfig ℕ ℕ} (hc₁ : P c₁.state) :
      PRVASSStep V c₁ c₂ → PRVASSReachIn V P k c₂ c₃ → PRVASSReachIn V P (k + 1) c₁ c₃

/-- Transitivity of `PRVASSReachN`, adding step counts. -/
theorem prvassReachN_trans {V : OneDimPRVASS} {k₁ k₂ : ℕ} {c₁ c₂ c₃ : PRVASSConfig ℕ ℕ}
    (h₁ : PRVASSReachN V k₁ c₁ c₂) (h₂ : PRVASSReachN V k₂ c₂ c₃) :
    PRVASSReachN V (k₁ + k₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hst _ ih =>
    rw [Nat.succ_add]
    exact PRVASSReachN.step hst (ih h₂)

/-- Every step-counted run witnesses `PRVASSReach`. -/
theorem prvassReach_of_reachN {V : OneDimPRVASS} {k : ℕ} {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSReachN V k c₁ c₂) : PRVASSReach V c₁ c₂ := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | step hst _ ih => exact Relation.ReflTransGen.head hst ih

/-- Every `PRVASSReach` derivation has a finite step count `k`. -/
theorem prvassReach_iff_exists_reachN {V : OneDimPRVASS} {c₁ c₂ : PRVASSConfig ℕ ℕ} :
    PRVASSReach V c₁ c₂ ↔ ∃ k, PRVASSReachN V k c₁ c₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, PRVASSReachN.zero _⟩
    | head hst _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, PRVASSReachN.step hst hk⟩
  · rintro ⟨_, hk⟩
    exact prvassReach_of_reachN hk

/-- Monotonicity of single steps under inclusion of action lists. -/
theorem prvassStep_mono {V₁ V₂ : OneDimPRVASS}
    (hsub : ∀ a ∈ V₁.actions, a ∈ V₂.actions) {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSStep V₁ c₁ c₂) : PRVASSStep V₂ c₁ c₂ := by
  obtain ⟨u, hmem, hexec⟩ := h
  exact ⟨u, hsub _ hmem, hexec⟩

/-- Reflexivity of `PRVASSReach`. -/
theorem prvassReach_refl {V : OneDimPRVASS} (c : PRVASSConfig ℕ ℕ) :
    PRVASSReach V c c :=
  Relation.ReflTransGen.refl

/-- Single step implies `PRVASSReach`. -/
theorem prvassReach_single {V : OneDimPRVASS} {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSStep V c₁ c₂) : PRVASSReach V c₁ c₂ :=
  Relation.ReflTransGen.single h

/-- Prepending a single step to `PRVASSReach`. -/
theorem prvassReach_head {V : OneDimPRVASS} {c₁ c₂ c₃ : PRVASSConfig ℕ ℕ}
    (h₁ : PRVASSStep V c₁ c₂) (h₂ : PRVASSReach V c₂ c₃) : PRVASSReach V c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Transitivity of `PRVASSReach`. -/
theorem prvassReach_trans {V : OneDimPRVASS} {c₁ c₂ c₃ : PRVASSConfig ℕ ℕ}
    (h₁ : PRVASSReach V c₁ c₂) (h₂ : PRVASSReach V c₂ c₃) : PRVASSReach V c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Monotonicity of reachability under inclusion of action lists. -/
theorem prvassReach_mono {V₁ V₂ : OneDimPRVASS}
    (hsub : ∀ a ∈ V₁.actions, a ∈ V₂.actions) {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSReach V₁ c₁ c₂) : PRVASSReach V₂ c₁ c₂ := by
  induction h with
  | refl => exact prvassReach_refl _
  | tail _ hst ih => exact prvassReach_trans ih (prvassReach_single (prvassStep_mono hsub hst))

/-- Every region-restricted run `PRVASSReachIn V P` satisfies `P` at both endpoints. -/
theorem prvassReachIn_endpoints {V : OneDimPRVASS} {P : ℕ → Prop} {k : ℕ}
    {c₁ c₂ : PRVASSConfig ℕ ℕ} (h : PRVASSReachIn V P k c₁ c₂) :
    P c₁.state ∧ P c₂.state := by
  induction h with
  | zero hc => exact ⟨hc, hc⟩
  | step hc₁ _ _ ih => exact ⟨hc₁, ih.2⟩

/-- Forgetting the region restriction of `PRVASSReachIn` yields `PRVASSReachN`. -/
theorem prvassReachIn_to_reachN {V : OneDimPRVASS} {P : ℕ → Prop} {k : ℕ}
    {c₁ c₂ : PRVASSConfig ℕ ℕ} (h : PRVASSReachIn V P k c₁ c₂) :
    PRVASSReachN V k c₁ c₂ := by
  induction h with
  | zero _ => exact PRVASSReachN.zero _
  | step _ hst _ ih => exact PRVASSReachN.step hst ih

/-- Forgetting the region restriction of `PRVASSReachIn` yields `PRVASSReach`. -/
theorem prvassReachIn_to_reach {V : OneDimPRVASS} {P : ℕ → Prop} {k : ℕ}
    {c₁ c₂ : PRVASSConfig ℕ ℕ} (h : PRVASSReachIn V P k c₁ c₂) :
    PRVASSReach V c₁ c₂ :=
  prvassReach_of_reachN (prvassReachIn_to_reachN h)

/-- First-exit decomposition for step-counted runs: any run starting inside region `P` and
ending outside `P` splits uniquely at its first exit step into a `P`-internal prefix, a single
boundary transition from `P` to `¬ P`, and a strictly shorter remaining suffix. -/
theorem prvassReachN_first_exit {V : OneDimPRVASS} {P : ℕ → Prop} {k : ℕ}
    {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSReachN V k c₁ c₂) (hP₁ : P c₁.state) (hP₂ : ¬ P c₂.state) :
    ∃ k₁ k₂ c_in c_out,
      k₁ + 1 + k₂ = k ∧
      PRVASSReachIn V P k₁ c₁ c_in ∧
      PRVASSStep V c_in c_out ∧
      P c_in.state ∧ ¬ P c_out.state ∧
      PRVASSReachN V k₂ c_out c₂ := by
  induction h with
  | zero c =>
    exact absurd hP₁ hP₂
  | @step k' a b c hst hrest ih =>
    by_cases hPb : P b.state
    · obtain ⟨k₁, k₂, c_in, c_out, hsum, hpref, hexit, hin, hout, hsuf⟩ := ih hPb hP₂
      exact ⟨k₁ + 1, k₂, c_in, c_out, by omega,
        PRVASSReachIn.step hP₁ hst hpref, hexit, hin, hout, hsuf⟩
    · exact ⟨0, k', a, b, by omega, PRVASSReachIn.zero hP₁, hst, hP₁, hPb, hrest⟩

/-- Region-restricted first-exit decomposition: if a run stays within an outer region `Q`,
starts inside a subregion `P ⊆ Q`, and ends outside `P`, it splits at its first exit from `P`
with the remaining suffix still staying within `Q`. -/
theorem prvassReachIn_first_exit {V : OneDimPRVASS} {Q P : ℕ → Prop} {k : ℕ}
    {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (h : PRVASSReachIn V Q k c₁ c₂) (hP₁ : P c₁.state) (hP₂ : ¬ P c₂.state) :
    ∃ k₁ k₂ c_in c_out,
      k₁ + 1 + k₂ = k ∧
      PRVASSReachIn V P k₁ c₁ c_in ∧
      PRVASSStep V c_in c_out ∧
      P c_in.state ∧ ¬ P c_out.state ∧
      PRVASSReachIn V Q k₂ c_out c₂ := by
  induction h with
  | zero _ =>
    exact absurd hP₁ hP₂
  | @step k' a b c _ hst hrest ih =>
    by_cases hPb : P b.state
    · obtain ⟨k₁, k₂, c_in, c_out, hsum, hpref, hexit, hin, hout, hsuf⟩ := ih hPb hP₂
      exact ⟨k₁ + 1, k₂, c_in, c_out, by omega,
        PRVASSReachIn.step hP₁ hst hpref, hexit, hin, hout, hsuf⟩
    · exact ⟨0, k', a, b, by omega, PRVASSReachIn.zero hP₁, hst, hP₁, hPb, hrest⟩

/-- Characterization of a single-state pop-and-increment self-loop `z̄^p +^c`: if every
self-loop at `q` has instruction sequence `z̄^p +^c`, then a `k`-step stay at `q` pops `k * p`
copies of `z` and adds `k * c` to the counter. -/
theorem selfLoop_pop_inc_reachIn {V : OneDimPRVASS} {q z p c : ℕ}
    (hloop : ∀ u, (q, u, q) ∈ V.actions →
      u = List.replicate p (.pop z) ++ List.replicate c .inc)
    {k : ℕ} {w w' : List ℕ} {n n' : ℕ}
    (h : PRVASSReachIn V (fun s => s = q) k ⟨q, w, n⟩ ⟨q, w', n'⟩) :
    w = List.replicate (k * p) z ++ w' ∧ n' = n + k * c := by
  generalize hc₁ : (⟨q, w, n⟩ : PRVASSConfig ℕ ℕ) = c₁ at h
  generalize hc₂ : (⟨q, w', n'⟩ : PRVASSConfig ℕ ℕ) = c₂ at h
  induction h generalizing w n with
  | zero _ =>
    subst hc₁
    cases hc₂
    simp
  | @step k' a b d _ hst hrest ih =>
    subst hc₁
    have hbq : b.state = q := (prvassReachIn_endpoints hrest).1
    obtain ⟨u, hmem, hexec⟩ := hst
    have hmem' : (q, u, q) ∈ V.actions := by
      simpa [hbq] using hmem
    have hu : u = List.replicate p (.pop z) ++ List.replicate c .inc := hloop u hmem'
    subst hu
    rw [execSeq_replicate_pop_inc_iff] at hexec
    dsimp only at hexec
    have hb_eq : (⟨q, b.stack, b.counter⟩ : PRVASSConfig ℕ ℕ) = b := by
      cases b
      simp_all
    obtain ⟨hw_rest, hn_rest⟩ := ih hb_eq hc₂
    refine ⟨?_, ?_⟩
    · rw [hexec.1, hw_rest, ← List.append_assoc, ← List.replicate_add]
      congr 2
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · rw [hn_rest, hexec.2, Nat.add_mul, Nat.one_mul]
      omega

/-- Forward construction for a single-state pop-and-increment self-loop `z̄^p +^c`. -/
theorem selfLoop_pop_inc_build {V : OneDimPRVASS} {q z p c : ℕ}
    (hmem : (q, List.replicate p (.pop z) ++ List.replicate c .inc, q) ∈ V.actions)
    (k : ℕ) (w : List ℕ) (n : ℕ) :
    PRVASSReach V ⟨q, List.replicate (k * p) z ++ w, n⟩ ⟨q, w, n + k * c⟩ := by
  induction k generalizing n with
  | zero =>
    simpa using prvassReach_refl (V := V) ⟨q, w, n⟩
  | succ k ih =>
    have hsplit : List.replicate ((k + 1) * p) z ++ w =
        List.replicate p z ++ (List.replicate (k * p) z ++ w) := by
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hst : PRVASSStep V
        ⟨q, List.replicate ((k + 1) * p) z ++ w, n⟩
        ⟨q, List.replicate (k * p) z ++ w, n + c⟩ := by
      refine ⟨List.replicate p (.pop z) ++ List.replicate c .inc, hmem, ?_⟩
      rw [hsplit]
      exact (execSeq_replicate_pop_inc_iff z p c _ _ n (n + c)).mpr ⟨rfl, rfl⟩
    have htail := ih (n + c)
    have hcnt : n + c + k * c = n + (k + 1) * c := by
      have : (k + 1) * c = c + k * c := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    rw [hcnt] at htail
    exact Relation.ReflTransGen.head hst htail

/-- Characterization of a single-state decrement-and-push self-loop `- z`: if every self-loop
at `q` is `[.dec, .push z]`, then a `k`-step stay at `q` decreases the counter by `k` and
prepends `k` copies of `z` to the stack. -/
theorem selfLoop_dec_push_reachIn {V : OneDimPRVASS} {q z : ℕ}
    (hloop : ∀ u, (q, u, q) ∈ V.actions → u = [.dec, .push z])
    {k : ℕ} {w w' : List ℕ} {n n' : ℕ}
    (h : PRVASSReachIn V (fun s => s = q) k ⟨q, w, n⟩ ⟨q, w', n'⟩) :
    n = n' + k ∧ w' = List.replicate k z ++ w := by
  generalize hc₁ : (⟨q, w, n⟩ : PRVASSConfig ℕ ℕ) = c₁ at h
  generalize hc₂ : (⟨q, w', n'⟩ : PRVASSConfig ℕ ℕ) = c₂ at h
  induction h generalizing w n with
  | zero _ =>
    subst hc₁
    cases hc₂
    simp
  | @step k' a b d _ hst hrest ih =>
    subst hc₁
    have hbq : b.state = q := (prvassReachIn_endpoints hrest).1
    obtain ⟨u, hmem, hexec⟩ := hst
    have hmem' : (q, u, q) ∈ V.actions := by
      simpa [hbq] using hmem
    have hu : u = [.dec, .push z] := hloop u hmem'
    subst hu
    rw [execSeq_dec_push_iff] at hexec
    dsimp only at hexec
    have hb_eq : (⟨q, b.stack, b.counter⟩ : PRVASSConfig ℕ ℕ) = b := by
      cases b
      simp_all
    obtain ⟨hn_rest, hw_rest⟩ := ih hb_eq hc₂
    refine ⟨by omega, ?_⟩
    rw [hw_rest, hexec.2, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- Forward construction for a single-state decrement-and-push self-loop `- z`. -/
theorem selfLoop_dec_push_build {V : OneDimPRVASS} {q z : ℕ}
    (hmem : (q, [.dec, .push z], q) ∈ V.actions)
    (k : ℕ) (w : List ℕ) (n : ℕ) :
    PRVASSReach V ⟨q, w, n + k⟩ ⟨q, List.replicate k z ++ w, n⟩ := by
  induction k generalizing w with
  | zero =>
    simpa using prvassReach_refl (V := V) ⟨q, w, n⟩
  | succ k ih =>
    have hst : PRVASSStep V ⟨q, w, n + (k + 1)⟩ ⟨q, z :: w, n + k⟩ := by
      refine ⟨[.dec, .push z], hmem, ?_⟩
      exact (execSeq_dec_push_iff z w (z :: w) (n + (k + 1)) (n + k)).mpr ⟨by omega, rfl⟩
    have htail := ih (z :: w)
    have hstack : List.replicate k z ++ z :: w = List.replicate (k + 1) z ++ w := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hstack] at htail
    exact Relation.ReflTransGen.head hst htail

/-! ## Section 4: `Primcodable` Representations and Primitive-Recursive Constructors -/

/-- Explicit equivalence encoding `PRVASSInstr ℕ` into `(Bool × ℕ) ⊕ Option Bool`. -/
def prvassInstrEquiv : PRVASSInstr ℕ ≃ (Bool × ℕ) ⊕ Option Bool where
  toFun
    | .push z => Sum.inl (false, z)
    | .pop z => Sum.inl (true, z)
    | .inc => Sum.inr none
    | .dec => Sum.inr (some false)
    | .reset => Sum.inr (some true)
  invFun
    | Sum.inl (false, z) => .push z
    | Sum.inl (true, z) => .pop z
    | Sum.inr none => .inc
    | Sum.inr (some false) => .dec
    | Sum.inr (some true) => .reset
  left_inv
    | .push _ => rfl
    | .pop _ => rfl
    | .inc => rfl
    | .dec => rfl
    | .reset => rfl
  right_inv
    | Sum.inl (false, _) => rfl
    | Sum.inl (true, _) => rfl
    | Sum.inr none => rfl
    | Sum.inr (some false) => rfl
    | Sum.inr (some true) => rfl

/-- `Primcodable` instance for `PRVASSInstr ℕ`. -/
instance instPrimcodablePRVASSInstr : Primcodable (PRVASSInstr ℕ) :=
  Primcodable.ofEquiv _ prvassInstrEquiv

/-- Explicit equivalence between `OneDimPRVASS` and `ℕ × ℕ × List PRVASSAction`. -/
def oneDimPRVASSEquiv : OneDimPRVASS ≃ ℕ × ℕ × List PRVASSAction where
  toFun V := (V.numStates, V.numSymbols, V.actions)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `OneDimPRVASS`. -/
instance instPrimcodableOneDimPRVASS : Primcodable OneDimPRVASS :=
  Primcodable.ofEquiv _ oneDimPRVASSEquiv

/-- Explicit equivalence between `OneDimPRVASSInstance` and `OneDimPRVASS × ℕ × ℕ`. -/
def oneDimPRVASSInstanceEquiv : OneDimPRVASSInstance ≃ OneDimPRVASS × ℕ × ℕ where
  toFun inst := (inst.sys, inst.src, inst.tgt)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `OneDimPRVASSInstance`. -/
instance instPrimcodableOneDimPRVASSInstance : Primcodable OneDimPRVASSInstance :=
  Primcodable.ofEquiv _ oneDimPRVASSInstanceEquiv

/-- Constructing a `OneDimPRVASS` from primitive-recursive components is primitive recursive. -/
theorem primrec_oneDimPRVASS_mk {α : Type} [Primcodable α]
    {fQ fG : α → ℕ} {fA : α → List PRVASSAction}
    (hQ : Primrec fQ) (hG : Primrec fG) (hA : Primrec fA) :
    Primrec (fun a => (⟨fQ a, fG a, fA a⟩ : OneDimPRVASS)) := by
  have hinv : Primrec (fun p : ℕ × ℕ × List PRVASSAction => oneDimPRVASSEquiv.symm p) :=
    Primrec.of_equiv_symm (α := ℕ × ℕ × List PRVASSAction) (e := oneDimPRVASSEquiv)
  exact hinv.comp (hQ.pair (hG.pair hA))

/-- Constructing a `OneDimPRVASSInstance` from primitive-recursive components is primitive
recursive. -/
theorem primrec_oneDimPRVASSInstance_mk {α : Type} [Primcodable α]
    {fV : α → OneDimPRVASS} {fS fT : α → ℕ}
    (hV : Primrec fV) (hS : Primrec fS) (hT : Primrec fT) :
    Primrec (fun a => (⟨fV a, fS a, fT a⟩ : OneDimPRVASSInstance)) := by
  have hinv : Primrec (fun p : OneDimPRVASS × ℕ × ℕ => oneDimPRVASSInstanceEquiv.symm p) :=
    Primrec.of_equiv_symm (α := OneDimPRVASS × ℕ × ℕ) (e := oneDimPRVASSInstanceEquiv)
  exact hinv.comp (hV.pair (hS.pair hT))

/-- Constructing a `PRVASSAction` triple `(src, seq, tgt)` is primitive recursive. -/
theorem primrec_prvassAction_mk {α : Type} [Primcodable α]
    {fS fT : α → ℕ} {fU : α → List (PRVASSInstr ℕ)}
    (hS : Primrec fS) (hU : Primrec fU) (hT : Primrec fT) :
    Primrec (fun a => ((fS a, fU a, fT a) : PRVASSAction)) :=
  hS.pair (hU.pair hT)

/-! ## Section 5: Generic 3-State Loop-Bridge-Loop-Reset Gadget Framework -/

/-- Generic action list of a 3-state gadget `(q1, q2, q3)` over tally symbol `z` with
`q1`-loop `z̄^p +^c`, bridge sequences `mids` from `q1` to `q2`, `q2`-loop `- z`, and final
counter reset `r` from `q2` to `q3`. -/
def mkGadgetActions (z q1 q2 q3 p c : ℕ) (mids : List (List (PRVASSInstr ℕ))) :
    List PRVASSAction :=
  [(q1, List.replicate p (.pop z) ++ List.replicate c .inc, q1)] ++
    mids.map (fun u => (q1, u, q2)) ++
    [(q2, [.dec, .push z], q2), (q2, [.reset], q3)]

/-- Isolation hypothesis for an embedded 3-state gadget `(q1, q2, q3)` inside a 1-PRVASS `V`. -/
structure GadgetIsolated (V : OneDimPRVASS) (z q1 q2 q3 p c : ℕ)
    (mids : List (List (PRVASSInstr ℕ))) : Prop where
  h12 : q1 ≠ q2
  h23 : q2 ≠ q3
  h13 : q1 ≠ q3
  h1_self : ∀ u, (q1, u, q1) ∈ V.actions →
    u = List.replicate p (.pop z) ++ List.replicate c .inc
  h1_out : ∀ u q', (q1, u, q') ∈ V.actions → q' ≠ q1 → q' = q2 ∧ u ∈ mids
  h2_self : ∀ u, (q2, u, q2) ∈ V.actions → u = [.dec, .push z]
  h2_out : ∀ u q', (q2, u, q') ∈ V.actions → q' ≠ q2 → q' = q3 ∧ u = [.reset]
  h3_no_in : ∀ u q', (q3, u, q') ∈ V.actions → ¬ (q' = q1 ∨ q' = q2 ∨ q' = q3)

/-- Soundness decomposition of any run traversing an isolated 3-state gadget from `q1` to `q3`
while staying inside `{q1, q2, q3}`: the counter exits strictly at `0`. -/
theorem gadget_reachIn_decomp {V : OneDimPRVASS} {z q1 q2 q3 p c : ℕ}
    {mids : List (List (PRVASSInstr ℕ))} (hiso : GadgetIsolated V z q1 q2 q3 p c mids)
    {k : ℕ} {w₁ w₃ : List ℕ} {n₁ n₃ : ℕ}
    (h : PRVASSReachIn V (fun s => s = q1 ∨ s = q2 ∨ s = q3) k ⟨q1, w₁, n₁⟩ ⟨q3, w₃, n₃⟩) :
    ∃ j₁ j₂ mid w_a w_b n_b,
      mid ∈ mids ∧
      w₁ = List.replicate (j₁ * p) z ++ w_a ∧
      execSeq mid (w_a, n₁ + j₁ * c) = some (w_b, n_b) ∧
      j₂ ≤ n_b ∧
      w₃ = List.replicate j₂ z ++ w_b ∧
      n₃ = 0 := by
  obtain ⟨k₁, k₂, c_in1, c_out1, _, hpref1, hexit1, hin1, hout1, hrest1⟩ :=
    prvassReachIn_first_exit (P := fun s => s = q1) h rfl hiso.h13.symm
  have hc_in1 : (⟨q1, c_in1.stack, c_in1.counter⟩ : PRVASSConfig ℕ ℕ) = c_in1 := by
    cases c_in1; simp_all
  rw [← hc_in1] at hpref1
  obtain ⟨hw1, hn1⟩ := selfLoop_pop_inc_reachIn hiso.h1_self hpref1
  obtain ⟨mid, hmem1, hexec1⟩ := hexit1
  rw [hin1] at hmem1
  obtain ⟨hq2, hmid_mem⟩ := hiso.h1_out mid c_out1.state hmem1 hout1
  have hc_out1 : (⟨q2, c_out1.stack, c_out1.counter⟩ : PRVASSConfig ℕ ℕ) = c_out1 := by
    cases c_out1; simp_all
  rw [← hc_out1] at hrest1
  obtain ⟨j₂, k₃, c_in2, c_out2, _, hpref2, hexit2, hin2, hout2, hrest2⟩ :=
    prvassReachIn_first_exit (P := fun s => s = q2) hrest1 rfl hiso.h23.symm
  have hc_in2 : (⟨q2, c_in2.stack, c_in2.counter⟩ : PRVASSConfig ℕ ℕ) = c_in2 := by
    cases c_in2; simp_all
  rw [← hc_in2] at hpref2
  obtain ⟨hn2, hw2⟩ := selfLoop_dec_push_reachIn hiso.h2_self hpref2
  obtain ⟨u2, hmem2, hexec2⟩ := hexit2
  rw [hin2] at hmem2
  obtain ⟨hq3, hu2⟩ := hiso.h2_out u2 c_out2.state hmem2 hout2
  subst hu2
  simp only [execSeq_singleton, execInstr_reset, Option.some.injEq, Prod.mk.injEq] at hexec2
  have hk3_zero : k₃ = 0 := by
    cases hrest2 with
    | zero _ => rfl
    | step _ hst3 htail3 =>
      obtain ⟨u3, hmem3, _⟩ := hst3
      rw [hq3] at hmem3
      exact absurd (prvassReachIn_endpoints htail3).1 (hiso.h3_no_in u3 _ hmem3)
  subst hk3_zero
  cases hrest2 with
  | zero _ =>
    refine ⟨k₁, j₂, mid, c_in1.stack, c_out1.stack, c_out1.counter, hmid_mem, hw1, ?_,
      by omega, ?_, ?_⟩
    · rw [← hn1]
      exact hexec1
    · dsimp only at hexec2
      rw [← hexec2.1, hw2]
    · exact hexec2.2.symm

/-- Completeness construction across any embedded 3-state gadget `(q1, q2, q3)`. -/
theorem gadget_reach_build {V : OneDimPRVASS} {z q1 q2 q3 p c : ℕ}
    {mids : List (List (PRVASSInstr ℕ))}
    (hsub : ∀ a ∈ mkGadgetActions z q1 q2 q3 p c mids, a ∈ V.actions)
    {j₁ j₂ : ℕ} {mid : List (PRVASSInstr ℕ)} {w_a w_b : List ℕ} {n₁ n_b : ℕ}
    (hmid : mid ∈ mids)
    (hexec : execSeq mid (w_a, n₁ + j₁ * c) = some (w_b, n_b))
    (hle : j₂ ≤ n_b) :
    PRVASSReach V
      ⟨q1, List.replicate (j₁ * p) z ++ w_a, n₁⟩
      ⟨q3, List.replicate j₂ z ++ w_b, 0⟩ := by
  have h1 : (q1, List.replicate p (.pop z) ++ List.replicate c .inc, q1) ∈ V.actions :=
    hsub _ (by simp [mkGadgetActions])
  have hmid_act : (q1, mid, q2) ∈ V.actions := by
    apply hsub
    simp only [mkGadgetActions, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨mid, hmid, rfl⟩)
  have h2 : (q2, [.dec, .push z], q2) ∈ V.actions :=
    hsub _ (by simp [mkGadgetActions])
  have h3 : (q2, [.reset], q3) ∈ V.actions :=
    hsub _ (by simp [mkGadgetActions])
  have hr1 := selfLoop_pop_inc_build h1 j₁ w_a n₁
  have hst1 : PRVASSStep V ⟨q1, w_a, n₁ + j₁ * c⟩ ⟨q2, w_b, n_b⟩ := ⟨mid, hmid_act, hexec⟩
  have hr2 : PRVASSReach V ⟨q2, w_b, n_b⟩ ⟨q2, List.replicate j₂ z ++ w_b, n_b - j₂⟩ := by
    have := selfLoop_dec_push_build h2 j₂ w_b (n_b - j₂)
    rwa [Nat.sub_add_cancel hle] at this
  have hst2 : PRVASSStep V ⟨q2, List.replicate j₂ z ++ w_b, n_b - j₂⟩
      ⟨q3, List.replicate j₂ z ++ w_b, 0⟩ :=
    ⟨[.reset], h3, rfl⟩
  exact prvassReach_trans hr1
    (prvassReach_head hst1 (prvassReach_trans hr2 (prvassReach_single hst2)))

/-- Isolation lemma for any standalone 3-state gadget system. -/
theorem standalone_gadget_isolated (z p c : ℕ) (mids : List (List (PRVASSInstr ℕ))) :
    GadgetIsolated ⟨3, 9, mkGadgetActions z 0 1 2 p c mids⟩ z 0 1 2 p c mids where
  h12 := by decide
  h23 := by decide
  h13 := by decide
  h1_self := fun u hmem => by
    simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with (⟨_, hu, _⟩ | ⟨_, _, _, _, h01⟩) | (⟨h01, _, _⟩ | ⟨h01, _, _⟩)
    · exact hu
    · omega
    · omega
    · omega
  h1_out := fun u q' hmem hne => by
    simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with (⟨_, _, hq⟩ | ⟨m, hm, _, rfl, hq⟩) | (⟨h01, _, _⟩ | ⟨h01, _, _⟩)
    · exact absurd hq hne
    · exact ⟨hq.symm, hm⟩
    · omega
    · omega
  h2_self := fun u hmem => by
    simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with (⟨h10, _, _⟩ | ⟨_, _, h10, _, _⟩) | (⟨_, hu, _⟩ | ⟨_, _, h12⟩)
    · omega
    · omega
    · exact hu
    · omega
  h2_out := fun u q' hmem hne => by
    simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with (⟨h10, _, _⟩ | ⟨_, _, h10, _, _⟩) | (⟨_, _, hq⟩ | ⟨_, hu, hq⟩)
    · omega
    · omega
    · exact absurd hq hne
    · exact ⟨hq, hu⟩
  h3_no_in := fun u q' hmem => by
    simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with (⟨h, _, _⟩ | ⟨_, _, h, _, _⟩) | (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega

/-- Every step in a standalone 3-state gadget system remains within `{0, 1, 2}`. -/
theorem standalone_reach_to_reachIn {z p c : ℕ} {mids : List (List (PRVASSInstr ℕ))}
    {k : ℕ} {c₁ c₂ : PRVASSConfig ℕ ℕ}
    (hc₁ : c₁.state = 0 ∨ c₁.state = 1 ∨ c₁.state = 2)
    (h : PRVASSReachN ⟨3, 9, mkGadgetActions z 0 1 2 p c mids⟩ k c₁ c₂) :
    PRVASSReachIn ⟨3, 9, mkGadgetActions z 0 1 2 p c mids⟩
      (fun s => s = 0 ∨ s = 1 ∨ s = 2) k c₁ c₂ := by
  induction h with
  | zero _ => exact PRVASSReachIn.zero hc₁
  | @step _ a b _ hst _ ih =>
    have ⟨u, hmem, _⟩ := hst
    have hnext : b.state = 0 ∨ b.state = 1 ∨ b.state = 2 := by
      simp only [mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, Prod.mk.injEq] at hmem
      rcases hmem with (⟨_, _, h2⟩ | ⟨_, _, _, _, h2⟩) | (⟨_, _, h2⟩ | ⟨_, _, h2⟩) <;> omega
    exact PRVASSReachIn.step hc₁ hst (ih hnext)

/-- Generic glued 3-state gadget actions between `src` and `dst` over tally symbol `z`, using
internal state triple `(q1, q1 + 1, q1 + 2)`. -/
def glueGadget (z src dst q1 p c : ℕ) (mids : List (List (PRVASSInstr ℕ))) : List PRVASSAction :=
  [(src, [], q1)] ++ mkGadgetActions z q1 (q1 + 1) (q1 + 2) p c mids ++ [(q1 + 2, [], dst)]

/-- Six-case action classification for `glueGadget`. -/
theorem glueGadget_cases {z src dst q1 p c : ℕ} {mids : List (List (PRVASSInstr ℕ))}
    {a : PRVASSAction} (ha : a ∈ glueGadget z src dst q1 p c mids) :
    a = (src, [], q1) ∨
    a = (q1, List.replicate p (.pop z) ++ List.replicate c .inc, q1) ∨
    (a.1 = q1 ∧ a.2.2 = q1 + 1 ∧ a.2.1 ∈ mids) ∨
    a = (q1 + 1, [.dec, .push z], q1 + 1) ∨
    a = (q1 + 1, [.reset], q1 + 2) ∨
    a = (q1 + 2, [], dst) := by
  simp only [glueGadget, mkGadgetActions, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at ha
  rcases ha with (rfl | ((rfl | ⟨u, hu, h⟩) | (rfl | rfl))) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [← h]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hu⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Endpoint bounds for any action in `glueGadget`. -/
theorem glueGadget_endpoints {z src dst q1 p c : ℕ} {mids : List (List (PRVASSInstr ℕ))}
    {a : PRVASSAction} (ha : a ∈ glueGadget z src dst q1 p c mids) :
    (a.1 = src ∧ a.2.1 = [] ∧ a.2.2 = q1) ∨
    (q1 ≤ a.1 ∧ a.1 ≤ q1 + 1 ∧ q1 ≤ a.2.2 ∧ a.2.2 ≤ q1 + 2) ∨
    (a.1 = q1 + 2 ∧ a.2.1 = [] ∧ a.2.2 = dst) := by
  rcases glueGadget_cases ha with rfl | rfl | ⟨h1, h2, _⟩ | rfl | rfl | rfl <;> try dsimp only
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨le_rfl, by omega, le_rfl, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, le_rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, le_rfl, by omega, le_rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Symbol-bound predicate for a single 1-PRVASS instruction over the `9`-symbol alphabet. -/
abbrev instrSymLt9 (i : PRVASSInstr ℕ) : Prop :=
  match i with | .push s => s < 9 | .pop s => s < 9 | _ => True

/-- Every instruction in `z̄^p +^c` has stack symbols `< 9` whenever `z < 9`. -/
theorem instr_sym_lt_nine_rep {z : ℕ} (hz : z < 9) (p c : ℕ) (i : PRVASSInstr ℕ)
    (hi : i ∈ List.replicate p (.pop z) ++ List.replicate c .inc) : instrSymLt9 i := by
  rcases List.mem_append.mp hi with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]; exact hz
  · rw [(List.mem_replicate.mp h2).2]; trivial

/-- Well-formedness bounds for any glued gadget `glueGadget`. -/
theorem glueGadget_wf {N z src dst q1 p c : ℕ} {mids : List (List (PRVASSInstr ℕ))}
    (hz : z < 9) (hs : src < N) (hd : dst < N) (hq : q1 + 2 < N)
    (hmids : ∀ u ∈ mids, ∀ i ∈ u, instrSymLt9 i)
    {a : PRVASSAction} (ha : a ∈ glueGadget z src dst q1 p c mids) :
    a.1 < N ∧ a.2.2 < N ∧ ∀ i ∈ a.2.1, instrSymLt9 i := by
  rcases glueGadget_cases ha with rfl | rfl | ⟨h1, h2, hu⟩ | rfl | rfl | rfl <;> try dsimp only
  · exact ⟨hs, by omega, fun _ h => by cases h⟩
  · exact ⟨by omega, by omega, instr_sym_lt_nine_rep hz _ _⟩
  · exact ⟨by omega, by omega, hmids _ hu⟩
  · exact ⟨by omega, by omega, fun i hi => by
      rcases (by simpa using hi : i = .dec ∨ i = .push z) with rfl | rfl
      · trivial
      · exact hz⟩
  · exact ⟨by omega, by omega, fun i hi => by rw [List.mem_singleton.mp hi]; trivial⟩
  · exact ⟨by omega, hd, fun _ h => by cases h⟩

/-- Constructing `GadgetIsolated` from block isolation for any glued gadget `glueGadget`. -/
theorem glued_gadget_isolated {V : OneDimPRVASS} {z src dst q1 p c : ℕ}
    {mids : List (List (PRVASSInstr ℕ))} (hs : src < q1) (hd : dst < q1)
    (hblock : ∀ a ∈ V.actions, q1 ≤ a.1 ∧ a.1 ≤ q1 + 2 → a ∈ glueGadget z src dst q1 p c mids) :
    GadgetIsolated V z q1 (q1 + 1) (q1 + 2) p c mids where
  h12 := by omega
  h23 := by omega
  h13 := by omega
  h1_self := fun u hm => by
    rcases glueGadget_cases (hblock _ hm ⟨le_rfl, by omega⟩) with
      h | h | ⟨_, h, _⟩ | h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; exact h.2.1
    · dsimp only at h; omega
    all_goals simp only [Prod.mk.injEq] at h; omega
  h1_out := fun u q' hm hne => by
    rcases glueGadget_cases (hblock _ hm ⟨le_rfl, by omega⟩) with
      h | h | ⟨_, hq, hu⟩ | h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; exact absurd h.2.2 hne
    · exact ⟨hq, hu⟩
    all_goals simp only [Prod.mk.injEq] at h; omega
  h2_self := fun u hm => by
    rcases glueGadget_cases (hblock _ hm ⟨by omega, by omega⟩) with
      h | h | ⟨h, _, _⟩ | h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · dsimp only at h; omega
    · simp only [Prod.mk.injEq] at h; exact h.2.1
    all_goals simp only [Prod.mk.injEq] at h; omega
  h2_out := fun u q' hm hne => by
    rcases glueGadget_cases (hblock _ hm ⟨by omega, by omega⟩) with
      h | h | ⟨h, _, _⟩ | h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · dsimp only at h; omega
    · simp only [Prod.mk.injEq] at h; exact absurd h.2.2 hne
    · simp only [Prod.mk.injEq] at h; exact ⟨h.2.2, h.2.1⟩
    · simp only [Prod.mk.injEq] at h; omega
  h3_no_in := fun u q' hm => by
    rcases glueGadget_cases (hblock _ hm ⟨by omega, le_rfl⟩) with
      h | h | ⟨h, _, _⟩ | h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · dsimp only at h; omega
    all_goals simp only [Prod.mk.injEq] at h; omega

/-- `min : ℕ → ℕ → ℕ` is primitive recursive via `min a b = b - (b - a)`. -/
theorem primrec_nat_min : Primrec₂ (min : ℕ → ℕ → ℕ) :=
  (Primrec.nat_sub.comp Primrec.snd (Primrec.nat_sub.comp Primrec.snd Primrec.fst)).of_eq
    fun p => by simp only [min_def]; split_ifs <;> omega

/-- Prepending a constant-instruction action `(fS a, u, fT a)` is primitive recursive. -/
theorem primrec_action_cons {α : Type} [Primcodable α]
    {fS fT : α → ℕ} {u : List (PRVASSInstr ℕ)} {rest : α → List PRVASSAction}
    (hS : Primrec fS) (hT : Primrec fT) (hrest : Primrec rest) :
    Primrec (fun a => (fS a, u, fT a) :: rest a) :=
  Primrec.list_cons.comp (primrec_prvassAction_mk hS (Primrec.const u) hT) hrest

end PNP.SchmitzZ19PRVASSModelCore
