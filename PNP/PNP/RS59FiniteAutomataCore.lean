/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Finite Automata Core (Rabin–Scott 1959)

Concrete finite-state automata models following M. O. Rabin and D. Scott,
*"Finite Automata and Their Decision Problems"* (*IBM J. Res. Dev.* 3(2):114–125, 1959,
`doi:10.1147/rd.32.0114`):

1. **One-way deterministic finite automata (`RS59DFA`):** executable transition semantics
   and full Boolean closure (`complementDFA`, `productDFA`, `interDFA`, `unionDFA`,
   `symmDiffDFA`, `diffDFA`).
2. **Nondeterministic finite automata (`RS59NFA`):** subset-construction powerset
   determinization (`subsetDFA`, exact `2^|Q|` state count) and language reversal
   (`reverseNFA`, `reverseDFA`).
3. **Two-way deterministic finite automata (`TwoWayDFA`):** finite tape `⊢ w ⊣` with
   left/right head moves (`Dir.L | Dir.R`), general prefix-tape execution (`runTape`),
   accepting/rejecting/looping trichotomy, and exact `(|w| + 2) · |Q|` bounded-configuration
   cycle detection proving that halting, acceptance, and looping are all decidable.
4. **Two-head deterministic finite automata (`TwoHeadDFA`):** two read-only heads over `w ⊣`,
   exact `(|w| + 1)² · |Q|` cycle detection, and direct embedding of `RS59DFA`.
-/

namespace PNP.RS59FiniteAutomataCore

/-! ## Section 1: One-Way Deterministic Finite Automata -/

/-- A one-way deterministic finite automaton over state type `Q` and input alphabet `α`. -/
structure RS59DFA (Q α : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Decidable acceptance predicate on states.
  accept : Q → Bool

namespace RS59DFA

variable {Q Q₁ Q₂ α : Type}

/-- Runs `A` starting from state `q` on input word `w`. -/
def evalFrom (A : RS59DFA Q α) : Q → List α → Q
  | q, [] => q
  | q, a :: w => A.evalFrom (A.step q a) w

/-- Runs `A` from its start state on input word `w`. -/
def eval (A : RS59DFA Q α) (w : List α) : Q :=
  A.evalFrom A.start w

/-- Executable Boolean acceptance test for `A` on `w`. -/
def acceptsBool (A : RS59DFA Q α) (w : List α) : Bool :=
  A.accept (A.eval w)

/-- Propositional acceptance predicate for `A` on `w`. -/
def accepts (A : RS59DFA Q α) (w : List α) : Prop :=
  A.accept (A.eval w) = true

/-- Evaluating on the empty word leaves the state unchanged. -/
@[simp] theorem evalFrom_nil (A : RS59DFA Q α) (q : Q) :
    A.evalFrom q [] = q := rfl

/-- Evaluating on `a :: w` steps once on `a` and continues on `w`. -/
@[simp] theorem evalFrom_cons (A : RS59DFA Q α) (q : Q) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = A.evalFrom (A.step q a) w := rfl

/-- Evaluating on a concatenation `u ++ v` composes `evalFrom`. -/
@[simp] theorem evalFrom_append (A : RS59DFA Q α) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = A.evalFrom (A.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step q a)

/-- Evaluating from start on `u ++ v` continues from `A.eval u`. -/
@[simp] theorem eval_append (A : RS59DFA Q α) (u v : List α) :
    A.eval (u ++ v) = A.evalFrom (A.eval u) v :=
  A.evalFrom_append A.start u v

/-- `A.accepts w` holds iff `A.acceptsBool w = true`. -/
theorem accepts_iff_acceptsBool (A : RS59DFA Q α) (w : List α) :
    A.accepts w ↔ A.acceptsBool w = true := Iff.rfl

instance decidableAccepts (A : RS59DFA Q α) : DecidablePred A.accepts :=
  fun w => inferInstanceAs (Decidable (A.accept (A.eval w) = true))

/-- Complements the accepting states of `A`. -/
def complementDFA (A : RS59DFA Q α) : RS59DFA Q α where
  start := A.start
  step := A.step
  accept := fun q => !A.accept q

/-- `complementDFA A` preserves state evolution verbatim. -/
@[simp] theorem complementDFA_evalFrom (A : RS59DFA Q α) (q : Q) (w : List α) :
    (complementDFA A).evalFrom q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- `complementDFA A` accepts `w` iff `A` rejects `w`. -/
theorem complementDFA_accepts (A : RS59DFA Q α) (w : List α) :
    (complementDFA A).accepts w ↔ ¬ A.accepts w := by
  unfold accepts eval
  rw [complementDFA_evalFrom]
  simp [complementDFA]

/-- Direct product of `A` and `B` combined by a Boolean truth-table operator `op`. -/
def productDFA (op : Bool → Bool → Bool) (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) :
    RS59DFA (Q₁ × Q₂) α where
  start := (A.start, B.start)
  step := fun p a => (A.step p.1 a, B.step p.2 a)
  accept := fun p => op (A.accept p.1) (B.accept p.2)

/-- Product evaluation runs both component automata in lockstep. -/
@[simp] theorem productDFA_evalFrom (op : Bool → Bool → Bool)
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (p : Q₁ × Q₂) (w : List α) :
    (productDFA op A B).evalFrom p w = (A.evalFrom p.1 w, B.evalFrom p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (A.step p.1 a, B.step p.2 a)

/-- Acceptance characterization of `productDFA`. -/
theorem productDFA_accepts (op : Bool → Bool → Bool)
    (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (w : List α) :
    (productDFA op A B).accepts w ↔ op (A.accept (A.eval w)) (B.accept (B.eval w)) = true := by
  unfold accepts eval
  rw [productDFA_evalFrom]
  rfl

/-- Product-state count is `|Q₁| · |Q₂|`. -/
theorem productDFA_card [Fintype Q₁] [Fintype Q₂] :
    Fintype.card (Q₁ × Q₂) = Fintype.card Q₁ * Fintype.card Q₂ :=
  Fintype.card_prod Q₁ Q₂

/-- Intersection automaton `L(A) ∩ L(B)`. -/
def interDFA (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : RS59DFA (Q₁ × Q₂) α :=
  productDFA (· && ·) A B

/-- Union automaton `L(A) ∪ L(B)`. -/
def unionDFA (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : RS59DFA (Q₁ × Q₂) α :=
  productDFA (· || ·) A B

/-- Symmetric-difference automaton `L(A) ∆ L(B)`. -/
def symmDiffDFA (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : RS59DFA (Q₁ × Q₂) α :=
  productDFA xor A B

/-- Set-difference automaton `L(A) \ L(B)`. -/
def diffDFA (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) : RS59DFA (Q₁ × Q₂) α :=
  productDFA (fun a b => a && !b) A B

/-- `interDFA A B` accepts `w` iff both `A` and `B` accept `w`. -/
theorem interDFA_accepts (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (w : List α) :
    (interDFA A B).accepts w ↔ A.accepts w ∧ B.accepts w := by
  rw [interDFA, productDFA_accepts]
  simp [accepts]

/-- `unionDFA A B` accepts `w` iff either `A` or `B` accepts `w`. -/
theorem unionDFA_accepts (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (w : List α) :
    (unionDFA A B).accepts w ↔ A.accepts w ∨ B.accepts w := by
  rw [unionDFA, productDFA_accepts]
  simp [accepts]

/-- `symmDiffDFA A B` accepts `w` iff `A` and `B` disagree on `w`. -/
theorem symmDiffDFA_accepts (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (w : List α) :
    (symmDiffDFA A B).accepts w ↔ ¬ (A.accepts w ↔ B.accepts w) := by
  rw [symmDiffDFA, productDFA_accepts]
  unfold accepts
  cases A.accept (A.eval w) <;> cases B.accept (B.eval w) <;> simp

/-- `diffDFA A B` accepts `w` iff `A` accepts `w` and `B` rejects `w`. -/
theorem diffDFA_accepts (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) (w : List α) :
    (diffDFA A B).accepts w ↔ A.accepts w ∧ ¬ B.accepts w := by
  rw [diffDFA, productDFA_accepts]
  unfold accepts
  cases A.accept (A.eval w) <;> cases B.accept (B.eval w) <;> simp

end RS59DFA

/-! ## Section 2: Nondeterministic Finite Automata, Subset Construction, and Reversal -/

/-- A one-way nondeterministic finite automaton (Rabin–Scott 1959, Definition 9) with a set
of start states, nondeterministic transition relation, and accepting-state predicate. -/
structure RS59NFA (Q α : Type) where
  -- Initial-state membership predicate.
  start : Q → Bool
  -- Nondeterministic transition relation `q --a--> q'`.
  step : Q → α → Q → Bool
  -- Accepting-state predicate.
  accept : Q → Bool

namespace RS59NFA

variable {Q α : Type}

/-- Reachability relation: `N.reaches q w q'` holds iff there is a run from `q` to `q'` on `w`. -/
def reaches (N : RS59NFA Q α) : Q → List α → Q → Prop
  | q, [], q' => q = q'
  | q, a :: w, q' => ∃ q₁, N.step q a q₁ = true ∧ N.reaches q₁ w q'

/-- `N` accepts `w` iff some start state reaches some accepting state along `w`. -/
def accepts (N : RS59NFA Q α) (w : List α) : Prop :=
  ∃ q₀ q₁, N.start q₀ = true ∧ N.reaches q₀ w q₁ ∧ N.accept q₁ = true

/-- Reachability on the empty word is state equality. -/
@[simp] theorem reaches_nil (N : RS59NFA Q α) (q q' : Q) :
    N.reaches q [] q' ↔ q = q' := Iff.rfl

/-- Reachability on `a :: w` factors through an intermediate state after `a`. -/
@[simp] theorem reaches_cons (N : RS59NFA Q α) (q : Q) (a : α) (w : List α) (q' : Q) :
    N.reaches q (a :: w) q' ↔ ∃ q₁, N.step q a q₁ = true ∧ N.reaches q₁ w q' := Iff.rfl

/-- Reachability on `u ++ v` factors through an intermediate state between `u` and `v`. -/
theorem reaches_append (N : RS59NFA Q α) (q : Q) (u v : List α) (q' : Q) :
    N.reaches q (u ++ v) q' ↔ ∃ qm, N.reaches q u qm ∧ N.reaches qm v q' := by
  induction u generalizing q with
  | nil =>
      constructor
      · intro h; exact ⟨q, rfl, h⟩
      · rintro ⟨qm, rfl, h⟩; exact h
  | cons a u ih =>
      constructor
      · rintro ⟨q₁, hstep, hrest⟩
        obtain ⟨qm, hu, hv⟩ := (ih q₁).mp hrest
        exact ⟨qm, ⟨q₁, hstep, hu⟩, hv⟩
      · rintro ⟨qm, ⟨q₁, hstep, hu⟩, hv⟩
        exact ⟨q₁, hstep, (ih q₁).mpr ⟨qm, hu, hv⟩⟩

/-- Reachability on `u ++ [a]` factors through the state just before `a`. -/
theorem reaches_snoc (N : RS59NFA Q α) (q : Q) (u : List α) (a : α) (q' : Q) :
    N.reaches q (u ++ [a]) q' ↔ ∃ qm, N.reaches q u qm ∧ N.step qm a q' = true := by
  rw [reaches_append]
  constructor
  · rintro ⟨qm, hu, q₁, hstep, rfl⟩
    exact ⟨qm, hu, hstep⟩
  · rintro ⟨qm, hu, hstep⟩
    exact ⟨qm, hu, q', hstep, rfl⟩

/-- Embeds any `RS59DFA` into an `RS59NFA` on the same state set. -/
def dfaToNFA [DecidableEq Q] (A : RS59DFA Q α) : RS59NFA Q α where
  start := fun q => decide (q = A.start)
  step := fun q a q' => decide (A.step q a = q')
  accept := A.accept

/-- Reachability in `dfaToNFA A` coincides with deterministic `evalFrom`. -/
theorem dfaToNFA_reaches [DecidableEq Q] (A : RS59DFA Q α) (q : Q) (w : List α) (q' : Q) :
    (dfaToNFA A).reaches q w q' ↔ A.evalFrom q w = q' := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simp only [reaches_cons, dfaToNFA, decide_eq_true_eq, RS59DFA.evalFrom_cons]
      constructor
      · rintro ⟨q₁, rfl, h⟩; exact (ih _).mp h
      · intro h; exact ⟨A.step q a, rfl, (ih _).mpr h⟩

/-- `dfaToNFA A` accepts the exact same language as `A`. -/
theorem dfaToNFA_accepts [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    (dfaToNFA A).accepts w ↔ A.accepts w := by
  unfold accepts RS59DFA.accepts RS59DFA.eval
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    have hq0 : q₀ = A.start := by simpa [dfaToNFA] using h0
    subst hq0
    have hq1 : A.evalFrom A.start w = q₁ := (dfaToNFA_reaches A A.start w q₁).mp hreach
    simpa [dfaToNFA, hq1] using hacc
  · intro hacc
    exact ⟨A.start, A.evalFrom A.start w, by simp [dfaToNFA],
      (dfaToNFA_reaches A A.start w _).mpr rfl, hacc⟩

/-- Rabin–Scott powerset (subset) determinization of `N` on `Finset Q`. -/
def subsetDFA [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : RS59DFA (Finset Q) α where
  start := Finset.univ.filter (fun q => N.start q = true)
  step := fun S a => Finset.univ.filter (fun q' => ∃ q ∈ S, N.step q a q' = true)
  accept := fun S => decide (∃ q ∈ S, N.accept q = true)

/-- State-set invariant of the powerset construction: `q' ∈ (subsetDFA N).evalFrom S w`
iff `q'` is reachable in `N` from some state `q ∈ S` along `w`. -/
theorem subsetDFA_evalFrom_mem [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) (w : List α) (q' : Q) :
    q' ∈ (subsetDFA N).evalFrom S w ↔ ∃ q ∈ S, N.reaches q w q' := by
  induction w generalizing S with
  | nil =>
      simp only [RS59DFA.evalFrom_nil, reaches_nil]
      constructor
      · intro h; exact ⟨q', h, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact hq
  | cons a w ih =>
      rw [RS59DFA.evalFrom_cons, ih]
      simp only [subsetDFA, Finset.mem_filter, Finset.mem_univ, true_and, reaches_cons]
      constructor
      · rintro ⟨q₁, ⟨q, hq, hstep⟩, hreach⟩
        exact ⟨q, hq, q₁, hstep, hreach⟩
      · rintro ⟨q, hq, q₁, hstep, hreach⟩
        exact ⟨q₁, ⟨q, hq, hstep⟩, hreach⟩

/-- **Rabin–Scott Theorem 11 (Subset Construction):** `subsetDFA N` accepts `w` iff `N` accepts `w`. -/
theorem subsetDFA_accepts [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) :
    (subsetDFA N).accepts w ↔ N.accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval accepts
  simp only [subsetDFA, decide_eq_true_eq]
  constructor
  · rintro ⟨q₁, hmem, hacc⟩
    have hmem' : q₁ ∈ (subsetDFA N).evalFrom (subsetDFA N).start w := hmem
    rw [subsetDFA_evalFrom_mem] at hmem'
    obtain ⟨q₀, h0, hreach⟩ := hmem'
    simp only [subsetDFA, Finset.mem_filter, Finset.mem_univ, true_and] at h0
    exact ⟨q₀, q₁, h0, hreach, hacc⟩
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    refine ⟨q₁, ?_, hacc⟩
    change q₁ ∈ (subsetDFA N).evalFrom (subsetDFA N).start w
    rw [subsetDFA_evalFrom_mem]
    refine ⟨q₀, ?_, hreach⟩
    simp [subsetDFA, h0]

/-- The powerset DFA has exactly `2^|Q|` states. -/
theorem subsetDFA_card [Fintype Q] :
    Fintype.card (Finset Q) = 2 ^ Fintype.card Q :=
  Fintype.card_finset

/-- Reversal NFA of a deterministic automaton `A` (reversing transitions and swapping start/accept). -/
def reverseNFA [DecidableEq Q] (A : RS59DFA Q α) : RS59NFA Q α where
  start := A.accept
  step := fun q a q' => decide (A.step q' a = q)
  accept := fun q => decide (q = A.start)

/-- Reachability in `reverseNFA A` on `w` corresponds to `A.evalFrom` on `w.reverse`. -/
theorem reverseNFA_reaches [DecidableEq Q] (A : RS59DFA Q α) (q : Q) (w : List α) (q' : Q) :
    (reverseNFA A).reaches q w q' ↔ A.evalFrom q' w.reverse = q := by
  induction w generalizing q with
  | nil => simp [eq_comm]
  | cons a w ih =>
      simp only [reaches_cons, reverseNFA, decide_eq_true_eq, List.reverse_cons,
        RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        rw [(ih q₁).mp hreach, hstep]
      · intro h
        exact ⟨A.evalFrom q' w.reverse, h, (ih _).mpr rfl⟩

/-- `reverseNFA A` accepts `w` iff `A` accepts `w.reverse`. -/
theorem reverseNFA_accepts [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    (reverseNFA A).accepts w ↔ A.accepts w.reverse := by
  unfold accepts RS59DFA.accepts RS59DFA.eval
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    have hq1 : q₁ = A.start := by simpa [reverseNFA] using hacc
    subst hq1
    have hq0 : A.evalFrom A.start w.reverse = q₀ := (reverseNFA_reaches A q₀ w A.start).mp hreach
    simpa [reverseNFA, hq0] using h0
  · intro hacc
    exact ⟨A.evalFrom A.start w.reverse, A.start, hacc,
      (reverseNFA_reaches A _ w A.start).mpr rfl, by simp [reverseNFA]⟩

/-- Deterministic reversal automaton `L(A)^R` via `subsetDFA (reverseNFA A)` (Rabin–Scott Theorem 3). -/
def reverseDFA [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α) : RS59DFA (Finset Q) α :=
  subsetDFA (reverseNFA A)

/-- `reverseDFA A` accepts `w` iff `A` accepts `w.reverse`. -/
theorem reverseDFA_accepts [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    (reverseDFA A).accepts w ↔ A.accepts w.reverse :=
  (subsetDFA_accepts (reverseNFA A) w).trans (reverseNFA_accepts A w)

end RS59NFA

/-! ## Section 3: Two-Way Deterministic Finite Automata (`TwoWayDFA`) -/

/-- Head movement direction for a two-way finite automaton. -/
inductive Dir where
  -- Move one tape cell to the left.
  | L
  -- Move one tape cell to the right.
  | R
  deriving DecidableEq, Repr

/-- Symbols appearing on the endmarked tape `⊢ w ⊣` of a two-way finite automaton. -/
inductive TapeSym (α : Type) where
  -- Left endmarker `⊢` at tape cell `0`.
  | leftEnd
  -- Input symbol `a ∈ α` at tape cell `1 ≤ i ≤ |w|`.
  | sym (a : α)
  -- Right endmarker `⊣` at tape cell `|w| + 1`.
  | rightEnd
  deriving DecidableEq, Repr

/-- A two-way deterministic finite automaton reading `⊢ w ⊣` with left/right moves.
Acceptance occurs upon stepping right off the right endmarker `⊣` in an accepting state;
stepping left off `⊢` or looping forever rejects. -/
structure TwoWayDFA (Q α : Type) where
  -- Initial state (entered at tape cell `0`, scanning `⊢`).
  start : Q
  -- Transition function returning the next state and head direction.
  step : Q → TapeSym α → Q × Dir
  -- Acceptance predicate checked when exiting the right end of `⊢ w ⊣`.
  accept : Q → Bool

/-- Outcome of executing a `TwoWayDFA` on a finite tape segment for a bounded number of steps. -/
inductive TapeOutcome (Q : Type) where
  -- Exited off the left boundary of the tape segment in state `q`.
  | exitLeft (q : Q)
  -- Exited off the right boundary of the tape segment in state `q`.
  | exitRight (q : Q)
  -- Still inside the tape segment at state `q` and cell index `pos`.
  | running (q : Q) (pos : ℕ)
  deriving DecidableEq, Repr

/-- Final three-way outcome of running a `TwoWayDFA` on `⊢ w ⊣`. -/
inductive TwoWayOutcome where
  -- Halted by exiting right off `⊣` in an accepting state.
  | accept
  -- Halted either by exiting left off `⊢` or exiting right off `⊣` in a rejecting state.
  | reject
  -- Never halts (enters a configuration cycle inside `⊢ w ⊣`).
  | loop
  deriving DecidableEq, Repr

namespace TwoWayDFA

variable {Q α : Type}

/-- The endmarked prefix tape `⊢ u` (cells `0 .. |u|`). -/
def prefixTape (u : List α) : List (TapeSym α) :=
  .leftEnd :: u.map .sym

/-- The full endmarked input tape `⊢ w ⊣` (cells `0 .. |w| + 1`). -/
def fullTape (w : List α) : List (TapeSym α) :=
  prefixTape w ++ [.rightEnd]

/-- Length of `prefixTape u` is `|u| + 1`. -/
@[simp] theorem prefixTape_length (u : List α) :
    (prefixTape u).length = u.length + 1 := by
  simp [prefixTape]

/-- Appending one input symbol to `u` appends `.sym a` to `prefixTape u`. -/
theorem prefixTape_append_singleton (u : List α) (a : α) :
    prefixTape (u ++ [a]) = prefixTape u ++ [.sym a] := by
  simp [prefixTape]

/-- Length of `fullTape w` is `|w| + 2`. -/
@[simp] theorem fullTape_length (w : List α) :
    (fullTape w).length = w.length + 2 := by
  simp [fullTape, prefixTape]

/-- Single-step execution of `M` on an arbitrary finite tape segment `tape`. -/
def stepTape (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (q : Q) (pos : ℕ) :
    TapeOutcome Q :=
  if h : pos < tape.length then
    match M.step q tape[pos] with
    | (q', .L) => if pos = 0 then .exitLeft q' else .running q' (pos - 1)
    | (q', .R) => if pos + 1 = tape.length then .exitRight q' else .running q' (pos + 1)
  else
    .exitLeft q

/-- Multi-step execution of `M` on `tape` for `t` steps from `(q, pos)`. -/
def runTape (M : TwoWayDFA Q α) (tape : List (TapeSym α)) :
    ℕ → Q → ℕ → TapeOutcome Q
  | 0, q, pos => .running q pos
  | t + 1, q, pos =>
      match M.stepTape tape q pos with
      | .exitLeft q' => .exitLeft q'
      | .exitRight q' => .exitRight q'
      | .running q' pos' => M.runTape tape t q' pos'

/-- Zero steps leaves the machine running at `(q, pos)`. -/
@[simp] theorem runTape_zero (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (q : Q) (pos : ℕ) :
    M.runTape tape 0 q pos = .running q pos := rfl

/-- If `stepTape` remains running at `(q', pos')`, then `pos' < tape.length`. -/
theorem stepTape_running_lt (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    {q q' : Q} {pos pos' : ℕ}
    (h : M.stepTape tape q pos = .running q' pos') :
    pos' < tape.length := by
  unfold stepTape at h
  split at h
  · rename_i hlt
    cases hst : M.step q tape[pos] with
    | mk q₁ d =>
        rw [hst] at h
        cases d <;> simp only at h
        · split at h
          · cases h
          · cases h; omega
        · split at h
          · cases h
          · cases h; omega
  · cases h

/-- If `pos < tape.length` and `runTape` is still running after `t` steps, then the new
head position also satisfies `pos' < tape.length`. -/
theorem runTape_running_lt (M : TwoWayDFA Q α) (tape : List (TapeSym α)) :
    ∀ {t : ℕ} {q q' : Q} {pos pos' : ℕ},
      pos < tape.length → M.runTape tape t q pos = .running q' pos' → pos' < tape.length
  | 0, _, _, _, _, hpos, h => by cases h; exact hpos
  | t + 1, q, q', pos, pos', _, h => by
      simp only [runTape] at h
      cases hst : M.stepTape tape q pos with
      | exitLeft q₁ => rw [hst] at h; cases h
      | exitRight q₁ => rw [hst] at h; cases h
      | running q₁ pos₁ =>
          rw [hst] at h
          exact M.runTape_running_lt tape (M.stepTape_running_lt tape hst) h

/-- Semigroup composition law for `runTape`: running `t₁ + t₂` steps runs `t₁` steps and
continues for `t₂` steps whenever the first segment remains inside `tape`. -/
theorem runTape_add (M : TwoWayDFA Q α) (tape : List (TapeSym α)) :
    ∀ (t₁ t₂ : ℕ) (q : Q) (pos : ℕ),
      M.runTape tape (t₁ + t₂) q pos =
        match M.runTape tape t₁ q pos with
        | .exitLeft q' => .exitLeft q'
        | .exitRight q' => .exitRight q'
        | .running q' pos' => M.runTape tape t₂ q' pos'
  | 0, t₂, q, pos => by simp [runTape]
  | t₁ + 1, t₂, q, pos => by
      rw [Nat.succ_add]
      simp only [runTape]
      cases hst : M.stepTape tape q pos with
      | exitLeft q' => rfl
      | exitRight q' => rfl
      | running q' pos' => exact M.runTape_add tape t₁ t₂ q' pos'

/-- Exiting left is permanent for all later step counts `t' ≥ t`. -/
theorem runTape_exitLeft_mono (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    {t t' : ℕ} {q qf : Q} {pos : ℕ} (hle : t ≤ t')
    (h : M.runTape tape t q pos = .exitLeft qf) :
    M.runTape tape t' q pos = .exitLeft qf := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [M.runTape_add tape t d q pos, h]

/-- Exiting right is permanent for all later step counts `t' ≥ t`. -/
theorem runTape_exitRight_mono (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    {t t' : ℕ} {q qf : Q} {pos : ℕ} (hle : t ≤ t')
    (h : M.runTape tape t q pos = .exitRight qf) :
    M.runTape tape t' q pos = .exitRight qf := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [M.runTape_add tape t d q pos, h]

/-- If `runTape` is still running at step `t`, it was also running at every earlier step `s ≤ t`. -/
theorem runTape_running_of_le (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    {s t : ℕ} {q q' : Q} {pos pos' : ℕ} (hle : s ≤ t)
    (h : M.runTape tape t q pos = .running q' pos') :
    ∃ qs poss, M.runTape tape s q pos = .running qs poss := by
  cases hs : M.runTape tape s q pos with
  | exitLeft ql =>
      have := M.runTape_exitLeft_mono tape hle hs
      rw [this] at h; cases h
  | exitRight qr =>
      have := M.runTape_exitRight_mono tape hle hs
      rw [this] at h; cases h
  | running qs poss => exact ⟨qs, poss, rfl⟩

/-- Repeating a periodic configuration `k` times stays at the same configuration. -/
private theorem runTape_cycle_iter (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    {p : ℕ} {q : Q} {pos : ℕ} (hcyc : M.runTape tape p q pos = .running q pos) :
    ∀ k : ℕ, M.runTape tape (k * p) q pos = .running q pos
  | 0 => by simp
  | k + 1 => by
      rw [Nat.succ_mul, M.runTape_add tape (k * p) p q pos,
        M.runTape_cycle_iter tape hcyc k]
      exact hcyc

/-- **Bounded-Configuration Cycle Detection on any tape:** if `M` has not exited `tape` after
`tape.length * |Q|` steps from `(q, pos)` (`pos < tape.length`), then it has repeated a
configuration `(qᵢ, posᵢ)` and remains running for every step count `t : ℕ`. -/
theorem runTape_loops_of_running_ceiling [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) {q q_end : Q} {pos pos_end : ℕ}
    (hpos : pos < tape.length)
    (hrun : M.runTape tape (tape.length * Fintype.card Q) q pos = .running q_end pos_end) :
    ∀ t : ℕ, ∃ qt post, M.runTape tape t q pos = .running qt post := by
  classical
  set N := tape.length * Fintype.card Q
  have hstep : ∀ i : Fin (N + 1),
      ∃ c : Q × Fin tape.length, M.runTape tape i.val q pos = .running c.1 c.2.val := by
    intro i
    have hle : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    obtain ⟨qi, pi, hri⟩ := M.runTape_running_of_le tape hle hrun
    exact ⟨(qi, ⟨pi, M.runTape_running_lt tape hpos hri⟩), hri⟩
  choose f hf using hstep
  have hcard : Fintype.card (Q × Fin tape.length) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact Nat.lt_succ_self N
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ (a b : Fin (N + 1)), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, hgt, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  set p := b.val - a.val
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hab
  have hb_eq : a.val + p = b.val := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have hcyc : M.runTape tape p (f a).1 (f a).2.val = .running (f a).1 (f a).2.val := by
    have h1 := hf b
    rw [← hb_eq, M.runTape_add tape a.val p q pos, hf a] at h1
    simpa [hfab] using h1
  intro t
  have hbig : M.runTape tape (a.val + (t + 1) * p) q pos = .running (f a).1 (f a).2.val := by
    rw [M.runTape_add tape a.val ((t + 1) * p) q pos, hf a]
    exact M.runTape_cycle_iter tape hcyc (t + 1)
  have htle : t ≤ a.val + (t + 1) * p := by
    have h1 : t + 1 ≤ (t + 1) * p := Nat.le_mul_of_pos_right (t + 1) hp_pos
    omega
  exact M.runTape_running_of_le tape htle hbig

/-- Any exit from `tape` occurs within `tape.length * |Q|` steps. -/
theorem runTape_exitRight_iff_ceiling [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) {q qf : Q} {pos : ℕ}
    (hpos : pos < tape.length) :
    (∃ t, M.runTape tape t q pos = .exitRight qf) ↔
      M.runTape tape (tape.length * Fintype.card Q) q pos = .exitRight qf := by
  constructor
  · rintro ⟨t, ht⟩
    cases hc : M.runTape tape (tape.length * Fintype.card Q) q pos with
    | exitRight qr =>
        have hboth : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitRight qf :=
          M.runTape_exitRight_mono tape (le_max_left _ _) ht
        have hboth' : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitRight qr :=
          M.runTape_exitRight_mono tape (le_max_right _ _) hc
        rw [hboth] at hboth'; cases hboth'; rfl
    | exitLeft ql =>
        have hboth : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitRight qf :=
          M.runTape_exitRight_mono tape (le_max_left _ _) ht
        have hboth' : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitLeft ql :=
          M.runTape_exitLeft_mono tape (le_max_right _ _) hc
        rw [hboth] at hboth'; cases hboth'
    | running q_end pos_end =>
        obtain ⟨qt, post, hqt⟩ := M.runTape_loops_of_running_ceiling tape hpos hc t
        rw [ht] at hqt; cases hqt
  · intro h; exact ⟨tape.length * Fintype.card Q, h⟩

/-- Any left exit from `tape` occurs within `tape.length * |Q|` steps. -/
theorem runTape_exitLeft_iff_ceiling [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) {q qf : Q} {pos : ℕ}
    (hpos : pos < tape.length) :
    (∃ t, M.runTape tape t q pos = .exitLeft qf) ↔
      M.runTape tape (tape.length * Fintype.card Q) q pos = .exitLeft qf := by
  constructor
  · rintro ⟨t, ht⟩
    cases hc : M.runTape tape (tape.length * Fintype.card Q) q pos with
    | exitLeft ql =>
        have hboth : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitLeft qf :=
          M.runTape_exitLeft_mono tape (le_max_left _ _) ht
        have hboth' : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitLeft ql :=
          M.runTape_exitLeft_mono tape (le_max_right _ _) hc
        rw [hboth] at hboth'; cases hboth'; rfl
    | exitRight qr =>
        have hboth : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitLeft qf :=
          M.runTape_exitLeft_mono tape (le_max_left _ _) ht
        have hboth' : M.runTape tape (max t (tape.length * Fintype.card Q)) q pos = .exitRight qr :=
          M.runTape_exitRight_mono tape (le_max_right _ _) hc
        rw [hboth] at hboth'; cases hboth'
    | running q_end pos_end =>
        obtain ⟨qt, post, hqt⟩ := M.runTape_loops_of_running_ceiling tape hpos hc t
        rw [ht] at hqt; cases hqt
  · intro h; exact ⟨tape.length * Fintype.card Q, h⟩

/-- Exact configuration ceiling `(|w| + 2) · |Q|` for a `TwoWayDFA` on `⊢ w ⊣`. -/
def stepCeiling (Q : Type) [Fintype Q] (w : List α) : ℕ :=
  (w.length + 2) * Fintype.card Q

/-- `M` halts on `w` iff it eventually exits `⊢ w ⊣` (left or right). -/
def halts (M : TwoWayDFA Q α) (w : List α) : Prop :=
  ∃ t, match M.runTape (fullTape w) t M.start 0 with
    | .exitLeft _ => True
    | .exitRight _ => True
    | .running _ _ => False

/-- `M` accepts `w` iff it exits right off `⊣` in an accepting state. -/
def accepts (M : TwoWayDFA Q α) (w : List α) : Prop :=
  ∃ t qf, M.runTape (fullTape w) t M.start 0 = .exitRight qf ∧ M.accept qf = true

/-- `M` explicitly halts and rejects `w` (exiting left off `⊢`, or right off `⊣` in a
non-accepting state). -/
def rejects (M : TwoWayDFA Q α) (w : List α) : Prop :=
  (∃ t qf, M.runTape (fullTape w) t M.start 0 = .exitLeft qf) ∨
  (∃ t qf, M.runTape (fullTape w) t M.start 0 = .exitRight qf ∧ M.accept qf = false)

/-- `M` loops forever on `w` iff it never halts. -/
def loops (M : TwoWayDFA Q α) (w : List α) : Prop :=
  ¬ M.halts w

/-- Executable bounded simulator running `M` on `⊢ w ⊣` for `(|w| + 2) · |Q|` steps. -/
def runBounded [Fintype Q] (M : TwoWayDFA Q α) (w : List α) : TwoWayOutcome :=
  match M.runTape (fullTape w) (stepCeiling Q w) M.start 0 with
  | .exitLeft _ => .reject
  | .exitRight qf => if M.accept qf then .accept else .reject
  | .running _ _ => .loop

/-- `M.accepts w` holds iff `M.runBounded w = .accept`. -/
theorem accepts_iff_runBounded [Fintype Q] (M : TwoWayDFA Q α) (w : List α) :
    M.accepts w ↔ M.runBounded w = .accept := by
  have h0 : 0 < (fullTape w).length := by simp
  have hceil : (fullTape w).length * Fintype.card Q = stepCeiling Q w := by
    simp [stepCeiling]
  unfold accepts runBounded
  constructor
  · rintro ⟨t, qf, ht, hacc⟩
    have h1 := (M.runTape_exitRight_iff_ceiling (fullTape w) h0).mp ⟨t, ht⟩
    rw [hceil] at h1
    simp [h1, hacc]
  · intro h
    cases hc : M.runTape (fullTape w) (stepCeiling Q w) M.start 0 with
    | exitLeft _ => simp [hc] at h
    | running _ _ => simp [hc] at h
    | exitRight qf =>
        simp [hc] at h
        exact ⟨stepCeiling Q w, qf, hc, h⟩

/-- `M.rejects w` holds iff `M.runBounded w = .reject`. -/
theorem rejects_iff_runBounded [Fintype Q] (M : TwoWayDFA Q α) (w : List α) :
    M.rejects w ↔ M.runBounded w = .reject := by
  have h0 : 0 < (fullTape w).length := by simp
  have hceil : (fullTape w).length * Fintype.card Q = stepCeiling Q w := by
    simp [stepCeiling]
  unfold rejects runBounded
  constructor
  · rintro (⟨t, qf, ht⟩ | ⟨t, qf, ht, hrej⟩)
    · have h1 := (M.runTape_exitLeft_iff_ceiling (fullTape w) h0).mp ⟨t, ht⟩
      rw [hceil] at h1; simp [h1]
    · have h1 := (M.runTape_exitRight_iff_ceiling (fullTape w) h0).mp ⟨t, ht⟩
      rw [hceil] at h1; simp [h1, hrej]
  · intro h
    cases hc : M.runTape (fullTape w) (stepCeiling Q w) M.start 0 with
    | exitLeft qf => exact Or.inl ⟨stepCeiling Q w, qf, hc⟩
    | running _ _ => simp [hc] at h
    | exitRight qf =>
        simp only [hc] at h
        cases hacc : M.accept qf
        · exact Or.inr ⟨stepCeiling Q w, qf, hc, hacc⟩
        · simp [hacc] at h

/-- `M.halts w` holds iff `M.runBounded w ≠ .loop`. -/
theorem halts_iff_runBounded [Fintype Q] (M : TwoWayDFA Q α) (w : List α) :
    M.halts w ↔ M.runBounded w ≠ .loop := by
  have h0 : 0 < (fullTape w).length := by simp
  have hceil : (fullTape w).length * Fintype.card Q = stepCeiling Q w := by
    simp [stepCeiling]
  unfold halts runBounded
  constructor
  · rintro ⟨t, ht⟩
    cases hrt : M.runTape (fullTape w) t M.start 0 with
    | running _ _ => simp [hrt] at ht
    | exitLeft qf =>
        have h1 := (M.runTape_exitLeft_iff_ceiling (fullTape w) h0).mp ⟨t, hrt⟩
        rw [hceil] at h1; simp [h1]
    | exitRight qf =>
        have h1 := (M.runTape_exitRight_iff_ceiling (fullTape w) h0).mp ⟨t, hrt⟩
        rw [hceil] at h1
        cases hacc : M.accept qf <;> simp [h1, hacc]
  · intro hne
    cases hc : M.runTape (fullTape w) (stepCeiling Q w) M.start 0 with
    | running _ _ => simp [hc] at hne
    | exitLeft qf => exact ⟨stepCeiling Q w, by simp [hc]⟩
    | exitRight qf => exact ⟨stepCeiling Q w, by simp [hc]⟩

/-- `M.loops w` holds iff `M.runBounded w = .loop`. -/
theorem loops_iff_runBounded [Fintype Q] (M : TwoWayDFA Q α) (w : List α) :
    M.loops w ↔ M.runBounded w = .loop := by
  unfold loops
  rw [M.halts_iff_runBounded w, not_not]

/-- Halting is decidable for every finite-state `TwoWayDFA`. -/
instance decidableHalts [Fintype Q] (M : TwoWayDFA Q α) : DecidablePred M.halts :=
  fun w => decidable_of_iff (M.runBounded w ≠ .loop) (M.halts_iff_runBounded w).symm

/-- Acceptance is decidable for every finite-state `TwoWayDFA`. -/
instance decidableAccepts [Fintype Q] (M : TwoWayDFA Q α) : DecidablePred M.accepts :=
  fun w => decidable_of_iff (M.runBounded w = .accept) (M.accepts_iff_runBounded w).symm

/-- Looping is decidable for every finite-state `TwoWayDFA`. -/
instance decidableLoops [Fintype Q] (M : TwoWayDFA Q α) : DecidablePred M.loops :=
  fun w => decidable_of_iff (M.runBounded w = .loop) (M.loops_iff_runBounded w).symm

/-- Exhaustive, mutually exclusive trichotomy: every `TwoWayDFA` run either accepts, halts and
rejects, or loops forever. -/
theorem outcome_trichotomy [Fintype Q] (M : TwoWayDFA Q α) (w : List α) :
    (M.accepts w ∨ M.rejects w ∨ M.loops w) ∧
      ¬ (M.accepts w ∧ M.rejects w) ∧
      ¬ (M.accepts w ∧ M.loops w) ∧
      ¬ (M.rejects w ∧ M.loops w) := by
  rw [M.accepts_iff_runBounded, M.rejects_iff_runBounded, M.loops_iff_runBounded]
  cases M.runBounded w <;> simp

/-- Direct embedding of a one-way `RS59DFA` into a `TwoWayDFA` with the exact same state set. -/
def dfaToTwoWayDFA (A : RS59DFA Q α) : TwoWayDFA Q α where
  start := A.start
  step := fun q s =>
    match s with
    | .leftEnd => (q, .R)
    | .sym a => (A.step q a, .R)
    | .rightEnd => (q, .R)
  accept := A.accept

private theorem dfaToTwoWayDFA_run_suffix (A : RS59DFA Q α)
    (pref : List (TapeSym α)) (q : Q) (v : List α) :
    (dfaToTwoWayDFA A).runTape (pref ++ v.map .sym ++ [.rightEnd])
      (v.length + 1) q pref.length = .exitRight (A.evalFrom q v) := by
  induction v generalizing pref q with
  | nil =>
      simp only [List.map_nil, List.append_nil, List.length_nil,
        RS59DFA.evalFrom_nil, runTape, stepTape]
      simp [dfaToTwoWayDFA]
  | cons a v ih =>
      have hstep : (dfaToTwoWayDFA A).stepTape
          (pref ++ (a :: v).map TapeSym.sym ++ [TapeSym.rightEnd]) q pref.length =
          .running (A.step q a) (pref.length + 1) := by
        unfold stepTape
        simp [dfaToTwoWayDFA]
      have hrew : pref ++ (a :: v).map TapeSym.sym ++ [TapeSym.rightEnd] =
          (pref ++ [TapeSym.sym a]) ++ v.map TapeSym.sym ++ [TapeSym.rightEnd] := by
        simp [List.append_assoc]
      change (dfaToTwoWayDFA A).runTape
          (pref ++ (a :: v).map TapeSym.sym ++ [TapeSym.rightEnd]) ((v.length + 1) + 1)
          q pref.length = _
      simp only [runTape, hstep]
      rw [hrew]
      have hlen : (pref ++ [TapeSym.sym a]).length = pref.length + 1 := by simp
      rw [← hlen]
      exact ih (pref ++ [TapeSym.sym a]) (A.step q a)

/-- `dfaToTwoWayDFA A` always exits right off `⊢ w ⊣` in `|w| + 2` steps in state `A.eval w`. -/
theorem dfaToTwoWayDFA_run_exact (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoWayDFA A).runTape (fullTape w) (w.length + 2) A.start 0 = .exitRight (A.eval w) := by
  have h0 : 0 < (fullTape w).length := by simp
  have hget : (fullTape w)[0]'h0 = .leftEnd := by simp [fullTape, prefixTape]
  have hstep0 : (dfaToTwoWayDFA A).stepTape (fullTape w) A.start 0 = .running A.start 1 := by
    unfold stepTape
    simp [hget, dfaToTwoWayDFA]
  have hrew : fullTape w = [.leftEnd] ++ w.map .sym ++ [.rightEnd] := by
    simp [fullTape, prefixTape]
  change (dfaToTwoWayDFA A).runTape (fullTape w) ((w.length + 1) + 1) A.start 0 = _
  simp only [runTape, hstep0]
  rw [hrew]
  exact dfaToTwoWayDFA_run_suffix A [.leftEnd] A.start w

/-- `dfaToTwoWayDFA A` accepts `w` iff `A` accepts `w`. -/
theorem dfaToTwoWayDFA_accepts (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoWayDFA A).accepts w ↔ A.accepts w := by
  have hrun : (dfaToTwoWayDFA A).runTape (fullTape w) (w.length + 2)
      (dfaToTwoWayDFA A).start 0 = .exitRight (A.eval w) :=
    dfaToTwoWayDFA_run_exact A w
  constructor
  · rintro ⟨t, qf, ht, hacc⟩
    have h1 := (dfaToTwoWayDFA A).runTape_exitRight_mono (fullTape w)
      (le_max_left t (w.length + 2)) ht
    have h2 := (dfaToTwoWayDFA A).runTape_exitRight_mono (fullTape w)
      (le_max_right t (w.length + 2)) hrun
    rw [h1] at h2; cases h2
    exact hacc
  · intro hacc
    exact ⟨w.length + 2, A.eval w, hrun, hacc⟩

/-- `dfaToTwoWayDFA A` halts on every input `w`. -/
theorem dfaToTwoWayDFA_halts (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoWayDFA A).halts w := by
  have hrun : (dfaToTwoWayDFA A).runTape (fullTape w) (w.length + 2)
      (dfaToTwoWayDFA A).start 0 = .exitRight (A.eval w) :=
    dfaToTwoWayDFA_run_exact A w
  exact ⟨w.length + 2, by simp [hrun]⟩

end TwoWayDFA

/-! ## Section 4: Two-Head Deterministic Finite Automata (`TwoHeadDFA`) -/

/-- Transition action of a two-head one-way deterministic finite automaton reading `w ⊣`. -/
inductive TwoHeadAction (Q : Type) where
  -- Halt and accept the input word.
  | accept
  -- Halt and reject the input word.
  | reject
  -- Transition to `q'`, advancing head 1 iff `adv₁` and head 2 iff `adv₂` (capped at `|w|`).
  | move (q' : Q) (adv₁ adv₂ : Bool)
  deriving DecidableEq, Repr

/-- A two-head one-way deterministic finite automaton scanning `w ⊣` with two independent
read-only heads starting at position `0` (`none` denotes the right endmarker `⊣`). -/
structure TwoHeadDFA (Q α : Type) where
  -- Initial control state.
  start : Q
  -- Deterministic step function inspecting the symbols under head 1 and head 2.
  step : Q → Option α → Option α → TwoHeadAction Q

/-- Outcome of executing a `TwoHeadDFA` for a bounded number of steps. -/
inductive TwoHeadOutcome (Q : Type) where
  -- Halted and accepted.
  | accept
  -- Halted and rejected.
  | reject
  -- Still running at state `q` and head positions `(p₁, p₂)`.
  | running (q : Q) (p₁ p₂ : ℕ)
  deriving DecidableEq, Repr

namespace TwoHeadDFA

variable {Q α : Type}

/-- Advances a head position `p` by one cell if `adv = true`, capped at `n` (`⊣`). -/
def advancePos (n p : ℕ) (adv : Bool) : ℕ :=
  if adv then min (p + 1) n else p

/-- Single-step execution of `M` on `w` from `(q, p₁, p₂)`. -/
def stepTwoHead (M : TwoHeadDFA Q α) (w : List α) (q : Q) (p₁ p₂ : ℕ) : TwoHeadOutcome Q :=
  match M.step q w[p₁]? w[p₂]? with
  | .accept => .accept
  | .reject => .reject
  | .move q' adv₁ adv₂ =>
      .running q' (advancePos w.length p₁ adv₁) (advancePos w.length p₂ adv₂)

/-- Multi-step execution of `M` on `w` for `t` steps from `(q, p₁, p₂)`. -/
def runTwoHead (M : TwoHeadDFA Q α) (w : List α) : ℕ → Q → ℕ → ℕ → TwoHeadOutcome Q
  | 0, q, p₁, p₂ => .running q p₁ p₂
  | t + 1, q, p₁, p₂ =>
      match M.stepTwoHead w q p₁ p₂ with
      | .accept => .accept
      | .reject => .reject
      | .running q' p₁' p₂' => M.runTwoHead w t q' p₁' p₂'

/-- `M` accepts `w` iff some finite run reaches `.accept`. -/
def accepts (M : TwoHeadDFA Q α) (w : List α) : Prop :=
  ∃ t, M.runTwoHead w t M.start 0 0 = .accept

/-- `M` halts on `w` iff some finite run reaches `.accept` or `.reject`. -/
def halts (M : TwoHeadDFA Q α) (w : List α) : Prop :=
  ∃ t, M.runTwoHead w t M.start 0 0 = .accept ∨ M.runTwoHead w t M.start 0 0 = .reject

/-- Advancing a position `p ≤ n` keeps it `≤ n`. -/
theorem advancePos_le {n p : ℕ} (hp : p ≤ n) (adv : Bool) :
    advancePos n p adv ≤ n := by
  cases adv <;> simp [advancePos, hp]

/-- Semigroup composition law for `runTwoHead`. -/
theorem runTwoHead_add (M : TwoHeadDFA Q α) (w : List α) :
    ∀ (t₁ t₂ : ℕ) (q : Q) (p₁ p₂ : ℕ),
      M.runTwoHead w (t₁ + t₂) q p₁ p₂ =
        match M.runTwoHead w t₁ q p₁ p₂ with
        | .accept => .accept
        | .reject => .reject
        | .running q' p₁' p₂' => M.runTwoHead w t₂ q' p₁' p₂'
  | 0, t₂, q, p₁, p₂ => by simp [runTwoHead]
  | t₁ + 1, t₂, q, p₁, p₂ => by
      rw [Nat.succ_add]
      simp only [runTwoHead]
      cases M.stepTwoHead w q p₁ p₂ with
      | accept => rfl
      | reject => rfl
      | running q' p₁' p₂' => exact M.runTwoHead_add w t₁ t₂ q' p₁' p₂'

/-- Acceptance in `runTwoHead` is permanent for all `t' ≥ t`. -/
theorem runTwoHead_accept_mono (M : TwoHeadDFA Q α) (w : List α)
    {t t' : ℕ} {q : Q} {p₁ p₂ : ℕ} (hle : t ≤ t')
    (h : M.runTwoHead w t q p₁ p₂ = .accept) :
    M.runTwoHead w t' q p₁ p₂ = .accept := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [M.runTwoHead_add w t d q p₁ p₂, h]

/-- Rejection in `runTwoHead` is permanent for all `t' ≥ t`. -/
theorem runTwoHead_reject_mono (M : TwoHeadDFA Q α) (w : List α)
    {t t' : ℕ} {q : Q} {p₁ p₂ : ℕ} (hle : t ≤ t')
    (h : M.runTwoHead w t q p₁ p₂ = .reject) :
    M.runTwoHead w t' q p₁ p₂ = .reject := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [M.runTwoHead_add w t d q p₁ p₂, h]

private theorem runTwoHead_running_le (M : TwoHeadDFA Q α) (w : List α) :
    ∀ {t : ℕ} {q q' : Q} {p₁ p₂ p₁' p₂' : ℕ},
      p₁ ≤ w.length → p₂ ≤ w.length →
      M.runTwoHead w t q p₁ p₂ = .running q' p₁' p₂' →
      p₁' ≤ w.length ∧ p₂' ≤ w.length
  | 0, _, _, _, _, _, _, h1, h2, h => by cases h; exact ⟨h1, h2⟩
  | t + 1, q, q', p₁, p₂, p₁', p₂', h1, h2, h => by
      simp only [runTwoHead] at h
      cases hst : M.stepTwoHead w q p₁ p₂ with
      | accept => rw [hst] at h; cases h
      | reject => rw [hst] at h; cases h
      | running q₁ r₁ r₂ =>
          rw [hst] at h
          unfold stepTwoHead at hst
          cases hm : M.step q w[p₁]? w[p₂]? with
          | accept => rw [hm] at hst; cases hst
          | reject => rw [hm] at hst; cases hst
          | move _ adv₁ adv₂ =>
              rw [hm] at hst; cases hst
              exact M.runTwoHead_running_le w
                (advancePos_le h1 adv₁) (advancePos_le h2 adv₂) h

private theorem runTwoHead_running_of_le (M : TwoHeadDFA Q α) (w : List α)
    {s t : ℕ} {q q' : Q} {p₁ p₂ p₁' p₂' : ℕ} (hle : s ≤ t)
    (h : M.runTwoHead w t q p₁ p₂ = .running q' p₁' p₂') :
    ∃ qs r₁ r₂, M.runTwoHead w s q p₁ p₂ = .running qs r₁ r₂ := by
  cases hs : M.runTwoHead w s q p₁ p₂ with
  | accept => have := M.runTwoHead_accept_mono w hle hs; rw [this] at h; cases h
  | reject => have := M.runTwoHead_reject_mono w hle hs; rw [this] at h; cases h
  | running qs r₁ r₂ => exact ⟨qs, r₁, r₂, rfl⟩

private theorem runTwoHead_cycle_iter (M : TwoHeadDFA Q α) (w : List α)
    {p : ℕ} {q : Q} {p₁ p₂ : ℕ}
    (hcyc : M.runTwoHead w p q p₁ p₂ = .running q p₁ p₂) :
    ∀ k : ℕ, M.runTwoHead w (k * p) q p₁ p₂ = .running q p₁ p₂
  | 0 => by simp [Nat.zero_mul, runTwoHead]
  | k + 1 => by
      rw [Nat.succ_mul, M.runTwoHead_add w (k * p) p q p₁ p₂,
        M.runTwoHead_cycle_iter w hcyc k]
      exact hcyc

/-- Configuration ceiling `(w.length + 1)² · |Q|` for a `TwoHeadDFA` on `w ⊣`. -/
def stepCeiling (Q : Type) [Fintype Q] (w : List α) : ℕ :=
  (w.length + 1) * (w.length + 1) * Fintype.card Q

/-- **Bounded-Configuration Cycle Detection for `TwoHeadDFA`:** acceptance holds iff it occurs
within `(|w| + 1)² · |Q|` steps. -/
theorem accepts_iff_bounded [Fintype Q] (M : TwoHeadDFA Q α) (w : List α) :
    M.accepts w ↔ M.runTwoHead w (stepCeiling Q w) M.start 0 0 = .accept := by
  classical
  set N := stepCeiling Q w
  constructor
  · rintro ⟨t, ht⟩
    cases hc : M.runTwoHead w N M.start 0 0 with
    | accept => rfl
    | reject =>
        have h1 := M.runTwoHead_accept_mono w (le_max_left t N) ht
        have h2 := M.runTwoHead_reject_mono w (le_max_right t N) hc
        rw [h1] at h2; cases h2
    | running q_end r₁ r₂ =>
        have hstep : ∀ i : Fin (N + 1),
            ∃ c : Q × Fin (w.length + 1) × Fin (w.length + 1),
              M.runTwoHead w i.val M.start 0 0 = .running c.1 c.2.1.val c.2.2.val := by
          intro i
          obtain ⟨qi, a₁, a₂, hri⟩ :=
            M.runTwoHead_running_of_le w (Nat.le_of_lt_succ i.isLt) hc
          obtain ⟨ha₁, ha₂⟩ := M.runTwoHead_running_le w (Nat.zero_le _) (Nat.zero_le _) hri
          exact ⟨(qi, ⟨a₁, Nat.lt_succ_of_le ha₁⟩, ⟨a₂, Nat.lt_succ_of_le ha₂⟩), hri⟩
        choose f hf using hstep
        have hcard :
            Fintype.card (Q × Fin (w.length + 1) × Fin (w.length + 1)) <
              Fintype.card (Fin (N + 1)) := by
          simp only [Fintype.card_prod, Fintype.card_fin, N, stepCeiling]
          have hmul : Fintype.card Q * ((w.length + 1) * (w.length + 1)) =
              (w.length + 1) * (w.length + 1) * Fintype.card Q := by
            rw [Nat.mul_comm]
          omega
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hpair : ∃ (a b : Fin (N + 1)), a.val < b.val ∧ f a = f b := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact ⟨i, j, hlt, hfeq⟩
          · exact ⟨j, i, hgt, hfeq.symm⟩
        obtain ⟨a, b, hab, hfab⟩ := hpair
        set p := b.val - a.val
        have hp_pos : 0 < p := Nat.sub_pos_of_lt hab
        have hb_eq : a.val + p = b.val := Nat.add_sub_of_le (Nat.le_of_lt hab)
        have hcyc :
            M.runTwoHead w p (f a).1 (f a).2.1.val (f a).2.2.val =
              .running (f a).1 (f a).2.1.val (f a).2.2.val := by
          have h1 := hf b
          rw [← hb_eq, M.runTwoHead_add w a.val p M.start 0 0, hf a] at h1
          simpa [hfab] using h1
        have hbig :
            M.runTwoHead w (a.val + (t + 1) * p) M.start 0 0 =
              .running (f a).1 (f a).2.1.val (f a).2.2.val := by
          rw [M.runTwoHead_add w a.val ((t + 1) * p) M.start 0 0, hf a]
          exact M.runTwoHead_cycle_iter w hcyc (t + 1)
        have htle : t ≤ a.val + (t + 1) * p := by
          have h1 : t + 1 ≤ (t + 1) * p := Nat.le_mul_of_pos_right (t + 1) hp_pos
          omega
        obtain ⟨qt, _, _, hqt⟩ := M.runTwoHead_running_of_le w htle hbig
        rw [ht] at hqt; cases hqt
  · intro h; exact ⟨N, h⟩

/-- Boolean predicate testing whether a `TwoHeadOutcome` is `.accept`. -/
def isAcceptOutcome {Q : Type} : TwoHeadOutcome Q → Bool
  | .accept => true
  | _ => false

/-- Acceptance is decidable for every finite-state `TwoHeadDFA`. -/
instance decidableAccepts [Fintype Q] (M : TwoHeadDFA Q α) : DecidablePred M.accepts :=
  fun w => decidable_of_iff
    (isAcceptOutcome (M.runTwoHead w (stepCeiling Q w) M.start 0 0) = true)
    (by
      rw [M.accepts_iff_bounded w]
      cases M.runTwoHead w (stepCeiling Q w) M.start 0 0 <;> simp [isAcceptOutcome])

/-- Direct embedding of any one-way `RS59DFA` into a `TwoHeadDFA` (using only head 1). -/
def dfaToTwoHeadDFA (A : RS59DFA Q α) : TwoHeadDFA Q α where
  start := A.start
  step := fun q s₁ _ =>
    match s₁ with
    | some a => .move (A.step q a) true false
    | none => if A.accept q then .accept else .reject

private theorem dfaToTwoHeadDFA_run_suffix (A : RS59DFA Q α)
    (u v : List α) (q : Q) :
    (dfaToTwoHeadDFA A).runTwoHead (u ++ v) (v.length + 1) q u.length 0 =
      if A.accept (A.evalFrom q v) then .accept else .reject := by
  induction v generalizing u q with
  | nil =>
      simp only [List.append_nil, List.length_nil, RS59DFA.evalFrom_nil,
        runTwoHead, stepTwoHead, dfaToTwoHeadDFA, List.getElem?_eq_none (le_refl _)]
      by_cases hacc : A.accept q = true <;> simp [hacc]
  | cons a v ih =>
      have hstep : (dfaToTwoHeadDFA A).stepTwoHead (u ++ a :: v) q u.length 0 =
          .running (A.step q a) (u.length + 1) 0 := by
        simp [stepTwoHead, dfaToTwoHeadDFA, advancePos]
      have hrew : u ++ a :: v = (u ++ [a]) ++ v := by simp [List.append_assoc]
      change (dfaToTwoHeadDFA A).runTwoHead (u ++ a :: v) ((v.length + 1) + 1) q u.length 0 = _
      simp only [runTwoHead, hstep, RS59DFA.evalFrom_cons]
      rw [hrew]
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      rw [← hlen]
      exact ih (u ++ [a]) (A.step q a)

/-- `dfaToTwoHeadDFA A` accepts `w` iff `A` accepts `w`. -/
theorem dfaToTwoHeadDFA_accepts (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoHeadDFA A).accepts w ↔ A.accepts w := by
  have hrun : (dfaToTwoHeadDFA A).runTwoHead w (w.length + 1) (dfaToTwoHeadDFA A).start 0 0 =
      if A.accept (A.eval w) then .accept else .reject :=
    dfaToTwoHeadDFA_run_suffix A [] w A.start
  constructor
  · rintro ⟨t, ht⟩
    have h1 := (dfaToTwoHeadDFA A).runTwoHead_accept_mono w (le_max_left t (w.length + 1)) ht
    cases hacc : A.accept (A.eval w) with
    | true => exact hacc
    | false =>
        rw [hacc] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        have h2 := (dfaToTwoHeadDFA A).runTwoHead_reject_mono w
          (le_max_right t (w.length + 1)) hrun
        rw [h1] at h2; cases h2
  · intro hacc
    refine ⟨w.length + 1, ?_⟩
    rw [hrun, hacc]; rfl

end TwoHeadDFA

end PNP.RS59FiniteAutomataCore
