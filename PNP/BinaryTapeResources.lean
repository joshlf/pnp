import PNP.BinaryMachine
import PNP.OracleCircuit

/-!
Explicit finite tape-span accounting and a concrete unary scanner for `BinaryMachine`.

This module defines `span`, the total number of cells stored in a finite `TapeData`
zipper (left list, head cell, and right list, including retained blanks), and proves
that each transition increases `span` by at most one. It then exhibits
`unaryScanProgram`, a concrete two-state finite-table machine that scans a unary
field (`OracleCircuit.unary n`) across its trailing zero delimiter in exactly `n + 1`
physical right moves. Neither construction asserts a universal simulator or an
interpreter runtime bound.
-/
namespace PNP.BinaryTapeResources
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

/-- Explicit finite tape footprint: left list length, the head cell, and right
list length, including any retained blank cells. -/
def span (t : TapeData) : Nat := t.1.length + 1 + t.2.2.length

/-- Moving left grows `span` by at most `1` (by `1` when the left list is empty,
and by `0` otherwise). -/
theorem span_left (t : TapeData) : span (left t) ≤ span t + 1 := by
  obtain ⟨l, a, r⟩ := t
  cases l <;> simp [span, left] <;> omega

/-- Moving right grows `span` by at most `1` (by `1` when the right list is
empty, and by `0` otherwise). -/
theorem span_right (t : TapeData) : span (right t) ≤ span t + 1 := by
  obtain ⟨l, a, r⟩ := t
  cases r <;> simp [span, right]
  omega

/-- Writing a symbol under the head preserves `span` identically. -/
@[simp] theorem span_write (a : Symbol) (t : TapeData) : span (write a t) = span t := rfl

/-- Any valid tape `action` increases `span` by at most `1`. -/
theorem span_action (op : Nat) (t u : TapeData) (h : action op t = some u) :
    span u ≤ span t + 1 := by
  unfold action at h
  split at h
  next => cases Option.some.inj h; exact span_left t
  next =>
    split at h
    next => cases Option.some.inj h; exact span_right t
    next =>
      split at h
      next => cases Option.some.inj h; simp
      next =>
        split at h
        next => cases Option.some.inj h; simp
        next =>
          split at h
          next => cases Option.some.inj h; simp
          next => simp at h

/-- Any single `step p` transition increases `span` by at most `1`. -/
theorem span_step (p : Program) (c d : Config) (h : step p c = some d) :
    span d.2 ≤ span c.2 + 1 := by
  unfold step at h
  obtain ⟨ins, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next =>
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact span_action ins.2 c.2 t ht
  next => simp at h

/-- Over a `t`-step execution, `span` grows by at most `t`. This bounds actual
transition derivations, including moves into blank space and repeated visits,
without integer-pairing the target tape. -/
theorem span_executes (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) : span d.2 ≤ span c.2 + t := by
  induction h with
  | refl c => simp
  | @next c c' d t hs _ ih =>
      have hg := span_step p c c' hs
      omega

/-- After `boundedRun p fuel c`, the final `span` is at most the initial `span`
plus the actual number of executed transitions. -/
theorem span_boundedRun (p : Program) (fuel : Nat) (c : Config) :
    span (boundedRun p fuel c).1.2 ≤ span c.2 + (boundedRun p fuel c).2 :=
  span_executes p (boundedRun_executes p fuel c)

/-- The initial configuration for input word `xs` has `span ≤ xs.length + 1`
(attaining `xs.length + 1` when `xs = []`, and `xs.length` when `xs` is nonempty). -/
theorem span_initial (xs : Word) : span (initial xs).2 ≤ xs.length + 1 := by
  cases xs <;> simp [span, initial]
  omega

/-- Running any program `p` from `initial xs` for at most `fuel` steps keeps
the finite tape span within `xs.length + fuel + 1`. -/
theorem initialized_span_bound (p : Program) (xs : Word) (fuel : Nat) :
    span (boundedRun p fuel (initial xs)).1.2 ≤ xs.length + fuel + 1 := by
  have hs := span_boundedRun p fuel (initial xs)
  have hi := span_initial xs
  have hc := boundedRun_count_le p fuel (initial xs)
  omega

/-- A two-state finite-table machine: in state `0`, scan `true` cells rightward,
cross the `false` delimiter into halting state `1`, and halt on blank (`none`).
Blank in state `0` indicates a truncated field rather than a delimiter. -/
def unaryScanProgram : Program :=
  [[(0, 0), (1, 2), (0, 2)], [(0, 0), (0, 0), (0, 0)]]

/-- Configuration with control state `q`, reversed left tape `left`, and
unconsumed Boolean suffix `xs` starting under the head (or `none` if `xs = []`). -/
def cursor (q : Nat) (left : List Symbol) (xs : Word) : Config :=
  (q, left, (xs.map some).head?.getD none, (xs.map some).tail)

/-- On `some true`, `unaryScanProgram` moves right and remains in state `0`. -/
@[simp] theorem unaryScan_true (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 0 l (true :: xs)) =
      some (cursor 0 (some true :: l) xs) := by
  cases xs <;> rfl

/-- On `some false`, `unaryScanProgram` moves right across the delimiter into
halting state `1`. -/
@[simp] theorem unaryScan_false (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 0 l (false :: xs)) =
      some (cursor 1 (some false :: l) xs) := by
  cases xs <;> rfl

/-- State `1` of `unaryScanProgram` halts on every symbol. -/
@[simp] theorem unaryScan_halt (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 1 l xs) = none := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

/-- State `0` of `unaryScanProgram` halts on an empty suffix (blank head). -/
@[simp] theorem unaryScan_blank (l : List Symbol) :
    step unaryScanProgram (cursor 0 l []) = none := rfl

/-- The scanner performs exactly `n + 1` physical right moves over
`OracleCircuit.unary n`, leaving `rest` starting under the head and the consumed
bits (delimiter plus `n` ones) reversed onto the left tape. -/
theorem unaryScan_executes (n : Nat) (l : List Symbol) (rest : Word) :
    Executes (step unaryScanProgram)
      (cursor 0 l (OracleCircuit.unary n ++ rest)) (n + 1)
      (cursor 1 (some false :: (List.replicate n (some true) ++ l)) rest) := by
  induction n generalizing l with
  | zero =>
    simpa [OracleCircuit.unary] using
      Executes.next (unaryScan_false l rest) (Executes.refl _)
  | succ n ih =>
    have hh := Executes.next (unaryScan_true l (OracleCircuit.unary n ++ rest))
      (ih (some true :: l))
    have he : List.replicate n (some true) ++ (some true :: l) =
        List.replicate (n + 1) (some true) ++ l := by
      simp [List.replicate_succ', List.append_assoc]
    rw [he] at hh
    simpa [OracleCircuit.unary, List.replicate_succ] using hh

/-- Exact `boundedRun` configuration and transition count (`n + 1`) for
`unaryScanProgram` whenever `n + 1 ≤ fuel`. -/
theorem unaryScan_runtime (n fuel : Nat) (l : List Symbol) (rest : Word)
    (h : n + 1 ≤ fuel) :
    boundedRun unaryScanProgram fuel (cursor 0 l (OracleCircuit.unary n ++ rest)) =
      (cursor 1 (some false :: (List.replicate n (some true) ++ l)) rest, n + 1) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (unaryScan_executes n l rest) (unaryScan_halt _ _) fuel h

/-- Transport of `unaryScan_executes` to Mathlib's ordinary `TM0` move/write
semantics with the same exact count `n + 1`. -/
theorem unaryScan_actual_moves (n : Nat) (l : List Symbol) (rest : Word) :
    Executes (Turing.TM0.step (machine unaryScanProgram))
      (toConfig (cursor 0 l (OracleCircuit.unary n ++ rest))) (n + 1)
      (toConfig (cursor 1 (some false :: (List.replicate n (some true) ++ l)) rest)) :=
  executes_toTM0 unaryScanProgram (unaryScan_executes n l rest)

end PNP.BinaryTapeResources
