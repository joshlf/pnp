import PNP.BinaryMachine
import PNP.OracleCircuit

/-! Concrete explicit-tape prerequisites for a future bounded-acceptance
simulator. Target tape-space bounds count the represented cells; the unary scan
below is a real finite-table TM0 program with an exact move count. Neither is a
universal simulator, and no interpreter runtime bound is inferred from them. -/
namespace PNP.BinaryTapeResources
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

/-- The explicit segment includes the head and any retained blank cells. -/
def span (t : TapeData) : Nat := t.1.length + 1 + t.2.2.length

theorem span_left (t : TapeData) : span (left t) ≤ span t + 1 := by
  obtain ⟨l, a, r⟩ := t
  cases l <;> simp [span, left] <;> omega

theorem span_right (t : TapeData) : span (right t) ≤ span t + 1 := by
  obtain ⟨l, a, r⟩ := t
  cases r <;> simp [span, right]
  omega

@[simp] theorem span_write (a : Symbol) (t : TapeData) : span (write a t) = span t := rfl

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

/-- This measures actual transition derivations, including moves into blank
space and repeated visits, without integer-pairing the target tape. -/
theorem span_executes (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) : span d.2 ≤ span c.2 + t := by
  induction h with
  | refl c => simp
  | @next c c' d t hs _ ih =>
      have hg := span_step p c c' hs
      omega

theorem span_boundedRun (p : Program) (fuel : Nat) (c : Config) :
    span (boundedRun p fuel c).1.2 ≤ span c.2 + (boundedRun p fuel c).2 :=
  span_executes p (boundedRun_executes p fuel c)

theorem span_initial (xs : Word) : span (initial xs).2 ≤ xs.length + 1 := by
  cases xs <;> simp [span, initial]
  omega

theorem initialized_span_bound (p : Program) (xs : Word) (fuel : Nat) :
    span (boundedRun p fuel (initial xs)).1.2 ≤ xs.length + fuel + 1 := by
  have hs := span_boundedRun p fuel (initial xs)
  have hi := span_initial xs
  have hc := boundedRun_count_le p fuel (initial xs)
  omega

/-- A two-state ordinary machine: scan ones, cross the zero delimiter, halt.
Blank in the scan state is an invalid/truncated field rather than a delimiter. -/
def unaryScanProgram : Program :=
  [[(0, 0), (1, 2), (0, 2)], [(0, 0), (0, 0), (0, 0)]]

def cursor (q : Nat) (left : List Symbol) (xs : Word) : Config :=
  (q, left, (xs.map some).head?.getD none, (xs.map some).tail)

@[simp] theorem unaryScan_true (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 0 l (true :: xs)) =
      some (cursor 0 (some true :: l) xs) := by
  cases xs <;> rfl

@[simp] theorem unaryScan_false (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 0 l (false :: xs)) =
      some (cursor 1 (some false :: l) xs) := by
  cases xs <;> rfl

@[simp] theorem unaryScan_halt (l : List Symbol) (xs : Word) :
    step unaryScanProgram (cursor 1 l xs) = none := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

@[simp] theorem unaryScan_blank (l : List Symbol) :
    step unaryScanProgram (cursor 0 l []) = none := rfl

/-- The scanner performs exactly `n+1` physical right moves and leaves the
unparsed suffix under the head, with the consumed symbols on the left tape. -/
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

/-- A genuine running-time identity for this subroutine, not a numeric cost
recurrence attached to a high-level list scan. -/
theorem unaryScan_runtime (n fuel : Nat) (l : List Symbol) (rest : Word)
    (h : n + 1 ≤ fuel) :
    boundedRun unaryScanProgram fuel (cursor 0 l (OracleCircuit.unary n ++ rest)) =
      (cursor 1 (some false :: (List.replicate n (some true) ++ l)) rest, n + 1) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (unaryScan_executes n l rest) (unaryScan_halt _ _) fuel h

/-- The same exact count in Mathlib's ordinary TM0 move/write semantics. -/
theorem unaryScan_actual_moves (n : Nat) (l : List Symbol) (rest : Word) :
    Executes (Turing.TM0.step (machine unaryScanProgram))
      (toConfig (cursor 0 l (OracleCircuit.unary n ++ rest))) (n + 1)
      (toConfig (cursor 1 (some false :: (List.replicate n (some true) ++ l)) rest)) :=
  executes_toTM0 unaryScanProgram (unaryScan_executes n l rest)

end PNP.BinaryTapeResources
