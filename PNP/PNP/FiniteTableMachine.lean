import PNP.ClockedSearch
import PNP.FiniteAutomata
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-! A finite-word-list compiler into Mathlib's actual finite-alphabet TM0
machine model. Each input bit costs one right-move transition, followed by one
transition writing the Boolean result. The finite DFA table is compiled into
fixed finite control, not scanned by a universal interpreter. The result is an
external execution/cost theorem; no internal PA representation is claimed. -/

namespace PNP.FiniteTableMachine
open Turing PNP.ClockedSearch

variable {Q : Type} (M : DFA Bool Q) (accept : Q → Bool)

/-- `TM0` state space: `.inl q` while scanning input in DFA state `q`, and `.inr b` upon halting with output `b`. -/
abbrev Label (Q : Type) := Sum Q Bool

instance labelsInhabited : Inhabited (Label Q) := ⟨.inr false⟩

/-- Ordinary TM0 transitions over three symbols: blank, false, and true. -/
def machine : TM0.Machine (Option Bool) (Label Q)
  | .inl q, some b => some (.inl (M.step q b), .move .right)
  | .inl q, none => some (.inr (accept q), .write (some (accept q)))
  | .inr _, _ => none

/-- Active reading configuration of `machine M accept` in DFA state `q` with reversed prefix `left` and remaining `input`. -/
def reading (q : Q) (left : List (Option Bool)) (input : List Bool) :
    TM0.Cfg (Option Bool) (Label Q) :=
  ⟨.inl q, Tape.mk₂ left (input.map some)⟩

/-- Halting configuration of `machine M accept` with output bit `some b` written under the tape head. -/
def finished (b : Bool) (left : List (Option Bool)) :
    TM0.Cfg (Option Bool) (Label Q) :=
  ⟨.inr b, (Tape.mk₂ left []).write (some b)⟩

/-- Single-step transition while scanning input bit `b`: advances DFA state to `M.step q b` and shifts head right. -/
lemma step_read (q : Q) (left : List (Option Bool)) (b : Bool) (input : List Bool) :
    TM0.step (machine M accept) (reading q left (b :: input)) =
      some (reading (M.step q b) (some b :: left) input) := by
  rfl

/-- On the blank terminator after reading all input, the machine writes `accept q` and enters halting state `.inr (accept q)`. -/
lemma step_finish (q : Q) (left : List (Option Bool)) :
    TM0.step (machine M accept) (reading q left []) = some (finished (accept q) left) := by
  rfl

/-- The `finished b left` configuration has no outgoing `TM0.step` transition (halted). -/
lemma finished_halts (b : Bool) (left : List (Option Bool)) :
    TM0.step (machine M accept) (finished b left) = none := by rfl

/-- Exact transitions of the real TM0 machine; arbitrary arithmetic operations
are not assigned unit cost. -/
theorem execution (q : Q) (left : List (Option Bool)) (input : List Bool) :
    Executes (TM0.step (machine M accept)) (reading q left input) (input.length + 1)
      (finished (accept (M.evalFrom q input)) ((input.map some).reverse ++ left)) := by
  induction input generalizing q left with
  | nil =>
      simpa using Executes.next (step_finish M accept q left)
        (Executes.refl (finished (accept q) left))
  | cons b input ih =>
      have h := Executes.next (step_read M accept q left b input)
        (ih (M.step q b) (some b :: left))
      simpa [DFA.evalFrom_cons, List.reverse_cons, List.append_assoc] using h

/-- The selected reading configuration is the standard TM0 initializer when
its distinguished initial control label is set to the DFA start state. -/
theorem reading_is_init (input : List Bool) :
    letI : Inhabited (Label Q) := ⟨.inl M.start⟩
    reading M.start [] input = TM0.init (input.map some) := by rfl

/-- Exactly length+1 transitions, uniformly in the compiled finite table. -/
theorem exact_runtime (input : List Bool) :
    HaltsIn (TM0.step (machine M accept)) (reading M.start [] input) (input.length + 1) :=
  ⟨_, execution M accept _ _ _, finished_halts M accept _ _⟩

/-- The bounded evaluator returns the actual halted output configuration. -/
theorem run_output (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    (run (TM0.step (machine M accept)) fuel (reading M.start [] input)).1.q =
      .inr (accept (M.eval input)) := by
  rw [run_of_executes_to_halt _ (execution M accept _ _ _) (finished_halts M accept _ _) fuel hf]
  rfl

/-- The halted machine physically writes the Boolean result on the tape. -/
theorem run_writes_output (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    (run (TM0.step (machine M accept)) fuel (reading M.start [] input)).1.Tape.head =
      some (accept (M.eval input)) := by
  rw [run_of_executes_to_halt _ (execution M accept _ _ _) (finished_halts M accept _ _) fuel hf]
  rfl

/-- Instantiate the compiler with the existing executable finite-list DFA. -/
def tableMachine (words : List (List Bool)) :
    TM0.Machine (Option Bool) (Label (PNP.FiniteAutomata.ListState words)) :=
  machine (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)

instance tableLabelsFinite (words : List (List Bool)) :
    Fintype (Label (PNP.FiniteAutomata.ListState words)) := inferInstance

/-- Actual table-machine correctness and exact linear runtime, for every finite
word list. Compilation cost and table size are not part of this fixed-machine
input runtime. -/
theorem table_correct_and_time (words : List (List Bool)) (input : List Bool) :
    HaltsIn (TM0.step (tableMachine words))
      (reading (PNP.FiniteAutomata.compile words).start [] input) (input.length + 1) ∧
    (run (TM0.step (tableMachine words)) (input.length + 1)
      (reading (PNP.FiniteAutomata.compile words).start [] input)).1.q =
      .inr (decide (input ∈ words)) := by
  refine ⟨exact_runtime _ _ _, ?_⟩
  unfold tableMachine
  rw [run_output _ _ _ _ (by omega)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [PNP.FiniteAutomata.decideWord] using PNP.FiniteAutomata.decideWord_iff words input

end PNP.FiniteTableMachine
