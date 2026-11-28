import PNP.BinaryMachine
import PNP.FiniteAutomata

/-!
Compile a finite DFA into an actual `BinaryMachine.Program` and its natural
number code. An explicit state enumeration is the only compiler parameter.
The resulting program decides membership in exactly one move per input bit
and one final write; evaluation succeeds at clock |input|+1.

The finite-word-list wrapper chooses a finite-state equivalence classically.
No uniform primitive-recursive compiler or PA-internal statement is claimed.
-/

namespace PNP.CodedTableMachine

open PNP.ClockedSearch

variable {Q : Type} {n : Nat}

/-- Label zero duplicates the initial DFA state. Labels 1 through n represent
the enumerated reading states; n+1 is the single explicit halting state. -/
def stateLabel (index : Q ≃ Fin n) (q : Q) : Nat := (index q).val + 1

def readingRow (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) (q : Q) :
    List BinaryMachine.Instruction :=
  [(n + 1, if accept q then 5 else 4),
   (stateLabel index (M.step q false), 2),
   (stateLabel index (M.step q true), 2)]

def haltRow : List BinaryMachine.Instruction := [(0, 0), (0, 0), (0, 0)]

def program (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) : BinaryMachine.Program :=
  readingRow M accept index M.start ::
    (List.ofFn (fun i : Fin n => readingRow M accept index (index.symm i)) ++ [haltRow])

@[simp] theorem program_length (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index).length = n + 2 := by simp [program, Nat.add_assoc]

@[simp] theorem program_start (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index)[0]? = some (readingRow M accept index M.start) := by rfl

@[simp] theorem program_state (M : DFA Bool Q) (accept : Q → Bool)
    (index : Q ≃ Fin n) (q : Q) :
    (program M accept index)[stateLabel index q]? = some (readingRow M accept index q) := by
  simp [program, stateLabel, List.getElem?_append, (index q).isLt]

@[simp] theorem program_halt (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index)[n + 1]? = some haltRow := by
  simp [program]

def reading (label : Nat) (left : List BinaryMachine.Symbol) (input : List Bool) : BinaryMachine.Config :=
  (label, left, (input.map some).head?.getD none, (input.map some).tail)

def finished (n : Nat) (b : Bool) (left : List BinaryMachine.Symbol) : BinaryMachine.Config :=
  (n + 1, left, some b, [])

theorem step_read (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (q : Q) (label : Nat) (hrow : (program M accept index)[label]? =
      some (readingRow M accept index q))
    (left : List BinaryMachine.Symbol) (b : Bool) (input : List Bool) :
    BinaryMachine.step (program M accept index) (reading label left (b :: input)) =
      some (reading (stateLabel index (M.step q b)) (some b :: left) input) := by
  have hlt (v : Q) : stateLabel index v < n + 2 := by
    simp only [stateLabel]
    have := (index v).isLt
    omega
  cases b <;>
    simp [BinaryMachine.step, BinaryMachine.lookup, reading, hrow, readingRow, BinaryMachine.action, BinaryMachine.right, hlt]

theorem step_finish (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (q : Q) (label : Nat) (hrow : (program M accept index)[label]? =
      some (readingRow M accept index q)) (left : List BinaryMachine.Symbol) :
    BinaryMachine.step (program M accept index) (reading label left []) =
      some (finished n (accept q) left) := by
  cases hb : accept q <;>
    simp [BinaryMachine.step, BinaryMachine.lookup, reading, hrow, readingRow, hb, BinaryMachine.action,
      BinaryMachine.write, finished]

theorem finished_output (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (b : Bool) (left : List BinaryMachine.Symbol) :
    BinaryMachine.haltOutput (program M accept index) (finished n b left) = some b := by
  unfold BinaryMachine.haltOutput BinaryMachine.lookup finished
  simp only [program_halt, Option.bind_some]
  cases b <;> simp [haltRow]

/-- Exact execution from any represented DFA reading state. The original
input bits are moved onto the left tape, followed by writing the result. -/
theorem execution (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (q : Q) (label : Nat) (hrow : (program M accept index)[label]? =
      some (readingRow M accept index q)) (left : List BinaryMachine.Symbol) (input : List Bool) :
    Executes (BinaryMachine.step (program M accept index)) (reading label left input) (input.length + 1)
      (finished n (accept (M.evalFrom q input)) ((input.map some).reverse ++ left)) := by
  induction input generalizing q label left with
  | nil =>
      simpa using Executes.next (step_finish M accept index q label hrow left)
        (Executes.refl (finished n (accept q) left))
  | cons b input ih =>
      have h := Executes.next (step_read M accept index q label hrow left b input)
        (ih (M.step q b) (stateLabel index (M.step q b)) (program_state M accept index _)
          (some b :: left))
      simpa [DFA.evalFrom_cons, List.reverse_cons, List.append_assoc] using h

/-- Every input succeeds under the exact linear clock, and with any larger
clock. No efficiency assumption about the interpreter is involved. -/
theorem evaluate_correct (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evaluate (program M accept index) input fuel = some (accept (M.eval input)) := by
  apply (BinaryMachine.evaluate_spec _ _ _ _).mpr
  refine ⟨input.length + 1, hf,
    finished n (accept (M.eval input)) ((input.map some).reverse ++ []),
    execution M accept index M.start 0 (program_start M accept index) [] input,
    finished_output M accept index _ _⟩

theorem exact_runtime (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) :
    HaltsIn (BinaryMachine.step (program M accept index)) (BinaryMachine.initial input) (input.length + 1) := by
  refine ⟨_, execution M accept index M.start 0 (program_start M accept index) [] input, ?_⟩
  exact BinaryMachine.haltOutput_halts _ _ (finished_output M accept index _ _)

/-- This is an actual natural-number program code, not a compiler assumption. -/
def code (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) : Nat :=
  Encodable.encode (program M accept index)

theorem evalCode_correct (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evalCode (code M accept index) input fuel = some (accept (M.eval input)) := by
  simpa [code] using evaluate_correct M accept index input fuel hf

/-- Classical selection of an enumeration for the existing concrete finite-list
DFA. A uniform primitive-recursive enumeration/compiler is not asserted. -/
noncomputable def tableCode (words : List (List Bool)) : Nat :=
  code (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)
    (Fintype.equivFin (PNP.FiniteAutomata.ListState words))

/-- Every explicit finite language now has a numerical program code accepted
by the real-step bounded evaluator, with coefficient 1 and exponent 1. -/
theorem tableCode_correct (words : List (List Bool)) (input : List Bool)
    (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evalCode (tableCode words) input fuel = some (decide (input ∈ words)) := by
  rw [tableCode, evalCode_correct _ _ _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [PNP.FiniteAutomata.decideWord] using PNP.FiniteAutomata.decideWord_iff words input

end PNP.CodedTableMachine
