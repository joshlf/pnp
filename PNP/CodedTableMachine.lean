import PNP.BinaryMachine
import PNP.FiniteAutomata

/-!
Compile a finite DFA into a `BinaryMachine.Program` and its natural-number code.
An explicit state enumeration `index : Q ≃ Fin n` is the only compiler parameter.
The resulting program decides membership in one rightward step per input bit
plus one final write on the trailing blank, halting at clock `input.length + 1`.

The finite-word-list wrapper `tableCode` chooses the state enumeration
classically via `Fintype.equivFin`. No uniform primitive-recursive compiler or
PA-internal statement is claimed here.
-/

namespace PNP.CodedTableMachine

open PNP.ClockedSearch

variable {Q : Type} {n : Nat}

/-- Map each DFA state to its row index in `1 .. n`. Row `0` duplicates the
initial state `M.start`, and row `n + 1` is the single halting state. -/
def stateLabel (index : Q ≃ Fin n) (q : Q) : Nat := (index q).val + 1

/-- Instruction row for reading DFA state `q`, indexed by the three tape symbols
`(none, some false, some true)`. On blank (`none`), write the acceptance bit
(action `5` for `true`, `4` for `false`) and jump to halting state `n + 1`; on
an input bit, advance to `M.step q b` and move right (action `2`). -/
def readingRow (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) (q : Q) :
    List BinaryMachine.Instruction :=
  [(n + 1, if accept q then 5 else 4),
   (stateLabel index (M.step q false), 2),
   (stateLabel index (M.step q true), 2)]

/-- Instruction row for the halting state `n + 1`: every tape symbol triggers
action code `0` (halt). -/
def haltRow : List BinaryMachine.Instruction := [(0, 0), (0, 0), (0, 0)]

/-- Full `BinaryMachine.Program` implementing `(M, accept)`: row `0` starts in
`M.start`, rows `1 .. n` hold the enumerated reading states, and row `n + 1`
holds `haltRow`. -/
def program (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) : BinaryMachine.Program :=
  readingRow M accept index M.start ::
    (List.ofFn (fun i : Fin n => readingRow M accept index (index.symm i)) ++ [haltRow])

/-- The compiled program has exactly `n + 2` state rows (start, `n` reading
states, and halt). -/
@[simp] theorem program_length (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index).length = n + 2 := by simp [program, Nat.add_assoc]

/-- Row `0` of the compiled program executes the DFA's initial state `M.start`. -/
@[simp] theorem program_start (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index)[0]? = some (readingRow M accept index M.start) := by rfl

/-- Row `stateLabel index q` of the compiled program holds the reading row for
DFA state `q`. -/
@[simp] theorem program_state (M : DFA Bool Q) (accept : Q → Bool)
    (index : Q ≃ Fin n) (q : Q) :
    (program M accept index)[stateLabel index q]? = some (readingRow M accept index q) := by
  simp [program, stateLabel, List.getElem?_append, (index q).isLt]

/-- Row `n + 1` of the compiled program holds `haltRow`. -/
@[simp] theorem program_halt (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) :
    (program M accept index)[n + 1]? = some haltRow := by
  simp [program]

/-- Machine configuration while scanning the remaining `input` bits in control
label `label`, with already-scanned symbols stored in `left`. -/
def reading (label : Nat) (left : List BinaryMachine.Symbol) (input : List Bool) : BinaryMachine.Config :=
  (label, left, (input.map some).head?.getD none, (input.map some).tail)

/-- Halted machine configuration in row `n + 1` with decision bit `some b`
under the head, `left` to its left, and an empty right tape. -/
def finished (n : Nat) (b : Bool) (left : List BinaryMachine.Symbol) : BinaryMachine.Config :=
  (n + 1, left, some b, [])

/-- Single-step reading transition on a nonempty remaining input `b :: input`.
Parametrizing by `hrow` covers both the duplicated start row `0` and any
enumerated row `stateLabel index q`. -/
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

/-- Single-step finishing transition on the trailing blank (`input = []`):
writes `accept q` under the head and enters halting state `n + 1`. -/
theorem step_finish (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (q : Q) (label : Nat) (hrow : (program M accept index)[label]? =
      some (readingRow M accept index q)) (left : List BinaryMachine.Symbol) :
    BinaryMachine.step (program M accept index) (reading label left []) =
      some (finished n (accept q) left) := by
  cases hb : accept q <;>
    simp [BinaryMachine.step, BinaryMachine.lookup, reading, hrow, readingRow, hb, BinaryMachine.action,
      BinaryMachine.write, finished]

/-- In a `finished` configuration, `BinaryMachine.haltOutput` reads back the
written Boolean `b`. -/
theorem finished_output (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (b : Bool) (left : List BinaryMachine.Symbol) :
    BinaryMachine.haltOutput (program M accept index) (finished n b left) = some b := by
  unfold BinaryMachine.haltOutput BinaryMachine.lookup finished
  simp only [program_halt, Option.bind_some]
  cases b <;> simp [haltRow]

/-- Exact multi-step execution from any represented DFA reading state (`hrow`).
Each input bit shifts onto `left` in one step, and the trailing blank writes
`accept (M.evalFrom q input)` on step `input.length + 1`. -/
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

/-- Every input evaluates to `some (accept (M.eval input))` under the linear
clock `input.length + 1` or any larger `fuel`, with no efficiency assumptions
on the interpreter. -/
theorem evaluate_correct (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evaluate (program M accept index) input fuel = some (accept (M.eval input)) := by
  apply (BinaryMachine.evaluate_spec _ _ _ _).mpr
  refine ⟨input.length + 1, hf,
    finished n (accept (M.eval input)) ((input.map some).reverse ++ []),
    execution M accept index M.start 0 (program_start M accept index) [] input,
    finished_output M accept index _ _⟩

/-- Starting from `BinaryMachine.initial input`, the compiled program halts at
exact step count `input.length + 1`. -/
theorem exact_runtime (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) :
    HaltsIn (BinaryMachine.step (program M accept index)) (BinaryMachine.initial input) (input.length + 1) := by
  refine ⟨_, execution M accept index M.start 0 (program_start M accept index) [] input, ?_⟩
  exact BinaryMachine.haltOutput_halts _ _ (finished_output M accept index _ _)

/-- Natural-number encoding of `program M accept index` under `BinaryMachine`'s
`Encodable` instance. -/
def code (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n) : Nat :=
  Encodable.encode (program M accept index)

/-- Evaluating the encoded program `code M accept index` agrees with
`accept (M.eval input)` whenever `input.length + 1 ≤ fuel`. -/
theorem evalCode_correct (M : DFA Bool Q) (accept : Q → Bool) (index : Q ≃ Fin n)
    (input : List Bool) (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evalCode (code M accept index) input fuel = some (accept (M.eval input)) := by
  simpa [code] using evaluate_correct M accept index input fuel hf

/-- Classical selection of a state enumeration for the finite-list DFA
`FiniteAutomata.compile words`. No uniform primitive-recursive compiler is
asserted. -/
noncomputable def tableCode (words : List (List Bool)) : Nat :=
  code (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)
    (Fintype.equivFin (PNP.FiniteAutomata.ListState words))

/-- Every explicit finite language `words` has a numerical program code
accepted by `BinaryMachine.evalCode` with linear runtime `input.length + 1`
(coefficient `1`, exponent `1`). -/
theorem tableCode_correct (words : List (List Bool)) (input : List Bool)
    (fuel : Nat) (hf : input.length + 1 ≤ fuel) :
    BinaryMachine.evalCode (tableCode words) input fuel = some (decide (input ∈ words)) := by
  rw [tableCode, evalCode_correct _ _ _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa [PNP.FiniteAutomata.decideWord] using PNP.FiniteAutomata.decideWord_iff words input

end PNP.CodedTableMachine
