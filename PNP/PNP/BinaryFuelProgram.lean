import PNP.BinaryFuelInitialization
import PNP.BinaryFuelLoop
import PNP.BinarySubroutineComposition

/-!
# Binary Fuel Initialization and Countdown Program

Combines `PNP.BinaryFuelInitialization` and `PNP.BinaryFuelLoop` into a single
concrete 13-state three-symbol `TM0` machine (`program`) that initializes a
delimited unary input field `1^s 0` (`unarySeed s`) to the little-endian binary
counter `0^s 1` (`binarySeed s`, value `2^s`) and decrements it down to
`0^(s+1)` in exactly `8 * 2^s + 7 * s + 9` physical transitions while preserving
all surrounding tape cells and returning the head to the original left delimiter.

## Scope and modeling boundaries
- The input is assumed to be an already isolated, blank-delimited unary field
  `1^s 0`; this module performs no packet parsing, allocation, or universal
  simulation.
- Step counts include every physical `TM0` move and write, including the
  explicit blank-preserving bridge transition (`bridgeRow`) from the initializer
  to the relocated countdown loop.
-/
namespace PNP.BinaryFuelProgram
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryCounter
open PNP.BinarySubroutineComposition
set_option maxHeartbeats 1000000

/-- First state index of the relocated `BinaryFuelLoop.program` subtable inside
`program`. -/
abbrev loopOffset : Nat := 5
/-- Halting state index reached after the relocated countdown loop detects zero
and restores the all-zero fuel field. -/
abbrev finalLabel : Nat := 12

/-- Exit row installed at the initializer's completion state: transfers control
to `loopOffset` in one explicit blank-preserving write, counted by the total
runtime theorem. -/
def bridgeRow : List BinaryMachine.Instruction := [(loopOffset, 3), (0, 0), (0, 0)]
/-- Five-row fuel initializer wired with `bridgeRow` as its exit row. -/
def initializer : BinaryMachine.Program :=
  BinaryFuelInitialization.programWithExit bridgeRow

/-- Combined 13-state machine formed by linking `initializer` with the relocated
8-state `BinaryFuelLoop.program`. -/
def program : BinaryMachine.Program := linked initializer BinaryFuelLoop.program []

/-- `initializer` occupies exactly `loopOffset` (5) control states. -/
@[simp] theorem initializer_length : initializer.length = loopOffset := rfl
/-- The combined machine `program` has exactly 13 control states. -/
@[simp] theorem program_length : program.length = 13 := rfl

/-- Delimited unary input field `1^s 0` of width `s + 1`. -/
def unarySeed (s : Nat) : Word := List.replicate s true ++ [false]
/-- Width-preserving little-endian binary representation `0^s 1` of `2^s`. -/
def binarySeed (s : Nat) : Word := List.replicate s false ++ [true]

/-- `unarySeed s` has length `s + 1`. -/
@[simp] theorem unarySeed_length (s : Nat) : (unarySeed s).length = s + 1 := by
  simp [unarySeed]
/-- `binarySeed s` has length `s + 1`. -/
@[simp] theorem binarySeed_length (s : Nat) : (binarySeed s).length = s + 1 := by
  simp [binarySeed]

/-- The little-endian numeric value of `binarySeed s` is `2^s`. -/
@[simp] theorem binarySeed_value (s : Nat) : value (binarySeed s) = 2 ^ s := by
  induction s with
  | zero => simp [binarySeed, value]
  | succ s ih =>
      simp only [binarySeed, List.replicate_succ, List.cons_append, value,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at *
      rw [ih, pow_succ, Nat.mul_comm]

/-- `binarySeed s` contains exactly one `true` bit. -/
@[simp] theorem binarySeed_ones (s : Nat) : ones (binarySeed s) = 1 := by
  simpa [binarySeed, ones] using ones_positive_input s []

/-- Exact countdown cost of `BinaryFuelLoop` starting from `binarySeed s`:
`8 * 2^s + 4 * s + 4` physical steps. -/
@[simp] theorem binarySeed_cost (s : Nat) :
    BinaryFuelLoop.cost (binarySeed s) = 8 * 2 ^ s + 4 * s + 4 := by
  unfold BinaryFuelLoop.cost
  rw [binarySeed_value, binarySeed_length, binarySeed_ones]
  omega

/-- Initialization executes inside the combined finite table in `3 * s + 4`
steps with no relocation overhead; the final `bridgeRow` transition is not
executed by this prefix. -/
theorem initialization_executes (s : Nat) (l r : List Symbol) :
    Executes (step program) (field enter l (unarySeed s) r) (3 * s + 4)
      (field BinaryFuelInitialization.done l (binarySeed s) r) := by
  have h := executes_linked [] (relocate loopOffset BinaryFuelLoop.program)
    (BinaryFuelInitialization.initializes bridgeRow s l r)
  simpa [program, linked, initializer, unarySeed, binarySeed, field,
    BinaryFuelInitialization.field, BinaryFuelInitialization.programWithExit] using h

/-- The single counted bridge transition from `BinaryFuelInitialization.done` to
`loopOffset` leaves the tape and head position unchanged. -/
@[simp] theorem bridge_step (bits : Word) (l r : List Symbol) :
    step program (field BinaryFuelInitialization.done l bits r) =
      some (field loopOffset l bits r) := rfl

/-- Countdown runs in the relocated eight-row subtable of `program`, zeroing
`bits` in `BinaryFuelLoop.cost bits` steps and ending at `finalLabel`. -/
theorem loop_executes (bits : Word) (l r : List Symbol) :
    Executes (step program) (field loopOffset l bits r) (BinaryFuelLoop.cost bits)
      (field finalLabel l (List.replicate bits.length false) r) := by
  exact executes_linked initializer [] (BinaryFuelLoop.countdown_exact bits l r)

/-- Exact total runtime of `program`: initialization (`3 * s + 4`), the bridge
step (`1`), all positive decrements and restarts, and the final restoring zero
check sum to `8 * 2^s + 7 * s + 9` transitions in one 13-state machine. -/
theorem initializes_and_counts (s : Nat) (l r : List Symbol) :
    Executes (step program) (field enter l (unarySeed s) r)
      (8 * 2 ^ s + 7 * s + 9)
      (field finalLabel l (List.replicate (s + 1) false) r) := by
  have h := executes_trans (initialization_executes s l r)
    (Executes.next (bridge_step (binarySeed s) l r) (loop_executes (binarySeed s) l r))
  rw [binarySeed_length, binarySeed_cost] at h
  convert h using 1
  omega

/-- `program` halts upon reaching `finalLabel` on any delimited field. -/
@[simp] theorem halts (bits : Word) (l r : List Symbol) :
    step program (field finalLabel l bits r) = none := rfl

/-- Any `boundedRun` of `program` with fuel at least `8 * 2^s + 7 * s + 9`
terminates at `finalLabel` with the zeroed `(s + 1)`-bit field and exact step
count `8 * 2^s + 7 * s + 9`. -/
theorem exact_runtime (s fuel : Nat) (l r : List Symbol)
    (hf : 8 * 2 ^ s + 7 * s + 9 ≤ fuel) :
    boundedRun program fuel (field enter l (unarySeed s) r) =
      (field finalLabel l (List.replicate (s + 1) false) r, 8 * 2 ^ s + 7 * s + 9) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (initializes_and_counts s l r) (halts _ l r) fuel hf

/-- The same `8 * 2^s + 7 * s + 9` step count holds in Mathlib's ordinary
three-symbol `Turing.TM0` transition semantics. -/
theorem actual_moves (s : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (field enter l (unarySeed s) r)) (8 * 2 ^ s + 7 * s + 9)
      (toConfig (field finalLabel l (List.replicate (s + 1) false) r)) :=
  executes_toTM0 _ (initializes_and_counts s l r)

/-- All surrounding tape cells, including both blank delimiters, survive the
complete initialization and countdown, and the head returns to the original left
delimiter. -/
theorem outside_cells_unchanged (s : Nat) (l r : List Symbol) (i : Int)
    (hi : i ≤ 0 ∨ (s + 1 : Int) < i) :
    cell (field enter l (unarySeed s) r).2 i =
      cell (field finalLabel l (List.replicate (s + 1) false) r).2 i := by
  apply field_frame
  · simp
  · simpa only [unarySeed_length, Nat.cast_add, Nat.cast_one] using hi

end PNP.BinaryFuelProgram
