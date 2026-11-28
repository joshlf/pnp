import PNP.BinaryFuelInitialization
import PNP.BinaryFuelLoop
import PNP.BinarySubroutineComposition

/-! One concrete finite three-symbol machine initializes and exhausts exponential
fuel. The physical input is an already isolated delimited unary field `1^s 0`.
No packet parsing or universal simulation is included in this construction. -/
namespace PNP.BinaryFuelProgram
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryCounter
open PNP.BinarySubroutineComposition
set_option maxHeartbeats 1000000

abbrev loopOffset : Nat := 5
abbrev finalLabel : Nat := 12

/-- The initializer's completion label transfers to the relocated countdown in
one explicit blank-preserving write, counted by the total runtime theorem. -/
def bridgeRow : List BinaryMachine.Instruction := [(loopOffset, 3), (0, 0), (0, 0)]
def initializer : BinaryMachine.Program :=
  BinaryFuelInitialization.programWithExit bridgeRow

def program : BinaryMachine.Program := linked initializer BinaryFuelLoop.program []

@[simp] theorem initializer_length : initializer.length = loopOffset := rfl
@[simp] theorem program_length : program.length = 13 := rfl

/-- Unary input field and the width-preserving binary representation of `2^s`. -/
def unarySeed (s : Nat) : Word := List.replicate s true ++ [false]
def binarySeed (s : Nat) : Word := List.replicate s false ++ [true]

@[simp] theorem unarySeed_length (s : Nat) : (unarySeed s).length = s + 1 := by
  simp [unarySeed]
@[simp] theorem binarySeed_length (s : Nat) : (binarySeed s).length = s + 1 := by
  simp [binarySeed]

@[simp] theorem binarySeed_value (s : Nat) : value (binarySeed s) = 2 ^ s := by
  induction s with
  | zero => simp [binarySeed, value]
  | succ s ih =>
      simp only [binarySeed, List.replicate_succ, List.cons_append, value,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at *
      rw [ih, pow_succ, Nat.mul_comm]

@[simp] theorem binarySeed_ones (s : Nat) : ones (binarySeed s) = 1 := by
  simpa [binarySeed, ones] using ones_positive_input s []

@[simp] theorem binarySeed_cost (s : Nat) :
    BinaryFuelLoop.cost (binarySeed s) = 8 * 2 ^ s + 4 * s + 4 := by
  unfold BinaryFuelLoop.cost
  rw [binarySeed_value, binarySeed_length, binarySeed_ones]
  omega

/-- Initialization executes inside the combined finite table with no relocation
cost. Its final bridge row is not executed by this prefix. -/
theorem initialization_executes (s : Nat) (l r : List Symbol) :
    Executes (step program) (field enter l (unarySeed s) r) (3 * s + 4)
      (field BinaryFuelInitialization.done l (binarySeed s) r) := by
  have h := executes_linked [] (relocate loopOffset BinaryFuelLoop.program)
    (BinaryFuelInitialization.initializes bridgeRow s l r)
  simpa [program, linked, initializer, unarySeed, binarySeed, field,
    BinaryFuelInitialization.field, BinaryFuelInitialization.programWithExit] using h

@[simp] theorem bridge_step (bits : Word) (l r : List Symbol) :
    step program (field BinaryFuelInitialization.done l bits r) =
      some (field loopOffset l bits r) := rfl

/-- Countdown runs in the relocated eight-row subtable of the same program. -/
theorem loop_executes (bits : Word) (l r : List Symbol) :
    Executes (step program) (field loopOffset l bits r) (BinaryFuelLoop.cost bits)
      (field finalLabel l (List.replicate bits.length false) r) := by
  exact executes_linked initializer [] (BinaryFuelLoop.countdown_exact bits l r)

/-- Exact total runtime: initialization, the real bridge step, all positive
calls/restarts, and a final restoring zero call in one 13-state TM0 program. -/
theorem initializes_and_counts (s : Nat) (l r : List Symbol) :
    Executes (step program) (field enter l (unarySeed s) r)
      (8 * 2 ^ s + 7 * s + 9)
      (field finalLabel l (List.replicate (s + 1) false) r) := by
  have h := executes_trans (initialization_executes s l r)
    (Executes.next (bridge_step (binarySeed s) l r) (loop_executes (binarySeed s) l r))
  rw [binarySeed_length, binarySeed_cost] at h
  convert h using 1
  omega

@[simp] theorem halts (bits : Word) (l r : List Symbol) :
    step program (field finalLabel l bits r) = none := rfl

theorem exact_runtime (s fuel : Nat) (l r : List Symbol)
    (hf : 8 * 2 ^ s + 7 * s + 9 ≤ fuel) :
    boundedRun program fuel (field enter l (unarySeed s) r) =
      (field finalLabel l (List.replicate (s + 1) false) r, 8 * 2 ^ s + 7 * s + 9) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (initializes_and_counts s l r) (halts _ l r) fuel hf

/-- The full count is also a count of Mathlib's physical move/write transitions. -/
theorem actual_moves (s : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (field enter l (unarySeed s) r)) (8 * 2 ^ s + 7 * s + 9)
      (toConfig (field finalLabel l (List.replicate (s + 1) false) r)) :=
  executes_toTM0 _ (initializes_and_counts s l r)

/-- All surrounding tape cells, including both delimiters, survive the complete
initialization and countdown. The head returns to the original left delimiter. -/
theorem outside_cells_unchanged (s : Nat) (l r : List Symbol) (i : Int)
    (hi : i ≤ 0 ∨ (s + 1 : Int) < i) :
    cell (field enter l (unarySeed s) r).2 i =
      cell (field finalLabel l (List.replicate (s + 1) false) r).2 i := by
  apply field_frame
  · simp
  · simpa only [unarySeed_length, Nat.cast_add, Nat.cast_one] using hi

end PNP.BinaryFuelProgram
