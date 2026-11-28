import PNP.BinaryMachine
import PNP.CodedTableMachine
import PNP.ClockedDiagonal

/-! The explicit-clock finite family instantiated with a numerical program
encoding and the actual finite-alphabet machine-step evaluator. All primitive
recursiveness hypotheses in the generic construction are discharged here.
These are external machine theorems; their uniform PA representations remain
separate obligations. -/

namespace PNP.CodedClockedFamily
open PNP.ClockedDiagonal

/-- Enumerate every numerical program, coefficient, and exponent. -/
def enumerate (w : Nat) : Candidate :=
  (w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2)

def index (e c k : Nat) : Nat := Nat.pair e (Nat.pair c k)

@[simp] theorem enumerate_index (e c k : Nat) :
    enumerate (index e c k) = (e, c, k) := by
  simp [enumerate, index]

theorem enumerate_surjective : Function.Surjective enumerate := by
  rintro ⟨e,c,k⟩
  exact ⟨index e c k, enumerate_index e c k⟩

theorem enumerate_primrec : Primrec enumerate :=
  (Primrec.fst.comp Primrec.unpair).pair
    (((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).pair
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)))

/-- A genuine bounded execution, retaining timeout and invalid-output failure. -/
def run : Runs := withClocks PNP.BinaryMachine.evalCode enumerate

theorem run_primrec : Primrec₂ run :=
  withClocks_primrec PNP.BinaryMachine.evalCode enumerate
    PNP.BinaryMachine.evalCode_primrec enumerate_primrec

@[simp] theorem run_index (e c k : Nat) (input : Word) :
    run (index e c k) input =
      PNP.BinaryMachine.evalCode e input (c * (input.length + 1) ^ k) := by
  simp [run, withClocks, suppliedClock]

/-- The complete support is computed without any evaluator hypothesis. -/
theorem support_primitive_recursive : Primrec (support run) :=
  support_primrec run run_primrec

theorem membership_primitive_recursive : Primrec₂ (language run) :=
  language_primrec run run_primrec

/-- Every supplied numerical program-and-bound triple is defeated whenever
its enumeration index is included in the finite diagonal construction. -/
theorem defeats_program_and_bound (e c k p : Nat) (hw : index e c k < p) :
    ¬ ∀ input : Word, PNP.BinaryMachine.evalCode e input
      (c * (input.length + 1) ^ k) = some (language run p input) := by
  intro h
  apply defeats_candidate run p (index e c k) hw
  intro input
  simpa using h input

/-- The concrete family has a finite-control TM0 solver with an actual linear
transition count, even though computing the support may be expensive. -/
theorem solver_correct_and_time (p : Nat) (input : Word) :
    PNP.ClockedSearch.HaltsIn
      (Turing.TM0.step (tableMachine run p))
      (PNP.FiniteTableMachine.reading (automaton run p).start [] input)
      (input.length + 1) ∧
    (PNP.ClockedSearch.run (Turing.TM0.step (tableMachine run p))
      (input.length + 1)
      (PNP.FiniteTableMachine.reading (automaton run p).start [] input)).1.q =
      .inr (language run p input) :=
  tableMachine_correct_and_time run p input

/-- A numerical solver for each finite family member. Finite-state enumeration
is chosen classically; no uniform primitive-recursive compiler is claimed. -/
noncomputable def solverCode (p : Nat) : Nat :=
  PNP.CodedTableMachine.tableCode (support run p)

theorem numeric_solver_correct (p : Nat) (input : Word) (fuel : Nat)
    (hf : input.length + 1 ≤ fuel) :
    PNP.BinaryMachine.evalCode (solverCode p) input fuel = some (language run p input) := by
  rw [solverCode, PNP.CodedTableMachine.tableCode_correct _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using (language_support run p input).symm

/-- Every member of the concrete PR diagonal family has a correct numerical
program with the explicit linear clock c=1, k=1. This is an external theorem;
its uniform arithmetic PA representation is still a separate obligation. -/
theorem family_has_clocked_solver (p : Nat) :
    ∃ w : Nat, CorrectWithinClock run (language run p) w := by
  refine ⟨index (solverCode p) 1 1, ?_⟩
  intro input
  simpa using numeric_solver_correct p input (input.length + 1) (by rfl)

/-- As required by diagonalization, the constructed solver's candidate index
cannot lie in the prefix which that family member defeats. -/
theorem solver_index_outside_prefix (p : Nat) : p ≤ index (solverCode p) 1 1 := by
  by_contra h
  have hw : index (solverCode p) 1 1 < p := Nat.lt_of_not_ge h
  apply defeats_program_and_bound (solverCode p) 1 1 p hw
  intro input
  simpa using numeric_solver_correct p input (input.length + 1) (by rfl)

end PNP.CodedClockedFamily
