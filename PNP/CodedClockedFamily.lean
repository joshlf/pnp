import PNP.BinaryMachine
import PNP.CodedTableMachine
import PNP.ClockedDiagonal

/-!
The explicit-clock finite diagonal family instantiated with a numerical program
encoding and the finite-alphabet machine-step evaluator `BinaryMachine.evalCode`.

All primitive-recursiveness hypotheses of the generic `ClockedDiagonal`
construction are discharged here. The resulting solver-existence and
prefix-defeat theorems are external machine theorems in Lean; their uniform PA
representations remain separate obligations.
-/

namespace PNP.CodedClockedFamily
open PNP.ClockedDiagonal

/-- Decode a single candidate index `w` into a `(program, coefficient, exponent)`
triple via nested Cantor unpairing. -/
def enumerate (w : Nat) : Candidate :=
  (w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2)

/-- Pack a `(program, coefficient, exponent)` triple into a single candidate
index, inverse to `enumerate`. -/
def index (e c k : Nat) : Nat := Nat.pair e (Nat.pair c k)

/-- Unpacking a packed candidate triple recovers `(e, c, k)`. -/
@[simp] theorem enumerate_index (e c k : Nat) :
    enumerate (index e c k) = (e, c, k) := by
  simp [enumerate, index]

/-- Every `(program, coefficient, exponent)` triple appears in `enumerate`. -/
theorem enumerate_surjective : Function.Surjective enumerate := by
  rintro ⟨e,c,k⟩
  exact ⟨index e c k, enumerate_index e c k⟩

/-- The candidate-decoding map `enumerate` is primitive recursive. -/
theorem enumerate_primrec : Primrec enumerate :=
  (Primrec.fst.comp Primrec.unpair).pair
    (((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).pair
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)))

/-- Clocked evaluator for enumerated candidates: executes `BinaryMachine.evalCode`
for candidate `w`'s program under its polynomial clock, returning `none` on
timeout or invalid halting output. -/
def run : Runs := withClocks PNP.BinaryMachine.evalCode enumerate

/-- The concrete clocked evaluator `run` is primitive recursive in the candidate
index and input word. -/
theorem run_primrec : Primrec₂ run :=
  withClocks_primrec PNP.BinaryMachine.evalCode enumerate
    PNP.BinaryMachine.evalCode_primrec enumerate_primrec

/-- Evaluating `run` at `index e c k` runs program code `e` for
`c * (input.length + 1) ^ k` steps. -/
@[simp] theorem run_index (e c k : Nat) (input : Word) :
    run (index e c k) input =
      PNP.BinaryMachine.evalCode e input (c * (input.length + 1) ^ k) := by
  simp [run, withClocks, suppliedClock]

/-- The finite support of the `p`-th diagonal language is primitive recursive
in `p`, with no remaining evaluator hypotheses. -/
theorem support_primitive_recursive : Primrec (support run) :=
  support_primrec run run_primrec

/-- Membership in the `p`-th diagonal language is primitive recursive in `(p, input)`. -/
theorem membership_primitive_recursive : Primrec₂ (language run) :=
  language_primrec run run_primrec

/-- Every numerical program-and-bound triple `(e, c, k)` is defeated by
`language run p` whenever its candidate index `index e c k` lies below `p`. -/
theorem defeats_program_and_bound (e c k p : Nat) (hw : index e c k < p) :
    ¬ ∀ input : Word, PNP.BinaryMachine.evalCode e input
      (c * (input.length + 1) ^ k) = some (language run p input) := by
  intro h
  apply defeats_candidate run p (index e c k) hw
  intro input
  simpa using h input

/-- Each diagonal family member has a finite-control `TM0` solver halting in
exactly `input.length + 1` steps, even though constructing its support may be
expensive. -/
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

/-- A numerical `BinaryMachine` program code deciding `language run p` by
compiling its finite support into a table machine. The state enumeration inside
`tableCode` is chosen classically; no uniform primitive-recursive compiler is
claimed. -/
noncomputable def solverCode (p : Nat) : Nat :=
  PNP.CodedTableMachine.tableCode (support run p)

/-- Running `solverCode p` on `input` returns `some (language run p input)`
whenever `fuel` covers the linear runtime `input.length + 1`. -/
theorem numeric_solver_correct (p : Nat) (input : Word) (fuel : Nat)
    (hf : input.length + 1 ≤ fuel) :
    PNP.BinaryMachine.evalCode (solverCode p) input fuel = some (language run p input) := by
  rw [solverCode, PNP.CodedTableMachine.tableCode_correct _ input fuel hf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa using (language_support run p input).symm

/-- Every member of the concrete primitive-recursive diagonal family has a
correct numerical program under the explicit linear clock `c = 1`, `k = 1`.
This is an external Lean theorem; its uniform PA representation remains a
separate obligation. -/
theorem family_has_clocked_solver (p : Nat) :
    ∃ w : Nat, CorrectWithinClock run (language run p) w := by
  refine ⟨index (solverCode p) 1 1, ?_⟩
  intro input
  simpa using numeric_solver_correct p input (input.length + 1) (by rfl)

/-- Because `language run p` defeats every candidate below `p`, the constructed
linear-time solver's candidate index must be at least `p`. -/
theorem solver_index_outside_prefix (p : Nat) : p ≤ index (solverCode p) 1 1 := by
  by_contra h
  have hw : index (solverCode p) 1 1 < p := Nat.lt_of_not_ge h
  apply defeats_program_and_bound (solverCode p) 1 1 p hw
  intro input
  simpa using numeric_solver_correct p input (input.length + 1) (by rfl)

end PNP.CodedClockedFamily
