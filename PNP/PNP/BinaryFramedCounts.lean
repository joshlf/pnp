import PNP.BinaryFramedWeighted

/-!
# Source-Operation Counters for the Framed-Call Weighted Ledger (`PNP.BinaryFramedCounts`)

This module defines the three-field operation counter `Counts` (`leftSteps`,
`rightSteps`, `writeSteps`) over a `BinaryMachine` execution trace and links it
to `BinaryFramedWeighted.traceWeight`:

- In the paired-cell framed-call compiler (`FramedCallCandidate.compile`),
  source left moves cost `3` compiled steps, source right moves cost `5`, and
  source writes cost `1`.
- `counts p c t` tallies only active transitions (`step p c = some d`),
  satisfying `counts_total` (`leftSteps + rightSteps + writeSteps = t` along
  any active `t`-step trace) and `weight_formula` (`traceWeight p c t =
  3 * leftSteps + 5 * rightSteps + writeSteps`).
-/
namespace PNP.BinaryFramedCounts
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFramedWeighted

/-- Breakdown of executed source transitions into left moves (opcode `1`),
right moves (opcode `2`), and write operations (opcodes `3`, `4`, `5`). -/
structure Counts where
  leftSteps : Nat
  rightSteps : Nat
  writeSteps : Nat
  deriving DecidableEq

/-- Extracts the opcode at configuration `c` in program `p` (defaulting to `0`
on missing lookups). -/
def opcode (p : Program) (c : Config) : Nat :=
  ((lookup p c.1 c.2.2.1).map Prod.snd).getD 0

/-- Increments the counter field corresponding to opcode `op` (`1` = left,
`2` = right, otherwise write). -/
def addStep (op : Nat) (cs : Counts) : Counts :=
  if op=1 then ⟨cs.leftSteps+1,cs.rightSteps,cs.writeSteps⟩
  else if op=2 then ⟨cs.leftSteps,cs.rightSteps+1,cs.writeSteps⟩
  else ⟨cs.leftSteps,cs.rightSteps,cs.writeSteps+1⟩

/-- Tallies the executed left, right, and write steps along at most `t` steps of
`p` from `c`, stopping at `⟨0, 0, 0⟩` if a terminal configuration is reached. -/
def counts (p : Program) (c : Config) : Nat → Counts
  | 0 => ⟨0,0,0⟩
  | t+1 => match step p c with
    | none => ⟨0,0,0⟩
    | some d => addStep (opcode p c) (counts p d t)

/-- Compiled step cost `3 * leftSteps + 5 * rightSteps + writeSteps` for a
`Counts` summary. -/
def weighted (cs : Counts) : Nat := 3*cs.leftSteps+5*cs.rightSteps+cs.writeSteps

/-- Total source step count `leftSteps + rightSteps + writeSteps`. -/
def total (cs : Counts) : Nat := cs.leftSteps+cs.rightSteps+cs.writeSteps

/-- Any active step `step p c = some d` has an active opcode in `1..5`. -/
theorem opcode_range (p : Program) {c d : Config} (hs : step p c=some d) :
    1≤opcode p c ∧ opcode p c≤5 := by
  obtain ⟨next,op,t,hl,_,ha,_⟩ := (PNP.BinaryObservation.step_some_iff p c d).mp hs
  have hop := (PNP.BinaryObservation.action_success_iff op c.2).mp (by simp [ha])
  simpa only [opcode,hl,Option.map_some,Option.getD_some] using hop

/-- Expresses `BinaryFramedWeighted.stepWeight p c` directly in terms of
`opcode p c`. -/
theorem stepWeight_opcode (p : Program) (c : Config) :
    stepWeight p c=if opcode p c=1 then 3 else if opcode p c=2 then 5 else 1 := by
  unfold opcode stepWeight
  cases lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins => rcases ins with ⟨next,op⟩; rfl

/-- Adding one step with opcode `op` increases `weighted` by `3`, `5`, or `1`. -/
theorem weighted_add (op : Nat) (cs : Counts) :
    weighted (addStep op cs)=(if op=1 then 3 else if op=2 then 5 else 1)+weighted cs := by
  unfold addStep
  split_ifs <;> simp only [weighted] <;> omega

/-- Adding any step increases `total` by `1`. -/
theorem total_add (op : Nat) (cs : Counts) : total (addStep op cs)=total cs+1 := by
  unfold addStep
  split_ifs <;> simp only [total] <;> omega

/-- `traceWeight p c t` equals `weighted (counts p c t)`. -/
theorem traceWeight_counts (p : Program) (c : Config) (t : Nat) :
    traceWeight p c t=weighted (counts p c t) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases hs : step p c with
    | none => simp [traceWeight,counts,hs,weighted]
    | some d =>
      simp only [traceWeight,counts,hs,weighted_add,←stepWeight_opcode,ih]

/-- Exact expanded ledger formula:
`traceWeight p c t = 3 * leftSteps + 5 * rightSteps + writeSteps`. -/
theorem weight_formula (p : Program) (c : Config) (t : Nat) :
    traceWeight p c t=3*(counts p c t).leftSteps+5*(counts p c t).rightSteps+
      (counts p c t).writeSteps := traceWeight_counts p c t

/-- Along any active `t`-step source execution `Executes (step p) c t d`, the
three operation counters sum to `t`. -/
theorem counts_total (p : Program) {c d : Config} {t : Nat}
    (he : Executes (step p) c t d) : total (counts p c t)=t := by
  induction he with
  | refl c => rfl
  | @next c mid d t hs he ih => simp only [counts,hs,total_add,ih]

end PNP.BinaryFramedCounts
