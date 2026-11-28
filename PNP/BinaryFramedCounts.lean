import PNP.BinaryFramedWeighted

/-! Source-operation counters for the exact 3*tL + 5*tR + tW compiler ledger.
Counters advance only when the original source performs a successful step. -/
namespace PNP.BinaryFramedCounts
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFramedWeighted

structure Counts where
  leftSteps : Nat
  rightSteps : Nat
  writeSteps : Nat
  deriving DecidableEq

def opcode (p : Program) (c : Config) : Nat :=
  ((lookup p c.1 c.2.2.1).map Prod.snd).getD 0

def addStep (op : Nat) (cs : Counts) : Counts :=
  if op=1 then ⟨cs.leftSteps+1,cs.rightSteps,cs.writeSteps⟩
  else if op=2 then ⟨cs.leftSteps,cs.rightSteps+1,cs.writeSteps⟩
  else ⟨cs.leftSteps,cs.rightSteps,cs.writeSteps+1⟩

def counts (p : Program) (c : Config) : Nat → Counts
  | 0 => ⟨0,0,0⟩
  | t+1 => match step p c with
    | none => ⟨0,0,0⟩
    | some d => addStep (opcode p c) (counts p d t)

def weighted (cs : Counts) : Nat := 3*cs.leftSteps+5*cs.rightSteps+cs.writeSteps
def total (cs : Counts) : Nat := cs.leftSteps+cs.rightSteps+cs.writeSteps

theorem opcode_range (p : Program) {c d : Config} (hs : step p c=some d) :
    1≤opcode p c ∧ opcode p c≤5 := by
  obtain ⟨next,op,t,hl,_,ha,_⟩ := (PNP.BinaryObservation.step_some_iff p c d).mp hs
  have hop := (PNP.BinaryObservation.action_success_iff op c.2).mp (by simp [ha])
  simpa only [opcode,hl,Option.map_some,Option.getD_some] using hop

theorem stepWeight_opcode (p : Program) (c : Config) :
    stepWeight p c=if opcode p c=1 then 3 else if opcode p c=2 then 5 else 1 := by
  unfold opcode stepWeight
  cases lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins => rcases ins with ⟨next,op⟩; rfl

theorem weighted_add (op : Nat) (cs : Counts) :
    weighted (addStep op cs)=(if op=1 then 3 else if op=2 then 5 else 1)+weighted cs := by
  unfold addStep
  split_ifs <;> simp only [weighted] <;> omega

theorem total_add (op : Nat) (cs : Counts) : total (addStep op cs)=total cs+1 := by
  unfold addStep
  split_ifs <;> simp only [total] <;> omega

theorem traceWeight_counts (p : Program) (c : Config) (t : Nat) :
    traceWeight p c t=weighted (counts p c t) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases hs : step p c with
    | none => simp [traceWeight,counts,hs,weighted]
    | some d =>
      simp only [traceWeight,counts,hs,weighted_add,←stepWeight_opcode,ih]

/-- The requested exact weighted operation-count formula. -/
theorem weight_formula (p : Program) (c : Config) (t : Nat) :
    traceWeight p c t=3*(counts p c t).leftSteps+5*(counts p c t).rightSteps+
      (counts p c t).writeSteps := traceWeight_counts p c t

/-- For a successful source trace, the three operation counts sum to its actual
number of source transitions. All non-move successful opcodes are writes. -/
theorem counts_total (p : Program) {c d : Config} {t : Nat}
    (he : Executes (step p) c t d) : total (counts p c t)=t := by
  induction he with
  | refl c => rfl
  | @next c mid d t hs he ih => simp only [counts,hs,total_add,ih]

end PNP.BinaryFramedCounts
