import PNP.BinaryUnpairDriver
import PNP.BinarySquareShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A single concrete three-symbol finite-control machine computes the actual
Nat.unpair projections from a preserved unary source. The n+1 cells of capacity
are explicitly supplied. Source marking/restoration and every trip between the
source and the square-shell record are included in the physical runtime. -/
namespace PNP.BinaryUnaryUnpair
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 4000000

abbrev enter : Nat := PNP.BinaryUnpairDriver.enter
abbrev done : Nat := PNP.BinaryUnpairDriver.done

def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  PNP.BinaryUnpairDriver.programWithExit PNP.BinarySquareShell.core exitRow

def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
def program : Program := programWithExit haltRow

@[simp] theorem program_length (exitRow : List BinaryMachine.Instruction) :
    (programWithExit exitRow).length=101 := by
  simp [programWithExit,PNP.BinarySquareShell.done]

/-- Unary coordinate fields with an explicit blank reserve of total capacity N.
The body-anchor blank is supplied by the surrounding source layout. -/
def payload (N i : Nat) (r : List Symbol) : List Symbol :=
  List.replicate (PNP.SquareShell.walk i).1 (some true)++none::
    (List.replicate (PNP.SquareShell.walk i).2 (some true)++none::
      (List.replicate (N-(PNP.SquareShell.walk i).1-(PNP.SquareShell.walk i).2) none++r))

def initial (n : Nat) (l r : List Symbol) : Config :=
  PNP.BinaryUnpairDriver.initial n l (payload (n+1) 0 r)

def final (n : Nat) (l r : List Symbol) : Config :=
  PNP.BinaryUnpairDriver.final n l (payload (n+1) n r)

/-- Exact layout before computation: the source and three body delimiters are
already prepared, and n+1 reserved cells are all blank. -/
theorem initial_layout (n : Nat) (l r : List Symbol) :
    initial n l r=(enter,l,none,List.replicate n (some true)++none::none::none::
      (List.replicate (n+1) none++r)) := rfl

/-- The numerical output is the original Nat.unpair, not a renumbered inverse. -/
theorem final_layout (n : Nat) (l r : List Symbol) :
    final n l r=(done,l,none,List.replicate n (some true)++none::
      (List.replicate (Nat.unpair n).1 (some true)++none::
        (List.replicate (Nat.unpair n).2 (some true)++none::
          (List.replicate (n+1-(Nat.unpair n).1-(Nat.unpair n).2) none++r)))) := by
  simp only [final,PNP.BinaryUnpairDriver.final,payload,PNP.SquareShell.walk_eq_unpair]

/-- Every loop boundary has spare space for the next counted successor. -/
theorem body_execution (n i : Nat) (sl r : List Symbol) (hi : i<n) :
    Executes (step (PNP.BinaryTableAssembly.source PNP.BinarySquareShell.core 1))
      (0,sl,none,payload (n+1) i r)
      (PNP.BinarySquareShell.cost (PNP.SquareShell.walk i).1 (PNP.SquareShell.walk i).2)
      (PNP.BinarySquareShell.core.length,sl,none,payload (n+1) (i+1) r) := by
  have hs := PNP.SquareShell.coordinate_sum_le i
  have h := PNP.BinarySquareShell.advances []
    (PNP.SquareShell.walk i).1 (PNP.SquareShell.walk i).2 (n+1) sl r (by omega)
  simpa only [PNP.BinarySquareShell.source_core,PNP.BinarySquareShell.core_length,
    payload,PNP.SquareShell.walk_succ,Prod.mk.eta,PNP.BinaryUnaryRecord.record,
    PNP.BinarySquareShell.enter] using h

def bodyCost (i : Nat) : Nat :=
  PNP.BinarySquareShell.cost (PNP.SquareShell.walk i).1 (PNP.SquareShell.walk i).2

/-- The exact runtime is a sum of actual body costs and charged driver travel. -/
def cost (n : Nat) : Nat :=
  PNP.BinaryUnpairDriver.remainingCost n bodyCost 0 n+1

/-- The complete fixed finite table performs n physical square-shell iterations,
restores its source, and returns both unary projections at the original anchor. -/
theorem unpairs (exitRow : List BinaryMachine.Instruction) (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (initial n l r) (cost n) (final n l r) := by
  exact PNP.BinaryUnpairDriver.iterates PNP.BinarySquareShell.core exitRow n
    (fun i => payload (n+1) i r) bodyCost
    (fun i hi sl => body_execution n i sl r hi) l

/-- The supplied workspace remains sufficient at every iteration, including the
final result. Its complement is explicitly all blank rather than hidden scratch. -/
theorem coordinate_capacity (n i : Nat) (hi : i≤n) :
    (PNP.SquareShell.walk i).1+(PNP.SquareShell.walk i).2≤n := by
  have h := PNP.SquareShell.coordinate_sum_le i
  omega

private theorem bodyCost_le (n i : Nat) (hi : i<n) : bodyCost i≤20*(n+3)^2 := by
  have hs := PNP.SquareShell.coordinate_sum_le i
  calc
    bodyCost i ≤ 20*((PNP.SquareShell.walk i).1+(PNP.SquareShell.walk i).2+3)^2 :=
      PNP.BinarySquareShell.quadratic_bound _ _
    _ ≤ 20*(n+3)^2 := by gcongr; omega

/-- A coarse cubic bound on actual moves/writes, including all head travel. -/
theorem cubic_bound (n : Nat) : cost n≤24*(n+3)^3 := by
  have h := PNP.BinaryUnpairDriver.totalCost_le n bodyCost (20*(n+3)^2)
    (fun i hi => bodyCost_le n i hi)
  change cost n≤_ at h
  calc
    cost n ≤ n*(2*n+4+20*(n+3)^2)+3*n+3 := h
    _ ≤ 24*(n+3)^3 := by nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

@[simp] theorem final_halts (n : Nat) (l r : List Symbol) :
    step program (final n l r)=none := rfl

@[simp] theorem final_output (n : Nat) (l r : List Symbol) :
    haltOutput program (final n l r)=none := rfl

/-- Exact bounded evaluation reaches the projection fields at the proved count. -/
theorem exact_runtime (n fuel : Nat) (l r : List Symbol) (hf : cost n≤fuel) :
    boundedRun program fuel (initial n l r)=(final n l r,cost n) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (unpairs haltRow n l r) (final_halts n l r) fuel hf

/-- The cubic budget is enough for every unary input, including zero. -/
theorem bounded_runtime (n : Nat) (l r : List Symbol) :
    boundedRun program (24*(n+3)^3) (initial n l r)=(final n l r,cost n) :=
  exact_runtime n _ l r (cubic_bound n)

/-- Count-preserving execution in Mathlib's ordinary three-symbol TM0 model. -/
theorem actual_moves_with_exit (exitRow : List BinaryMachine.Instruction) (n : Nat)
    (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExit exitRow))) (toConfig (initial n l r))
      (cost n) (toConfig (final n l r)) :=
  executes_toTM0 _ (unpairs exitRow n l r)

def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial n l r))
      (cost n) (toConfig (final n l r)) := by
  simpa [program] using actual_moves_with_exit haltRow n l r

end PNP.BinaryUnaryUnpair
