import PNP.BinaryUnpairDriver
import PNP.BinarySquareShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Concrete three-symbol unary `Nat.unpair` machine

This module instantiates `PNP.BinaryUnpairDriver` with `PNP.BinarySquareShell.core`
to build a single fixed 101-state, three-symbol finite-control Turing machine
that computes both projections of Mathlib's `Nat.unpair n` in unary while
preserving its unary source `1^n`.

Given an anchored tape layout with `n + 1` explicitly supplied blank cells of
workspace (`initial_layout`), the machine performs `n` square-shell successor
iterations, restores the source `1^n`, and halts at the original anchor with
`(Nat.unpair n).1` and `(Nat.unpair n).2` written in unary (`final_layout`).
All source marking, restoration, body execution, and travel between the source
and the square-shell record are charged in `cost n`, bounded cubically by
`24 * (n + 3)^3`.
-/
namespace PNP.BinaryUnaryUnpair
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 4000000

/-- Entry state index inherited from `PNP.BinaryUnpairDriver` (`0`). -/
abbrev enter : Nat := PNP.BinaryUnpairDriver.enter
/-- Caller-owned exit state index inherited from `PNP.BinaryUnpairDriver` (`8`). -/
abbrev done : Nat := PNP.BinaryUnpairDriver.done

/-- Composable 101-state unpairing table obtained by linking the iteration
driver with `PNP.BinarySquareShell.core` and a caller-supplied `exitRow`. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  PNP.BinaryUnpairDriver.programWithExit PNP.BinarySquareShell.core exitRow

/-- Default halting row `(0, 0)` on all three tape symbols. -/
def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
/-- Standalone halting unary `Nat.unpair` program. -/
def program : Program := programWithExit haltRow

/-- Every instantiation of `programWithExit` has exactly 101 states. -/
@[simp] theorem program_length (exitRow : List BinaryMachine.Instruction) :
    (programWithExit exitRow).length=101 := by
  simp [programWithExit,PNP.BinarySquareShell.done]

/-- Unary coordinate fields for iteration `i` of `PNP.SquareShell.walk` together
with an explicit blank reserve of total capacity `N` and exterior suffix `r`.
The leading body-anchor blank is supplied by the surrounding source layout. -/
def payload (N i : Nat) (r : List Symbol) : List Symbol :=
  List.replicate (PNP.SquareShell.walk i).1 (some true)++none::
    (List.replicate (PNP.SquareShell.walk i).2 (some true)++none::
      (List.replicate (N-(PNP.SquareShell.walk i).1-(PNP.SquareShell.walk i).2) none++r))

/-- Initial unpairing configuration for input `n`: source `1^n` followed by
zeroed coordinates (`walk 0 = (0, 0)`) and `n + 1` reserved blank cells. -/
def initial (n : Nat) (l r : List Symbol) : Config :=
  PNP.BinaryUnpairDriver.initial n l (payload (n+1) 0 r)

/-- Final unpairing configuration for input `n`: preserved source `1^n` followed
by the `n`-th square-shell walk coordinates and remaining reserve blanks. -/
def final (n : Nat) (l r : List Symbol) : Config :=
  PNP.BinaryUnpairDriver.final n l (payload (n+1) n r)

/-- Exact tape layout before computation: the source `1^n` and three body
delimiters are already in place, followed by `n + 1` explicit blank cells and
the untouched exterior suffix `r`. -/
theorem initial_layout (n : Nat) (l r : List Symbol) :
    initial n l r=(enter,l,none,List.replicate n (some true)++none::none::none::
      (List.replicate (n+1) none++r)) := rfl

/-- Exact tape layout after computation: the output fields hold the actual
`Nat.unpair n` projections (not a renumbered pairing inverse), with the
remaining `n + 1 - (Nat.unpair n).1 - (Nat.unpair n).2` workspace cells left
blank before `r`. -/
theorem final_layout (n : Nat) (l r : List Symbol) :
    final n l r=(done,l,none,List.replicate n (some true)++none::
      (List.replicate (Nat.unpair n).1 (some true)++none::
        (List.replicate (Nat.unpair n).2 (some true)++none::
          (List.replicate (n+1-(Nat.unpair n).1-(Nat.unpair n).2) none++r)))) := by
  simp only [final,PNP.BinaryUnpairDriver.final,payload,PNP.SquareShell.walk_eq_unpair]

/-- Single body execution step for iteration `i < n`: because
`(walk i).1 + (walk i).2 ≤ i < n`, the `n + 1` reserve has spare capacity for
`BinarySquareShell.core` to advance `payload (n + 1) i r` to
`payload (n + 1) (i + 1) r` without disturbing the left source context `sl`. -/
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

/-- Exact transition count of the `i`-th square-shell successor call. -/
def bodyCost (i : Nat) : Nat :=
  PNP.BinarySquareShell.cost (PNP.SquareShell.walk i).1 (PNP.SquareShell.walk i).2

/-- Exact total physical runtime of the unpairing machine on input `n`,
summing all `n` body costs and all driver travel and source restoration. -/
def cost (n : Nat) : Nat :=
  PNP.BinaryUnpairDriver.remainingCost n bodyCost 0 n+1

/-- The fixed 101-state table executes `n` square-shell iterations, restores
its unary source `1^n`, and returns both unary `Nat.unpair n` projections at
the original anchor in exactly `cost n` transitions. -/
theorem unpairs (exitRow : List BinaryMachine.Instruction) (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (initial n l r) (cost n) (final n l r) := by
  exact PNP.BinaryUnpairDriver.iterates PNP.BinarySquareShell.core exitRow n
    (fun i => payload (n+1) i r) bodyCost
    (fun i hi sl => body_execution n i sl r hi) l

/-- The supplied `n + 1` workspace cells remain sufficient at every iteration
`i ≤ n`, including the final result, leaving its unused complement explicitly
blank rather than hidden scratch. -/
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

/-- Coarse cubic upper bound `cost n ≤ 24 * (n + 3)^3` on actual moves and
writes, including all head travel and source restoration. -/
theorem cubic_bound (n : Nat) : cost n≤24*(n+3)^3 := by
  have h := PNP.BinaryUnpairDriver.totalCost_le n bodyCost (20*(n+3)^2)
    (fun i hi => bodyCost_le n i hi)
  change cost n≤_ at h
  calc
    cost n ≤ n*(2*n+4+20*(n+3)^2)+3*n+3 := h
    _ ≤ 24*(n+3)^3 := by nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

/-- The standalone `program` halts immediately at `final n l r`. -/
@[simp] theorem final_halts (n : Nat) (l r : List Symbol) :
    step program (final n l r)=none := rfl

/-- Because the final head sits on the anchor blank `none`, `haltOutput` is
`none` (this machine produces its output on tape rather than as a Boolean halt bit). -/
@[simp] theorem final_output (n : Nat) (l r : List Symbol) :
    haltOutput program (final n l r)=none := rfl

/-- Exact bounded evaluation reaches `final n l r` in `cost n` steps for any
fuel `≥ cost n`. -/
theorem exact_runtime (n fuel : Nat) (l r : List Symbol) (hf : cost n≤fuel) :
    boundedRun program fuel (initial n l r)=(final n l r,cost n) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (unpairs haltRow n l r) (final_halts n l r) fuel hf

/-- The uniform cubic budget `24 * (n + 3)^3` suffices for every unary input `n`,
including `n = 0`. -/
theorem bounded_runtime (n : Nat) (l r : List Symbol) :
    boundedRun program (24*(n+3)^3) (initial n l r)=(final n l r,cost n) :=
  exact_runtime n _ l r (cubic_bound n)

/-- Count-preserving execution of `programWithExit exitRow` in Mathlib's
three-symbol `Turing.TM0` model. -/
theorem actual_moves_with_exit (exitRow : List BinaryMachine.Instruction) (n : Nat)
    (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExit exitRow))) (toConfig (initial n l r))
      (cost n) (toConfig (final n l r)) :=
  executes_toTM0 _ (unpairs exitRow n l r)

/-- Natural-number encoding of the standalone unpairing table `program`. -/
def code : Nat := Encodable.encode program
/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Count-preserving `Turing.TM0` execution for the machine decoded from `code`. -/
theorem code_actual_moves (n : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (initial n l r))
      (cost n) (toConfig (final n l r)) := by
  simpa [program] using actual_moves_with_exit haltRow n l r

end PNP.BinaryUnaryUnpair
