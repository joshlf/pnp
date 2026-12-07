import PNP.ExternalInitializerBlocks
import PNP.BinaryBooleanize
import PNP.ExternalInitializerBounds

/-!
# Baseline Table Split Between Initializer and Booleanized Kernel (`PNP.BinaryExternalBaselineTable`)

This module establishes the structural table identity (`baseline_split`) for
`ExternalInitializerCandidate.baselineProgram`: it equals `initPrefix` (the
484-row initializer program with only its empty `"ready"` port at row `480`
patched to jump to row `484` while preserving the symbol under the head)
followed by `relocate 484 (booleanize MovingPacketCandidate.program)`.

**Scope boundary:** This module verifies only the static table layout and
concrete block addresses (`480`, `482`, `484`); execution transport across the
split lives in `BinaryExternalBaselineAssembly`.
-/
namespace PNP.BinaryExternalBaselineAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.SelectedDispatchCandidate (address)
open PNP.ExternalInitializerCandidate
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Concrete address of the initializer's `"ready"` port in `blocks` (`480`). -/
@[simp] theorem ready_address : address blocks "ready"=480 := rfl

/-- Concrete address of the initializer's `"rejectHalt"` state in `blocks` (`482`). -/
@[simp] theorem reject_address : address blocks "rejectHalt"=482 := rfl

/-- Concrete start address of the relocated `"kernel"` block in
`baselineBlocks` (`484`). -/
@[simp] theorem kernel_address : address baselineBlocks "kernel"=484 := rfl

/-- In the unpatched initializer `program`, row `480` (`"ready"`) is genuinely
empty (`[]`). -/
@[simp] theorem ready_empty : program[480]?=some [] := rfl

/-- The 484-row initializer prefix obtained by patching only row `480`
(`"ready"`) to transfer control to row `484` (`"kernel"`) via a
symbol-preserving write (`3`, `4`, or `5`). -/
def initPrefix : Program := program.set 480 [(484,3),(484,4),(484,5)]

/-- `initPrefix` has the same length (`484`) as `program`. -/
@[simp] theorem initPrefix_length : initPrefix.length=484 := by
  simp [initPrefix,PNP.ExternalInitializerTableFacts.program_length]

/-- Exact table split: `baselineProgram` equals `initPrefix` appended with the
484-shifted Booleanized moving-packet kernel, leaving every other row of both
components untouched. -/
theorem baseline_split : baselineProgram=initPrefix ++ relocate 484
    (booleanize PNP.MovingPacketCandidate.program) := by
  unfold baselineProgram baselineBlocks
  rw [List.flatMap_append]
  apply congrArg₂ List.append
  · decide
  · change PNP.BinarySubroutineComposition.relocate (address baselineBlocks "kernel")
      (booleanize PNP.MovingPacketCandidate.program) ++ [] = _
    rw [kernel_address,List.append_nil]

end PNP.BinaryExternalBaselineAssembly
