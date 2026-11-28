import PNP.ExternalInitializerBlocks
import PNP.BinaryBooleanize
import PNP.ExternalInitializerBounds

/-! Linking the ordinary-input initializer and the Booleanized prepared kernel.
Only the initializer's empty ready port is replaced. -/
namespace PNP.BinaryExternalBaselineAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.SelectedDispatchCandidate (address)
open PNP.ExternalInitializerCandidate
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

@[simp] theorem ready_address : address blocks "ready"=480 := rfl
@[simp] theorem reject_address : address blocks "rejectHalt"=482 := rfl
@[simp] theorem kernel_address : address baselineBlocks "kernel"=484 := rfl
@[simp] theorem ready_empty : program[480]?=some [] := rfl

def initPrefix : Program := program.set 480 [(484,3),(484,4),(484,5)]

@[simp] theorem initPrefix_length : initPrefix.length=484 := by
  simp [initPrefix,PNP.ExternalInitializerTableFacts.program_length]

/-- Exact equality of the literal assembly with a one-port patch followed by
ordinary relocation. No source row, instruction, or action is replaced elsewhere. -/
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
