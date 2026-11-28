import PNP.ExternalInitializerCandidate
import PNP.DispatchTableMetadata
import Mathlib.Tactic.IntervalCases

/-! Kernel-checked finite metadata for the literal external initializer. -/
namespace PNP.ExternalInitializerTableFacts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

@[simp] theorem block_count : PNP.ExternalInitializerCandidate.blocks.length=372 := by rfl
@[simp] theorem source_rows : offset PNP.ExternalInitializerCandidate.blocks=484 := by rfl
@[simp] theorem program_length : PNP.ExternalInitializerCandidate.program.length=484 := by
  change (PNP.ExternalInitializerCandidate.blocks.flatMap (render PNP.ExternalInitializerCandidate.blocks)).length=_
  rw [rendered_length,source_rows]
theorem names_nodup : (PNP.ExternalInitializerCandidate.blocks.map Block.name).Nodup := by decide
@[simp] theorem baseline_block_count : PNP.ExternalInitializerCandidate.baselineBlocks.length=373 := by rfl
@[simp] theorem baseline_source_rows : offset PNP.ExternalInitializerCandidate.baselineBlocks=3402 := by rfl
@[simp] theorem baseline_program_length : PNP.ExternalInitializerCandidate.baselineProgram.length=3402 := by
  change (PNP.ExternalInitializerCandidate.baselineBlocks.flatMap (render PNP.ExternalInitializerCandidate.baselineBlocks)).length=_
  rw [rendered_length,baseline_source_rows]
theorem baseline_names_nodup : (PNP.ExternalInitializerCandidate.baselineBlocks.map Block.name).Nodup := by decide

end PNP.ExternalInitializerTableFacts
