import PNP.ExternalInitializerCandidate
import PNP.DispatchTableMetadata
import Mathlib.Tactic.IntervalCases

/-!
Kernel-checked finite table-size and name-uniqueness facts for the concrete
external initializer (`ExternalInitializerCandidate.blocks` / `program`) and
its composed baseline simulator (`baselineBlocks` / `baselineProgram`).
-/
namespace PNP.ExternalInitializerTableFacts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The standalone external initializer assembly contains exactly 372 blocks. -/
@[simp] theorem block_count : PNP.ExternalInitializerCandidate.blocks.length=372 := by rfl

/-- The source rows of `ExternalInitializerCandidate.blocks` total 484 rows. -/
@[simp] theorem source_rows : offset PNP.ExternalInitializerCandidate.blocks=484 := by rfl

/-- The rendered standalone initializer `program` has exactly 484 rows. -/
@[simp] theorem program_length : PNP.ExternalInitializerCandidate.program.length=484 := by
  change (PNP.ExternalInitializerCandidate.blocks.flatMap (render PNP.ExternalInitializerCandidate.blocks)).length=_
  rw [rendered_length,source_rows]

/-- All 372 block names in `ExternalInitializerCandidate.blocks` are pairwise distinct. -/
theorem names_nodup : (PNP.ExternalInitializerCandidate.blocks.map Block.name).Nodup := by decide

/-- The composed baseline simulator assembly contains exactly 373 blocks. -/
@[simp] theorem baseline_block_count : PNP.ExternalInitializerCandidate.baselineBlocks.length=373 := by rfl

/-- The source rows of `ExternalInitializerCandidate.baselineBlocks` total 3402 rows. -/
@[simp] theorem baseline_source_rows : offset PNP.ExternalInitializerCandidate.baselineBlocks=3402 := by rfl

/-- The rendered composed `baselineProgram` has exactly 3402 rows. -/
@[simp] theorem baseline_program_length : PNP.ExternalInitializerCandidate.baselineProgram.length=3402 := by
  change (PNP.ExternalInitializerCandidate.baselineBlocks.flatMap (render PNP.ExternalInitializerCandidate.baselineBlocks)).length=_
  rw [rendered_length,baseline_source_rows]

/-- All 373 block names in `ExternalInitializerCandidate.baselineBlocks` are pairwise distinct. -/
theorem baseline_names_nodup : (PNP.ExternalInitializerCandidate.baselineBlocks.map Block.name).Nodup := by decide

end PNP.ExternalInitializerTableFacts
