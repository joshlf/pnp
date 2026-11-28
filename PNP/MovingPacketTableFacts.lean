import PNP.MovingPacketCandidate
import PNP.DispatchTableMetadata
import Mathlib.Tactic.IntervalCases

/-!
# Moving-Packet Simulator Table Metadata Facts

Verifies the concrete finite table dimensions of
`PNP.MovingPacketCandidate.blocks` and `PNP.MovingPacketCandidate.program`:
`273` blocks, `2,917` total control states, and pairwise distinct block names
(`names_nodup`). All list generation happens at Lean elaboration time and adds
no runtime transitions to the machine.
-/
namespace PNP.MovingPacketTableFacts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
open PNP.MovingPacketCandidate
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- `MovingPacketCandidate.blocks` consists of exactly `273` named blocks. -/
@[simp] theorem block_count : PNP.MovingPacketCandidate.blocks.length=273 := by rfl

/-- The sum of all block body lengths across `MovingPacketCandidate.blocks` is `2,917`. -/
@[simp] theorem source_rows : offset PNP.MovingPacketCandidate.blocks=2917 := by
  simp [offset,PNP.MovingPacketCandidate.blocks,fuelBlocks,leftBlocks,rightBlocks,
    copyOne,jump,node,block,List.range_succ,PNP.SelectedDispatchCandidate.program,
    PNP.BinaryCounter.programWithExits]

/-- The rendered simulator `MovingPacketCandidate.program` has exactly `2,917` states. -/
@[simp] theorem program_length : PNP.MovingPacketCandidate.program.length=2917 := by
  change (PNP.MovingPacketCandidate.blocks.flatMap (render PNP.MovingPacketCandidate.blocks)).length=_
  rw [rendered_length,source_rows]

/-- All `273` block names in `MovingPacketCandidate.blocks` are pairwise distinct. -/
theorem names_nodup : (PNP.MovingPacketCandidate.blocks.map Block.name).Nodup := by decide

end PNP.MovingPacketTableFacts
