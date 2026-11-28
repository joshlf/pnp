import PNP.MovingPacketCandidate
import PNP.DispatchTableMetadata
import Mathlib.Tactic.IntervalCases

/-! Checked finite metadata for the literal moving-packet program. Names and
list generation are construction-time data, not extra machine operations. -/
namespace PNP.MovingPacketTableFacts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
open PNP.MovingPacketCandidate
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

@[simp] theorem block_count : PNP.MovingPacketCandidate.blocks.length=273 := by rfl

@[simp] theorem source_rows : offset PNP.MovingPacketCandidate.blocks=2917 := by
  simp [offset,PNP.MovingPacketCandidate.blocks,fuelBlocks,leftBlocks,rightBlocks,
    copyOne,jump,node,block,List.range_succ,PNP.SelectedDispatchCandidate.program,
    PNP.BinaryCounter.programWithExits]

@[simp] theorem program_length : PNP.MovingPacketCandidate.program.length=2917 := by
  change (PNP.MovingPacketCandidate.blocks.flatMap (render PNP.MovingPacketCandidate.blocks)).length=_
  rw [rendered_length,source_rows]

theorem names_nodup : (PNP.MovingPacketCandidate.blocks.map Block.name).Nodup := by decide

end PNP.MovingPacketTableFacts
