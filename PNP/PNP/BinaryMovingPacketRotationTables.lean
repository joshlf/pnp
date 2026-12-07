import PNP.MovingPacketBlocks
import PNP.BinaryMovingPacketRotationCore

/-!
# Moving-Packet Rotation Block Tables

Names the literal block sublists (`leftBranch b` and `rightBranch b` for each
tape symbol encoding `b < 3`) that implement single-cell left and right packet
rotations inside `PNP.MovingPacketCandidate.blocks`, and proves their membership
in the candidate block list without altering any instruction.
-/
namespace PNP.BinaryMovingPacketRotationTables
open PNP.BinaryMachine PNP.MovingPacketCandidate
open PNP.SelectedDispatchCandidate (Block)
open PNP.MovingPacketBlocks
set_option maxHeartbeats 4000000

/-- Every three-symbol tape cell `s : Symbol` encodes to a natural number
strictly less than `3`. -/
@[simp] theorem symbol_lt_three (s : Symbol) : Encodable.encode s<3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Literal block sublist for shifting the packet one cell to the left while
carrying the displaced simulated tape symbol encoded by `b`, ending with a
return jump to `"dispatch"`. -/
def leftBranch (b : Nat) : List Block :=
  let p := "L"++toString b
  [ jump (p++".advance") (p++".skip") 2,
    node (p++".skip") [ref (p++".data") 2,badRef,badRef] ] ++
  copyOne (p++".data") 1 [some (p++".data"),some (p++".del"),some (p++".data")] ++
  copyOne (p++".del") 1 [some (p++".fuel"),none,none] ++
  copyOne (p++".fuel") 1 [some (p++".end"),some (p++".fuel"),some (p++".fuel")] ++
  [ node (p++".end") [badRef,ref (p++".writeFence") 1,badRef],
    jump (p++".writeFence") (p++".toOldEnd") 4,
    jump (p++".toOldEnd") (p++".oldHead") 2,
    jump (p++".oldHead") (p++".retStart") (b+3),
    jump (p++".retStart") (p++".retFence") 1,
    node (p++".retFence") [badRef,ref (p++".retDel") 1,badRef],
    node (p++".retDel") [ref (p++".retFuel") 1,badRef,badRef],
    node (p++".retFuel") [ref (p++".retSep") 1,ref (p++".retFuel") 1,ref (p++".retFuel") 1],
    node (p++".retSep") [badRef,ref (p++".retData") 1,badRef],
    node (p++".retData") [ref (p++".retData") 1,ref (p++".finish") 3,ref (p++".retData") 1],
    jump (p++".finish") "dispatch" 1 ]

/-- Literal block sublist for shifting the packet one cell to the right while
carrying the displaced simulated tape symbol encoded by `b`, ending with a
return jump to `"dispatch"`. -/
def rightBranch (b : Nat) : List Block :=
  let p := "R"++toString b
  [ jump ("R.back"++toString b) (p++".skip") 1,
    jump (p++".skip") (p++".del") 1 ] ++
  copyOne (p++".del") 2 [some (p++".fuel"),none,none] ++
  copyOne (p++".fuel") 2 [some (p++".sep"),some (p++".fuel"),some (p++".fuel")] ++
  copyOne (p++".sep") 2 [none,some (p++".data"),none] ++
  copyOne (p++".data") 2 [some (p++".data"),none,some (p++".data")]
    [badRef,ref (p++".first") 2,badRef] ++
  [ jump (p++".first") (p++".back") 3,
    jump (p++".back") (p++".head") 1,
    jump (p++".head") "dispatch" (b+3) ]

/-- For every symbol code `b < 3`, every block in `leftBranch b` is literally a
member of `MovingPacketCandidate.blocks`. -/
theorem left_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈leftBranch b) : a∈blocks := by
  apply left_mem a
  change a∈[_]++(List.range 3).flatMap leftBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

/-- For every symbol code `b < 3`, every block in `rightBranch b` is literally a
member of `MovingPacketCandidate.blocks`. -/
theorem right_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈rightBranch b) : a∈blocks := by
  apply right_mem a
  change a∈_++(List.range 3).flatMap rightBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

end PNP.BinaryMovingPacketRotationTables
