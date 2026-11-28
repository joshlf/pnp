import PNP.ExternalInitializerBlocks
import PNP.BinaryMovingPacketRotationCore

/-! Reinstantiation in the initializer table: all installed instruction lookups
are proved in this containing program, including its changed return labels.

 Source block membership for the literal packet rotations. These definitions
only name sublists of the supplied finite candidate; they change no instruction. -/
namespace PNP.BinaryExternalRotationTables
open PNP.BinaryMachine
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.SelectedDispatchCandidate (Block)
open PNP.ExternalInitializerBlocks
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 4000000

@[simp] theorem symbol_lt_three (s : Symbol) : Encodable.encode s<3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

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
    jump (p++".finish") "rotate.back" 1 ]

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
    jump (p++".head") "ready" (b+3) ]

theorem left_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈leftBranch b) : a∈blocks := by
  apply left_mem a
  change a∈[_]++(List.range 3).flatMap leftBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

theorem right_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈rightBranch b) : a∈blocks := by
  apply right_mem a
  change a∈_++(List.range 3).flatMap rightBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

end PNP.BinaryExternalRotationTables
