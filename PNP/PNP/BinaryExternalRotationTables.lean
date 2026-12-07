import PNP.ExternalInitializerBlocks
import PNP.BinaryMovingPacketRotationCore

/-!
# Packet-Rotation Branch Tables in the Initializer Program (`PNP.BinaryExternalRotationTables`)

This module names the per-symbol (`b ∈ {0, 1, 2}`) left- and right-rotation
block sublists (`leftBranch b`, `rightBranch b`) installed inside
`ExternalInitializerCandidate.blocks` (with the initializer's own return labels
`"rotate.back"` and `"ready"`) and proves their membership in `blocks`
(`left_branch_mem`, `right_branch_mem`).

**Scope boundary:** These definitions only name literal sublists already
present in `ExternalInitializerCandidate.blocks`; they modify no instruction
and prove no execution traces (those live in `BinaryExternalRotationLeft` and
`BinaryExternalRotationRight`).
-/
namespace PNP.BinaryExternalRotationTables
open PNP.BinaryMachine
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.SelectedDispatchCandidate (Block)
open PNP.ExternalInitializerBlocks
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 4000000

/-- Every tape symbol `s : Symbol` encodes into `{0, 1, 2}` (`< 3`). -/
@[simp] theorem symbol_lt_three (s : Symbol) : Encodable.encode s<3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- The block sublist implementing one left packet rotation past displaced
symbol tag `b ∈ {0, 1, 2}` inside the initializer program, returning to
`"rotate.back"`. -/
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

/-- The block sublist implementing one right packet rotation past displaced
symbol tag `b ∈ {0, 1, 2}` inside the initializer program, returning to
`"ready"`. -/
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

/-- Every block of `leftBranch b` (`b < 3`) is installed in
`ExternalInitializerCandidate.blocks`. -/
theorem left_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈leftBranch b) : a∈blocks := by
  apply left_mem a
  change a∈[_]++(List.range 3).flatMap leftBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

/-- Every block of `rightBranch b` (`b < 3`) is installed in
`ExternalInitializerCandidate.blocks`. -/
theorem right_branch_mem (b : Nat) (hb : b<3) (a : Block) (ha : a∈rightBranch b) : a∈blocks := by
  apply right_mem a
  change a∈_++(List.range 3).flatMap rightBranch
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,ha⟩)

end PNP.BinaryExternalRotationTables
