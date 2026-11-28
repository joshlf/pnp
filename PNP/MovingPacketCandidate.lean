import PNP.BinarySelectedDispatch
import PNP.BinaryCounter

/-!
UNVERIFIED CANDIDATE for joshlf/pnp
f6ad70004bf87a54e4265a69a95b5c8820a43c0c.

All strings and finite-list generation below construct one finite table.
They are not operations performed by the target machine.
No new theorem or axiom is asserted in this file.
-/
namespace PNP.MovingPacketCandidate
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref block address render)

abbrev Row := List Instruction

def ref (n : String) (op : Nat) : Ref := (n,0,op)
def badRef : Ref := ref "bad" 0

def node (n : String) (row : List Ref) : Block :=
  block n [[]] [(0,row)]

def jump (n target : String) (op : Nat) : Block :=
  node n (List.replicate 3 (ref target op))

def preserve (target : String) : List Ref :=
  (List.range 3).map fun b => ref target (b+3)

/-- Copy a source cell one place in direction dir, then advance to the
next source cell in the opposite direction. Exactly four transitions.
A missing target uses the supplied direct branch instead. -/
def copyOne (n : String) (dir : Nat) (targets : List (Option String))
    (other : List Ref := List.replicate 3 badRef) : List Block :=
  (List.range 3).flatMap (fun b =>
    match (targets[b]?).join with
    | none => []
    | some next =>
      let z := toString b
      [ jump (n++".w"++z) (n++".r"++z) (b+3),
        jump (n++".r"++z) (n++".k"++z) (3-dir),
        jump (n++".k"++z) next (3-dir) ]) ++
  [node n ((List.range 3).map fun b =>
    match (targets[b]?).join with
    | none => (other[b]?).getD badRef
    | some _ => ref (n++".w"++toString b) dir)]

/-- Rotate the entire protected payload right across the next target cell. -/
def rightBlocks (out : String) : List Block :=
  [ jump "R.enter" "R.mark" 2,
    node "R.mark" [ref "R.advance" 4,badRef,badRef],
    jump "R.advance" "R.scanD" 2,
    node "R.scanD" [ref "R.scanD" 2,ref "R.cross" 2,ref "R.scanD" 2],
    node "R.cross" [ref "R.scanFuel" 2,badRef,badRef],
    node "R.scanFuel" [ref "R.end" 2,ref "R.scanFuel" 2,ref "R.scanFuel" 2],
    node "R.end" [badRef,ref "R.capture" 2,badRef],
    node "R.capture" ((List.range 3).map fun b => ref ("R.back"++toString b) 4) ] ++
  (List.range 3).flatMap (fun b =>
    let p := "R"++toString b
    [ jump ("R.back"++toString b) (p++".skip") 1,
      jump (p++".skip") (p++".del") 1 ] ++
    copyOne (p++".del") 2 [some (p++".fuel"),none,none] ++
    copyOne (p++".fuel") 2
      [some (p++".sep"),some (p++".fuel"),some (p++".fuel")] ++
    copyOne (p++".sep") 2 [none,some (p++".data"),none] ++
    copyOne (p++".data") 2 [some (p++".data"),none,some (p++".data")]
      [badRef,ref (p++".first") 2,badRef] ++
    [ jump (p++".first") (p++".back") 3,
      jump (p++".back") (p++".head") 1,
      jump (p++".head") out (b+3) ])

/-- Rotate the entire protected payload left, preserving the old target
head at the front of the resulting right target tape. -/
def leftBlocks (out : String) : List Block :=
  [node "L.enter" ((List.range 3).map fun b => ref ("L"++toString b++".advance") 4)] ++
  (List.range 3).flatMap (fun b =>
    let p := "L"++toString b
    [ jump (p++".advance") (p++".skip") 2,
      node (p++".skip") [ref (p++".data") 2,badRef,badRef] ] ++
    copyOne (p++".data") 1
      [some (p++".data"),some (p++".del"),some (p++".data")] ++
    copyOne (p++".del") 1 [some (p++".fuel"),none,none] ++
    copyOne (p++".fuel") 1
      [some (p++".end"),some (p++".fuel"),some (p++".fuel")] ++
    [ node (p++".end") [badRef,ref (p++".writeFence") 1,badRef],
      jump (p++".writeFence") (p++".toOldEnd") 4,
      jump (p++".toOldEnd") (p++".oldHead") 2,
      jump (p++".oldHead") (p++".retStart") (b+3),
      jump (p++".retStart") (p++".retFence") 1,
      node (p++".retFence") [badRef,ref (p++".retDel") 1,badRef],
      node (p++".retDel") [ref (p++".retFuel") 1,badRef,badRef],
      node (p++".retFuel")
        [ref (p++".retSep") 1,ref (p++".retFuel") 1,ref (p++".retFuel") 1],
      node (p++".retSep") [badRef,ref (p++".retData") 1,badRef],
      node (p++".retData")
        [ref (p++".retData") 1,ref (p++".finish") 3,ref (p++".retData") 1],
      jump (p++".finish") out 1 ])

/-- Visit the actual counter, then return to the same target-head cell.
The leftmost dispatcher delimiter is temporarily marked, then restored. -/
def fuelBlocks (p pos zero : String) : List Block :=
  [ jump (p++".enter") (p++".mark") 2,
    node (p++".mark") [ref (p++".advance") 4,badRef,badRef],
    jump (p++".advance") (p++".scan") 2,
    node (p++".scan")
      [ref (p++".scan") 2,ref (p++".counter") 2,ref (p++".scan") 2],
    block (p++".counter") (PNP.BinaryCounter.programWithExits [] [])
      [(6,List.replicate 3 (ref (p++".yesSep") 1)),
       (7,List.replicate 3 (ref (p++".noSep") 1))] ] ++
  [("yes",pos),("no",zero)].flatMap (fun choice =>
    let k := p++"."++choice.1
    [ node (k++"Sep") [badRef,ref (k++"Data") 1,badRef],
      node (k++"Data")
        [ref (k++"Data") 1,ref (k++"Head") 3,ref (k++"Data") 1],
      jump (k++"Head") choice.2 1 ])

def actionEntry (op : Nat) : String :=
  if op=1 then "L.enter"
  else if op=2 then "R.enter"
  else "write"++toString (op-3)

/-- Patch only the standalone dispatcher's already-proved empty public ports.
The patches are global references; caller rows are not passed through its
public-exit relocation interface. -/
def blocks : List Block :=
  [block "dispatch" PNP.SelectedDispatchCandidate.program
    ([(2602,preserve "fail"),(2603,preserve "false"),(2604,preserve "true")] ++
     (List.range 5).map (fun i =>
       (2605+i,preserve ("F"++toString (i+1)++".enter"))))] ++
  (List.range 5).flatMap (fun i =>
    fuelBlocks ("F"++toString (i+1)) (actionEntry (i+1)) "fail") ++
  leftBlocks "dispatch" ++ rightBlocks "dispatch" ++
  (List.range 3).map (fun b => jump ("write"++toString b) "dispatch" (b+3)) ++
  [block "fail" [[]],
   block "false" [[(0,0),(0,0),(0,0)]],
   block "true" [[(0,0),(0,0),(0,0)]],
   block "bad" [[]]]

def program : Program := blocks.flatMap (render blocks)
def code : Nat := Encodable.encode program

/-- Fixed-width dispatcher data, two false-bit fences, and the ordinary
blank-delimited binary counter representation. -/
def payload (e q M : Nat) (fuel : Word) : List Symbol :=
  PNP.SelectedDispatchCandidate.store e q (M-q) [] ++
  [some false,none] ++ fuel.map some ++ [none,some false]

/-- Removing the payload recovers the simulated target tape. -/
def embed (label e M : Nat) (fuel : Word) (c : Config) : Config :=
  (label,c.2.1,c.2.2.1,payload e c.1 M fuel ++ c.2.2.2)

def budget (e M width T : Nat) : Nat :=
  (T+1)*(256*(2*e+4)^4 + 7*(e+M+6) + 9*width + 31)

/-- Proposed contract only. Packet construction from an ordinary input
is NOT included in this interface. -/
def IntendedOutput : Prop :=
  ∀ (e M : Nat) (fuel : Word) (c : Config),
    c.1≤e → 4*e+2≤M → ∃ t final,
      t≤budget e M fuel.length (PNP.BinaryCounter.value fuel) ∧
      PNP.ClockedSearch.Executes (step program) (embed 0 e M fuel c) t final ∧
      step program final=none ∧
      haltOutput program final =
        haltOutput (decodeProgram e)
          (boundedRun (decodeProgram e) (PNP.BinaryCounter.value fuel) c).1

end PNP.MovingPacketCandidate
