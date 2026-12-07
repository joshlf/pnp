import PNP.BinarySelectedDispatch
import PNP.BinaryCounter

/-!
# Moving-Packet Universal Simulator Table Definition

Constructs the concrete finite three-symbol `TM0` transition table (`program`)
for the moving-packet bounded simulator by linking:
1. the 2,610-state selected-instruction dispatcher (`"dispatch"`),
2. five fenced binary-counter fuel excursion routines (`"F1"`..`"F5"`),
3. single-cell left and right packet-rotation tables (`leftBlocks`, `rightBlocks`),
4. three single-step write transitions (`"write0"`, `"write1"`, `"write2"`), and
5. terminal blocks (`"fail"`, `"false"`, `"true"`, `"bad"`).

## Scope and modeling boundaries
- All strings and block-list builders below execute at Lean elaboration time to
  assemble one fixed finite `Program` table; they are not runtime operations of
  the simulated machine.
- This file defines the table, tape embedding (`payload`, `embed`), step-budget
  formula (`budget`), and specification statement (`IntendedOutput`) without
  proving execution theorems; verification is carried out in downstream
  `MovingPacket*` modules.
- Initial packet construction from an unframed external input is outside
  `IntendedOutput`.
-/
namespace PNP.MovingPacketCandidate
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref block address render)

/-- Single three-symbol state transition row (`List Instruction`). -/
abbrev Row := List Instruction

/-- Block reference targeting offset `0` of named block `n` with opcode `op`. -/
def ref (n : String) (op : Nat) : Ref := (n,0,op)
/-- Sentinel reference pointing to the halting `"bad"` block with opcode `0`. -/
def badRef : Ref := ref "bad" 0

/-- Single-state block named `n` whose lone row is patched to `row`. -/
def node (n : String) (row : List Ref) : Block :=
  block n [[]] [(0,row)]

/-- Single-state uniform jump block transitioning on every tape symbol to
`target` with opcode `op`. -/
def jump (n target : String) (op : Nat) : Block :=
  node n (List.replicate 3 (ref target op))

/-- Three-entry symbol-preserving transfer row: rewrites each symbol `b ∈ {0,1,2}`
to itself (`op = b + 3`) while branching to `target`. -/
def preserve (target : String) : List Ref :=
  (List.range 3).map fun b => ref target (b+3)

/-- Four-transition single-cell copy gadget: copies the scanned symbol one cell
in direction `dir` and advances to the next source cell in direction `3 - dir`.
Any symbol with `targets[b] = none` takes the direct branch from `other`. -/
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

/-- Block table implementing a one-cell rightward rotation of the protected
packet across the next simulated right-tape cell, returning to `out`. -/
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

/-- Block table implementing a one-cell leftward rotation of the protected
packet, preserving the displaced simulated head cell at the front of the new
right target tape and returning to `out`. -/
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

/-- Block table for one fuel-decrement excursion prefixed by `p`: marks the
packet's leading blank, scans to `BinaryCounter`, and returns to the active
target cell targeting `pos` on positive fuel or `zero` on exhausted fuel. -/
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

/-- Entry block name for active target opcode `op ∈ {1..5}`: `"L.enter"` for
left move, `"R.enter"` for right move, and `"write0"`..`"write2"` for writes. -/
def actionEntry (op : Nat) : String :=
  if op=1 then "L.enter"
  else if op=2 then "R.enter"
  else "write"++toString (op-3)

/-- Complete ordered block list of the moving-packet simulator, patching only
the standalone dispatcher's eight empty public exit rows (`2602..2609`). -/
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

/-- Rendered finite transition table of the moving-packet simulator. -/
def program : Program := blocks.flatMap (render blocks)
/-- Natural-number code of `program` under the standard `Encodable` enumeration. -/
def code : Nat := Encodable.encode program

/-- Protected moving packet stored immediately to the right of the simulated
head: fixed-width dispatcher store, `[some false, none]` fence, little-endian
binary `fuel`, and closing `[none, some false]` fence. -/
def payload (e q M : Nat) (fuel : Word) : List Symbol :=
  PNP.SelectedDispatchCandidate.store e q (M-q) [] ++
  [some false,none] ++ fuel.map some ++ [none,some false]

/-- Embeds a simulated configuration `c = (q, l, s, r)` into the simulator at
control state `label` by inserting `payload e c.1 M fuel` between `s` and `r`. -/
def embed (label e M : Nat) (fuel : Word) (c : Config) : Config :=
  (label,c.2.1,c.2.2.1,payload e c.1 M fuel ++ c.2.2.2)

/-- Uniform upper bound on total physical simulator transitions for `T`
simulated steps with program code `e`, packet capacity `M`, and binary fuel
width `width`. -/
def budget (e M width T : Nat) : Nat :=
  (T+1)*(256*(2*e+4)^4 + 7*(e+M+6) + 9*width + 31)

/-- End-to-end simulation specification for `program` on any pre-embedded
configuration `embed 0 e M fuel c` with `c.1 ≤ e` and `4 * e + 2 ≤ M` (proved
in `PNP.MovingPacketSimulator`; initial packet preparation is separate). -/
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
