import PNP.MovingPacketSimulator
import PNP.BinaryFuelInitialization
import PNP.BinaryUnaryIncrement
import PNP.BoundedAcceptance

/-!
UNVERIFIED CANDIDATE for joshlf/pnp
b5a68d9e1797e35149b54769283631298e46ef07.

No execution theorem is asserted here. This file has not been compiled.
-/
namespace PNP.ExternalInitializerCandidate
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref block address render)

abbrev Row := List Instruction

def ref (n : String) (op : Nat) : Ref := (n,0,op)
def bad : Ref := ref "bad" 0
def reject : Ref := ref "reject" 3

def node (n : String) (row : List Ref) : Block :=
  block n [[]] [(0,row)]

def go (n target : String) (op : Nat := 3) : Block :=
  node n (List.replicate 3 (ref target op))

def row (n : String) (b f t : Ref) : Block :=
  node n [b,f,t]

def bits (n : String) (dir : Nat) (target : String) (op : Nat) : Block :=
  row n (ref target op) (ref n dir) (ref n dir)

def call (n : String) (p : Program) (port : Nat) (out : String) : Block :=
  block n p [(port,List.replicate 3 (ref out 3))]

/-- Cross k blank-delimited binary fields. -/
def cross (n : String) (dir : Nat) (out : String) (k : Nat) : List Block :=
  [go n (n++".0") dir] ++ (List.range k).map (fun i =>
    bits (n++"."++toString i) dir
      (if i+1=k then out else n++"."++toString (i+1))
      (if i+1=k then 3 else dir))

/-- B w B B R -> B B w B R, restoring the original left anchor. -/
def insertBlank (n out : String) : List Block :=
  [go n (n++".scan") 2,
   bits (n++".scan") 2 (n++".back") 1,
   row (n++".back") (ref (n++".finishR") 2)
     (ref (n++".w0") 2) (ref (n++".w1") 2)] ++
  (List.range 2).flatMap (fun b =>
    [go (n++".w"++toString b) (n++".ret"++toString b) (b+4),
     go (n++".ret"++toString b) (n++".skip") 1]) ++
  [go (n++".skip") (n++".back") 1,
   go (n++".finishR") (n++".finishL") 3,
   go (n++".finishL") out 1]

/-- Mark source ones, cross middle fields, run real increments,
return, and finally restore the source. -/
def sourceLoop (p : String) (middle copies : Nat) (out : String) : List Block :=
  [go p (p++".scan") 2,
   row (p++".scan") (ref (p++".restore") 1)
     (ref (p++".scan") 2) (ref (p++".advance") 4),
   go (p++".advance") (p++".remaining") 2,
   row (p++".remaining") (ref (p++".over0") 2) bad
     (ref (p++".remaining") 2)] ++
  (List.range middle).map (fun i =>
    bits (p++".over"++toString i) 2
      (if i+1=middle then p++".inc0"
       else p++".over"++toString (i+1))
      (if i+1=middle then 3 else 2)) ++
  (List.range copies).map (fun i =>
    call (p++".inc"++toString i)
      (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
      (if i+1=copies then p++".back"
       else p++".inc"++toString (i+1))) ++
  cross (p++".back") 1 p (middle+1) ++
  [row (p++".restore") (ref out 3) (ref (p++".restoreL") 5) bad,
   go (p++".restoreL") (p++".restore") 1]

/-- Validate exactly 0 U(e) U(n) x U(s), with |x|=n. -/
def parserBlocks : List Block :=
  [row "enter" reject (ref "prefixR" 3) reject,
   go "prefixR" "readE" 2,
   row "readE" reject (ref "endE" 3) (ref "readE" 2),
   go "endE" "readN" 2,
   row "readN" reject (ref "endN" 3) (ref "readN" 2),
   go "endN" "splitSpace" 3] ++
  insertBlank "splitSpace" "toLength" ++
  cross "toLength" 1 "length" 1 ++
  [go "length" "length.scan" 2,
   row "length.scan" (ref "length.doneX" 2) (ref "length.scan" 2)
     (ref "length.advance" 4),
   go "length.advance" "length.rest" 2,
   row "length.rest" (ref "length.prefix" 2) bad (ref "length.rest" 2),
   bits "length.prefix" 2 "length.read" 2,
   row "length.read" reject (ref "length.put0" 1) (ref "length.put1" 1),
   go "length.put0" "length.toOld" 4,
   go "length.put1" "length.toOld" 5,
   go "length.toOld" "length.eraseOld" 2,
   go "length.eraseOld" "length.returnX" 3,
   go "length.returnX" "length.backX" 1,
   bits "length.backX" 1 "length.backN" 1,
   bits "length.backN" 1 "length.scan" 2,
   bits "length.doneX" 2 "readS" 2,
   row "readS" reject (ref "checkEnd" 2) (ref "readS" 2),
   row "checkEnd" (ref "clearTerm" 1) reject reject,
   go "clearTerm" "parsedReturn" 3] ++
  cross "parsedReturn" 1 "parsed" 4

/-- Build a copied program field and a reservoir of length 4e+7. -/
def allocationBlocks : List Block :=
  cross "parsed" 2 "copySpace" 3 ++
  insertBlank "copySpace" "copyReturn" ++
  cross "copyReturn" 1 "copyE" 3 ++
  sourceLoop "copyE" 2 1 "copiedE" ++
  cross "copiedE" 2 "reserveSpace" 4 ++
  insertBlank "reserveSpace" "reserveConst0" ++
  (List.range 7).map (fun i =>
    call ("reserveConst"++toString i)
      (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
      (if i=6 then "reserveReturn"
       else "reserveConst"++toString (i+1))) ++
  cross "reserveReturn" 1 "reserveE" 4 ++
  sourceLoop "reserveE" 3 4 "reserved" ++
  cross "reserved" 2 "packetMark" 3

/-- Turn the reservoir into dispatcher blanks and its first fence;
initialize fuel 0^s1 and append the last fence. -/
def packetBlocks : List Block :=
  [go "packetMark" "packetE" 4,
   go "packetE" "packet.scanE" 2,
   row "packet.scanE" (ref "reserve.mark" 2) bad (ref "packet.scanE" 2),
   row "reserve.mark" (ref "reserve.keep" 1) bad (ref "reserve.markR" 4),
   go "reserve.markR" "reserve.mark" 2,
   row "reserve.keep" bad (ref "reserve.erase" 1) bad,
   row "reserve.erase" (ref "reserve.toFence" 2)
     (ref "reserve.eraseL" 3) bad,
   go "reserve.eraseL" "reserve.erase" 1,
   row "reserve.toFence" (ref "reserve.toFence" 2)
     (ref "fuel.termStart" 2) bad,
   go "fuel.termStart" "fuel.termScan" 2,
   row "fuel.termScan" (ref "fuel.termBack" 4) bad (ref "fuel.termScan" 2),
   go "fuel.termBack" "fuel.termReturn" 1,
   row "fuel.termReturn" (ref "fuel.init" 3) bad (ref "fuel.termReturn" 1),
   call "fuel.init" (PNP.BinaryFuelInitialization.programWithExit [])
     4 "fuel.append",
   go "fuel.append" "fuel.toEnd" 2,
   bits "fuel.toEnd" 2 "fuel.endR" 2,
   go "fuel.endR" "fuel.backEnd" 4,
   go "fuel.backEnd" "fuel.backDelimiter" 1,
   row "fuel.backDelimiter" (ref "fuel.backBits" 1) bad bad,
   bits "fuel.backBits" 1 "fuel.backFence" 1,
   row "fuel.backFence" bad (ref "fuel.backData" 1) bad,
   row "fuel.backData" (ref "fuel.backData" 1)
     (ref "packet.done" 3) (ref "fuel.backData" 1)]

/-- Move the packet across x, erase both parser counters,
then move right once to the first target-input bit or blank. -/
def placementBlocks : List Block :=
  cross "packet.done" 1 "rotate" 2 ++
  [go "rotate" "rotate.scan" 2,
   row "rotate.scan" (ref "wipe.mark" 4) (ref "rotate.advance" 5)
     (ref "rotate.scan" 2),
   go "rotate.advance" "rotate.rest" 2,
   row "rotate.rest" (ref "rotate.x" 2) (ref "rotate.rest" 2) bad,
   bits "rotate.x" 2 "L.enter" 1,
   bits "rotate.back" 1 "rotate.backN" 1,
   bits "rotate.backN" 1 "rotate.scan" 2,
   go "wipe.mark" "wipe.N" 1,
   row "wipe.N" (ref "wipe.E" 1) bad (ref "wipe.NL" 3),
   go "wipe.NL" "wipe.N" 1,
   row "wipe.E" (ref "wipe.return" 2) bad (ref "wipe.EL" 3),
   go "wipe.EL" "wipe.E" 1,
   row "wipe.return" (ref "wipe.return" 2) (ref "R.enter" 3) bad] ++
  PNP.MovingPacketCandidate.leftBlocks "rotate.back" ++
  PNP.MovingPacketCandidate.rightBlocks "ready"

def blocks : List Block :=
  parserBlocks ++ allocationBlocks ++ packetBlocks ++ placementBlocks ++
  [block "ready" [[]], go "reject" "rejectHalt" 4,
   block "rejectHalt" [[(0,0),(0,0),(0,0)]], block "bad" [[]]]

def program : Program := blocks.flatMap (render blocks)
def code : Nat := Encodable.encode program

def fuel (s : Nat) : Word := List.replicate s false ++ [true]

def prepared (label e : Nat) (x : Word) (s : Nat) : Config :=
  (label,List.replicate (e+x.length+3) none,
    (x.map some).head?.getD none,
    PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s) ++
      (x.map some).tail)

/-- Proposed exact count, not a proved execution theorem. -/
def validCost (e n s : Nat) : Nat :=
  23*e*e + 33*e*n + 10*e*s + 6*n*n + 5*n*s +
  175*e + 108*n + 43*s + 299 +
  (if s=0 then 0 else 10*e+14)

def IntendedInitialization : Prop :=
  ∀ y : Word,
    match PNP.BoundedAcceptance.parse y with
    | some (e,x,s) =>
      (∃ c, PNP.ClockedSearch.Executes (step program) (initial y)
        (validCost e x.length s) c ∧
        toConfig c=toConfig (prepared (address blocks "ready") e x s)) ∧
      validCost e x.length s ≤ 256*(y.length+1)^2
    | none =>
      ∃ t c, t≤256*(y.length+1)^2 ∧
        PNP.ClockedSearch.Executes (step program) (initial y) t c ∧
        c.1=address blocks "rejectHalt" ∧
        c.2.2.1=some false ∧ step program c=none

/-- Terminal normalization for source labels q<p.length.
Range checks use the OLD program length. -/
def booleanInstruction (p : Program) (q : Nat) (s : Symbol) : Instruction :=
  match lookup p q s with
  | none => (p.length,4)
  | some (next,op) =>
    if next<p.length ∧ 1≤op ∧ op≤5 then (next,op)
    else (p.length,if op=0 ∧ s=some true then 5 else 4)

def booleanize (p : Program) : Program :=
  (List.range p.length).map (fun q =>
    [booleanInstruction p q none,
     booleanInstruction p q (some false),
     booleanInstruction p q (some true)]) ++
  [[(p.length,0),(p.length,0),(p.length,0)]]

def baselineBlocks : List Block :=
  (blocks.map fun b => if b.name="ready" then
    node "ready" [ref "kernel" 3,ref "kernel" 4,ref "kernel" 5]
    else b) ++
  [block "kernel" (booleanize PNP.MovingPacketCandidate.program)]

def baselineProgram : Program :=
  baselineBlocks.flatMap (render baselineBlocks)

def baselineCode : Nat := Encodable.encode baselineProgram

def IntendedBaseline : Prop :=
  ∀ y : Word,
    evalCode baselineCode y (2^(5*y.length+18)) =
      some (PNP.BoundedAcceptance.baseline y)

end PNP.ExternalInitializerCandidate
