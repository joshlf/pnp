import PNP.BinaryOptionalSelector
import PNP.BinarySelectorIndexReset
import PNP.BinaryOpcodeClassifier
import PNP.BinaryUnaryCopy
import PNP.BinaryUnaryClear
import PNP.DecoderResources

/-!
UNVERIFIED CANDIDATE against
joshlf/pnp fc5f46a14bf622b68ca9a9e1ba3a64f76dcb400a.

No execution theorem is asserted here. String operations below construct
one constant finite instruction table; they are not machine instructions.
-/
namespace PNP.SelectedDispatchCandidate
open PNP.BinaryMachine PNP.BinarySubroutineComposition

abbrev Row := List Instruction

def bad : Instruction := (0, 0)
def same (q op : Nat) : Row := [(q,op),(q,op),(q,op)]

/--
B 1^n B 1^i B B^(n+1) R -> B 1^n B 1^i B 1^n B R.
Head returns to the first B. Entry 0; caller-owned exit 12.
-/
def copyAcross (exitRow : Row) : Program :=
  [ [(1,2),bad,bad],
    [(8,1),(1,2),(2,4)],
    same 3 2,
    [(10,2),bad,(3,2)],
    [(5,5),bad,(4,2)],
    same 6 1,
    [(11,1),bad,(6,1)],
    [(1,2),(7,1),(7,1)],
    [(12,3),(9,5),bad],
    same 8 1,
    [(4,2),bad,(10,2)],
    [(7,1),bad,(11,1)],
    exitRow ]

def copyCost (n i : Nat) : Nat :=
  3*n*n + (2*i+10)*n + 3

/-- Reference: block name, local label, opcode. -/
abbrev Ref := String × Nat × Nat
abbrev Patch := Nat × List Ref

structure Block where
  name : String
  body : Program
  patches : List Patch

def block (name : String) (body : Program)
    (patches : List Patch := []) : Block :=
  ⟨name, body, patches⟩

def go (name : String) (op : Nat := 3) : List Ref :=
  List.replicate 3 (name, 0, op)

def call (name : String) (p : Program)
    (ports : List (Nat × String)) : Block :=
  block name p (ports.map fun x => (x.1, go x.2))

/-- Cross one unary field, with a final counted blank-write transfer.
Cost: field length + 2. -/
def cross (name : String) (dir : Nat) (target : String) : Block :=
  block name
    [[(1,dir),bad,bad],[(0,0),bad,(1,dir)]]
    [(1,[(target,0,3),(name,0,0),(name,1,dir)])]

/-- Cross two fields. Cost: sum of lengths + 3. -/
def crossTwo (name : String) (dir : Nat) (target : String) : Block :=
  block name
    [[(1,dir),bad,bad],[(2,dir),bad,(1,dir)],
      [(0,0),bad,(2,dir)]]
    [(2,[(target,0,3),(name,0,0),(name,2,dir)])]

/-- From the index anchor, cross the saved program leftward,
then step onto the symbol cell. Cost: saved code + 2. -/
def toSymbol (name target : String) : Block :=
  block name
    [[(1,1),bad,bad],[(0,0),bad,(1,1)]]
    [(1,[(target,0,1),(name,0,0),(name,1,1)])]

def exitName (i : Nat) : String :=
  if i=0 then "fail"
  else if i=1 then "false"
  else if i=2 then "true"
  else "act" ++ toString (i-2)

def cleanupPath (k : Nat) : List Block :=
  let s := toString k
  let target :=
    if k=0 then "clearHalt"
    else if k=6 then "clearFail"
    else "toSaved" ++ s
  [ crossTwo ("backRaw"++s) 1 ("promoteRaw"++s),
    call ("promoteRaw"++s)
      (PNP.PromotionSelectorCandidate.headPromotion [])
      [(18,"backIndex"++s)],
    cross ("backIndex"++s) 1 ("promoteIndex"++s),
    call ("promoteIndex"++s)
      (PNP.PromotionSelectorCandidate.headPromotion [])
      [(18,target)] ] ++
  if 1≤k ∧ k≤5 then
    [ cross ("toSaved"++s) 1 ("copySuccessor"++s),
      call ("copySuccessor"++s) (copyAcross [])
        [(12,"toSuccessor"++s)],
      cross ("toSuccessor"++s) 2 ("successor"++s),
      call ("successor"++s)
        (PNP.PromotionSelectorCandidate.selector [] [])
        [(12,"clearResult"++s),(15,"clearFail")],
      call ("clearResult"++s)
        (PNP.BinaryUnaryClear.Second.programWithExit [])
        [(7,"returnAct"++s)],
      toSymbol ("returnAct"++s) ("act"++s) ]
  else []

def blocks (exits : Fin 8 → Row) : List Block :=
  [ block "enter" [[]] [(0,go "copyInitial" 2)],
    call "copyInitial" (copyAcross []) [(12,"toOuter")],
    cross "toOuter" 2 "outer",
    call "outer" (PNP.PromotionSelectorCandidate.selector [] [])
      [(12,"readSymbol"),(15,"clearFail")],
    toSymbol "readSymbol" "chooseReset",
    block "chooseReset" [[]]
      [(0,(List.range 3).map fun a =>
        ("fromSymbol"++toString a,0,2))] ] ++
  (List.range 3).flatMap (fun a =>
    [ cross ("fromSymbol"++toString a) 2 ("reset"++toString a),
      call ("reset"++toString a)
        (PNP.BinarySelectorIndexReset.programWithExit a [])
        [(38,"inner")] ]) ++
  [ call "inner" (PNP.PromotionSelectorCandidate.selector [] [])
      [(12,"toInstruction"),(15,"clearFail")],
    cross "toInstruction" 2 "splitInstruction",
    call "splitInstruction" PNP.PromotionSelectorCandidate.unpairBlock
      [(8,"toOpcode")],
    crossTwo "toOpcode" 2 "classify",
    call "classify"
      (PNP.BinaryOpcodeClassifier.programWithExits (fun _ => []))
      ((List.range 7).map fun k =>
        (15+k,"backRaw"++toString k)) ] ++
  (List.range 7).flatMap cleanupPath ++
  [ call "clearFail" (PNP.BinaryUnaryClear.First.programWithExit [])
      [(17,"returnFail")],
    toSymbol "returnFail" "fail",
    call "clearHalt" (PNP.BinaryUnaryClear.First.programWithExit [])
      [(17,"returnHalt")],
    toSymbol "returnHalt" "haltRead",
    block "haltRead" [[]]
      [(0,[("fail",0,3),("false",0,4),("true",0,5)])] ] ++
  List.ofFn (fun i : Fin 8 => block (exitName i.val) [exits i])

def address (bs : List Block) (name : String) : Nat :=
  ((bs.takeWhile fun b => b.name != name).map
    fun b => b.body.length).sum

def render (bs : List Block) (b : Block) : Program :=
  b.patches.foldl
    (fun p change =>
      p.set change.1
        (change.2.map fun r =>
          (address bs r.1 + r.2.1, r.2.2)))
    (relocate (address bs b.name) b.body)

def programWithExits (exits : Fin 8 → Row) : Program :=
  let bs := blocks exits
  bs.flatMap (render bs)

/-- Empty exits do not turn failed dispatch into a Boolean halt. -/
def program : Program := programWithExits (fun _ => [])
def code : Nat := Encodable.encode program

/--
Specification result: (exit tag, returned target label).
0 = failure; 1/2 = halt false/true; 3..7 = active opcode 1..5.
-/
def result (e q : Nat) (s : Symbol) : Nat × Nat :=
  match PNP.SelectedListDecoder.lookupCode e q (Encodable.encode s) with
  | none => (0,0)
  | some (next,op) =>
    if op=0 then
      match s with
      | none => (0,0)
      | some false => (1,0)
      | some true => (2,0)
    else if op≤5 ∧ PNP.SelectedListDecoder.rowPresent e next=true then
      (op+2,next)
    else (0,0)

def store (e label reserve : Nat) (R : List Symbol) : List Symbol :=
  [none] ++ List.replicate e (some true) ++ [none] ++
    List.replicate label (some true) ++
    List.replicate (reserve+4) none ++ R

def initial (e q C : Nat) (s : Symbol)
    (l R : List Symbol) : Config :=
  (0,l,s,store e q C R)

def final (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) : Config :=
  let out := result e q s
  (address (blocks exits) (exitName out.1),
    l,s,store e out.2 (C+q-out.2) R)

/-- Proposed specification only, NOT a theorem. -/
def IntendedExecution : Prop :=
  ∀ (exits : Fin 8 → Row) (e q C : Nat)
      (s : Symbol) (l R : List Symbol),
    3*e+2≤C → ∃ t,
      t≤256*(e+q+4)^4 ∧
      PNP.ClockedSearch.Executes
        (PNP.BinaryMachine.step (programWithExits exits))
        (initial e q C s l R)
        t
        (final exits e q C s l R)

end PNP.SelectedDispatchCandidate
