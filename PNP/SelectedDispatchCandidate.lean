import PNP.BinaryOptionalSelector
import PNP.BinarySelectorIndexReset
import PNP.BinaryOpcodeClassifier
import PNP.BinaryUnaryCopy
import PNP.BinaryUnaryClear
import PNP.DecoderResources

/-!
# Selected-Instruction Dispatcher Table Definition

Defines the block-assembly language (`Block`, `address`, `render`), the
13-state `copyAcross` subroutine, and the 2,610-state selected-instruction
dispatcher (`programWithExits`, `program`), together with its specification
(`result`, `store`, `initial`, `final`, `IntendedExecution`).

## Scope and modeling boundaries
- All string names and block-list builders run at Lean elaboration time to emit
  a single constant finite `BinaryMachine.Program` table; they are not runtime
  instructions of the machine.
- No execution theorem is proved in this file; complete counted execution and
  discharging of `IntendedExecution` are proved in `PNP.BinarySelectedDispatch`.
-/
namespace PNP.SelectedDispatchCandidate
open PNP.BinaryMachine PNP.BinarySubroutineComposition

/-- Single three-symbol state transition row (`List Instruction`). -/
abbrev Row := List Instruction

/-- Sentinel halt instruction `(0, 0)` used in unreachable transition cells. -/
def bad : Instruction := (0, 0)
/-- Uniform three-symbol row applying `(q, op)` on every tape symbol. -/
def same (q op : Nat) : Row := [(q,op),(q,op),(q,op)]

/-- Thirteen-state unary copy-across subroutine with caller-owned exit row `12`:
rewrites `B 1^n B 1^i B B^(n+1) R` into `B 1^n B 1^i B 1^n B R` and returns the
head to the first `B` in `copyCost n i` steps. -/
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

/-- Exact physical step count `3 * n^2 + (2 * i + 10) * n + 3` of `copyAcross`. -/
def copyCost (n i : Nat) : Nat :=
  3*n*n + (2*i+10)*n + 3

/-- Symbolic instruction target: `(blockName, localLabel, opcode)`. -/
abbrev Ref := String × Nat × Nat
/-- Symbolic row patch: `(localRowIndex, replacementRow)`. -/
abbrev Patch := Nat × List Ref

/-- Named subroutine block with an unpatched `body` program and a list of
symbolic row `patches` resolved at assembly time. -/
structure Block where
  name : String
  body : Program
  patches : List Patch

/-- Smart constructor creating a `Block` with optional `patches` (default `[]`). -/
def block (name : String) (body : Program)
    (patches : List Patch := []) : Block :=
  ⟨name, body, patches⟩

/-- Uniform three-entry symbolic jump row targeting offset `0` of `name` with
opcode `op` (default `3`, blank-preserving write). -/
def go (name : String) (op : Nat := 3) : List Ref :=
  List.replicate 3 (name, 0, op)

/-- Wraps subroutine `p` as a named block whose specified `(port, targetName)`
exit ports are patched with blank-preserving jumps `go targetName`. -/
def call (name : String) (p : Program)
    (ports : List (Nat × String)) : Block :=
  block name p (ports.map fun x => (x.1, go x.2))

/-- Two-state bridge block crossing one unary field in direction `dir` and
transferring to `target` via a final counted blank write (`length + 2` steps). -/
def cross (name : String) (dir : Nat) (target : String) : Block :=
  block name
    [[(1,dir),bad,bad],[(0,0),bad,(1,dir)]]
    [(1,[(target,0,3),(name,0,0),(name,1,dir)])]

/-- Three-state bridge block crossing two consecutive unary fields in direction
`dir` (`sum of lengths + 3` steps). -/
def crossTwo (name : String) (dir : Nat) (target : String) : Block :=
  block name
    [[(1,dir),bad,bad],[(2,dir),bad,(1,dir)],
      [(0,0),bad,(2,dir)]]
    [(2,[(target,0,3),(name,0,0),(name,2,dir)])]

/-- Two-state bridge block scanning leftward from the index anchor across the
saved program code `e` and stepping onto the simulated symbol cell (`e + 2` steps). -/
def toSymbol (name target : String) : Block :=
  block name
    [[(1,1),bad,bad],[(0,0),bad,(1,1)]]
    [(1,[(target,0,1),(name,0,0),(name,1,1)])]

/-- Maps exit tag `i ∈ {0..7}` to its canonical exit block name (`"fail"`,
`"false"`, `"true"`, or `"act1"`..`"act5"`). -/
def exitName (i : Nat) : String :=
  if i=0 then "fail"
  else if i=1 then "false"
  else if i=2 then "true"
  else "act" ++ toString (i-2)

/-- Per-classification cleanup and successor-validation pipeline for opcode
classification `k ∈ {0..6}`: promotes the raw successor state, validates
outer-row presence for active opcodes `1 ≤ k ≤ 5`, and routes to the matching
exit path. -/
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

/-- Complete ordered block list of the 2,610-state dispatcher parameterized by
eight caller-owned exit rows `exits : Fin 8 → Row`. -/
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

/-- Computes the starting state index of block `name` inside block list `bs`
by summing `body.length` over all preceding blocks. -/
def address (bs : List Block) (name : String) : Nat :=
  ((bs.takeWhile fun b => b.name != name).map
    fun b => b.body.length).sum

/-- Relocates block `b` to `address bs b.name` and applies all symbolic row
patches in `b.patches` resolved against `bs`. -/
def render (bs : List Block) (b : Block) : Program :=
  b.patches.foldl
    (fun p change =>
      p.set change.1
        (change.2.map fun r =>
          (address bs r.1 + r.2.1, r.2.2)))
    (relocate (address bs b.name) b.body)

/-- Assembled 2,610-state dispatcher transition table for caller exit rows `exits`. -/
def programWithExits (exits : Fin 8 → Row) : Program :=
  let bs := blocks exits
  bs.flatMap (render bs)

/-- Standalone dispatcher with empty exit rows so failed dispatch never turns
into a Boolean halt output. -/
def program : Program := programWithExits (fun _ => [])
/-- Natural-number program code of the standalone dispatcher under `Encodable`. -/
def code : Nat := Encodable.encode program

/-- Specification of the dispatcher's `(exitTag, nextState)` result for program
code `e`, state `q`, and head symbol `s`: `0` = failure, `1`/`2` = halt
`false`/`true`, and `3..7` = active opcode `1..5` with verified successor row. -/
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

/-- Right-of-head packet store holding unary program code `e`, unary state
`label`, `reserve + 4` blank cells, and right exterior `R`. -/
def store (e label reserve : Nat) (R : List Symbol) : List Symbol :=
  [none] ++ List.replicate e (some true) ++ [none] ++
    List.replicate label (some true) ++
    List.replicate (reserve+4) none ++ R

/-- Initial dispatcher configuration at state `0` with head on `s` and
`store e q C R` to its right. -/
def initial (e q C : Nat) (s : Symbol)
    (l R : List Symbol) : Config :=
  (0,l,s,store e q C R)

/-- Expected final dispatcher configuration at the resolved exit port for
`result e q s`, with updated state field `(result e q s).2` and preserved total
packet footprint `C + q`. -/
def final (exits : Fin 8 → Row) (e q C : Nat) (s : Symbol)
    (l R : List Symbol) : Config :=
  let out := result e q s
  (address (blocks exits) (exitName out.1),
    l,s,store e out.2 (C+q-out.2) R)

/-- Execution specification for `programWithExits` (discharged in
`PNP.BinarySelectedDispatch.intended_execution`). -/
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
