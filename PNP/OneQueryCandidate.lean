import PNP.OracleTapeMachine
import PNP.BoundedAcceptance

/-!
# Concrete One-Query Two-Tape Oracle Machine Constructor

This module defines a symbolic-to-numeric compiler for a family of concrete
two-tape oracle Turing machines (`PNP.OracleTapeMachine.Program`) parameterized
by natural numbers `e`, `a`, and `b`.

Given an input word `x` on the work tape, the intended computation constructs
the bounded-acceptance query packet `PNP.BoundedAcceptance.encode e x (a * |x| + b)`
on the query tape, rewinds the query head to the start of that word, issues a
single oracle query, writes the oracle's Boolean answer onto the work tape, and
halts in exactly `cost e a b |x|` steps.

## Scope

This module defines the machine constructor (`nodes`, `program`), its exact step
budget (`cost`), and the target specification (`IntendedQuery`). It does not
prove `IntendedQuery` here; name uniqueness and table resolution are proved in
`PNP.OneQueryNames` and `PNP.OneQueryTableFacts`, and execution correctness is
established separately.
-/
namespace PNP.OneQueryCandidate
open PNP.BinaryMachine (Symbol Word)

/-- A symbolic control state before target names are resolved to integer row
indices. -/
structure Node where
  -- Unique symbolic label for this state.
  name : String
  -- Transition rule `(workSymbol, querySymbol) ↦ (falseOrNextName, trueName, opcode)`.
  instruction : Symbol → Symbol → String × String × Nat

/-- Convenience constructor bundling a symbolic state name with its transition
function. -/
def node (n : String)
    (f : Symbol → Symbol → String × String × Nat) : Node :=
  ⟨n,f⟩

/-- Constructs an unconditional state that executes `op` and transitions to
`target` regardless of the scanned work-tape and query-tape symbols. -/
def jump (n target : String) (op : Nat) : Node :=
  node n (fun _ _ => (target,target,op))

/-- Emits a linear chain of `2 * xs.length` states that writes the literal
bitstring `xs` onto the query tape from left to right (opcodes `9`/`10` write
`false`/`true` on the query tape; opcode `7` moves the query head right) and
then transfers control to `out`. -/
def emit (name : String) (xs : Word) (out : String) : List Node :=
  (List.range xs.length).flatMap fun i =>
    let n := name++toString i
    [jump n (n++"R") (if xs[i]?.getD false then 10 else 9),
     jump (n++"R")
       (if i+1=xs.length then out else name++toString (i+1)) 7]

/-- Symbolic state graph for the one-query machine with parameters `e`, `a`,
and `b`.

Execution proceeds in seven phases:
1. `"prefix*"`: writes `0 :: 1^e :: 0` (the reserved prefix and `unary e`).
2. `"count*"`: scans the input `x` on the work tape to write `unary |x|`, then
   rewinds the work head (`"restore1*"`).
3. `"copy*"`: copies `x` bit-for-bit onto the query tape, then rewinds the work
   head again (`"restore2Scan"`).
4. `"beta*"`: writes `b` ones toward the unary budget `a * |x| + b`.
5. `"exp*"`: scans `x` once more, writing `a` ones per input bit, followed by
   the terminating `0` (`"expEndR"`).
6. `"queryBack*"`: rewinds the query head to the first cell of the packet.
7. `"ask"`, `"false"`, `"true"`, `"halt"`: issues oracle query opcode `11`,
   writes the answer bit to the work tape (opcodes `4`/`5`), and halts (`0`). -/
def nodes (e a b : Nat) : List Node :=
  emit "prefix" ([false]++List.replicate e true++[false]) "count" ++
  [node "count" (fun w _ =>
     if w=none then ("countEndR","countEndR",9)
     else ("countQR","countQR",10)),
   jump "countQR" "countWR" 7,
   jump "countWR" "count" 2,
   jump "countEndR" "restore1" 7,
   jump "restore1" "restore1Scan" 1,
   node "restore1Scan" (fun w _ =>
     if w=none then ("copy","copy",2)
     else ("restore1Scan","restore1Scan",1)),
   node "copy" (fun w _ => match w with
     | none => ("restore2Scan","restore2Scan",1)
     | some z => ("copyQR","copyQR",if z then 10 else 9)),
   jump "copyQR" "copyWR" 7,
   jump "copyWR" "copy" 2,
   node "restore2Scan" (fun w _ =>
     if w=none then
       let target := if b=0 then "exp" else "beta0"
       (target,target,2)
     else ("restore2Scan","restore2Scan",1))] ++
  emit "beta" (List.replicate b true) "exp" ++
  (if a=0 then
    [node "exp" (fun w _ =>
      if w=none then ("expEndR","expEndR",9)
      else ("exp","exp",2))]
   else
    [node "exp" (fun w _ =>
       if w=none then ("expEndR","expEndR",9)
       else ("exp0R","exp0R",10)),
     jump "exp0R" (if a=1 then "expWR" else "exp1") 7] ++
    (List.range (a-1)).flatMap (fun j =>
      let i := j+1
      let n := "exp"++toString i
      [jump n (n++"R") 10,
       jump (n++"R")
         (if i+1=a then "expWR" else "exp"++toString (i+1)) 7]) ++
    [jump "expWR" "exp" 2]) ++
  [jump "expEndR" "queryBack" 7,
   jump "queryBack" "queryBackScan" 6,
   node "queryBackScan" (fun _ q =>
     if q=none then ("ask","ask",7)
     else ("queryBackScan","queryBackScan",6)),
   node "ask" (fun _ _ => ("false","true",11)),
   jump "false" "halt" 4,
   jump "true" "halt" 5,
   jump "halt" "halt" 0]

/-- Resolves a symbolic state name `n` to its zero-based index in `ns` by
counting preceding nodes with different names. Returns `ns.length` if `n` does
not occur. -/
def address (ns : List Node) (n : String) : Nat :=
  (ns.takeWhile fun x => x.name != n).length

/-- Compiles `nodes e a b` into a flat `PNP.OracleTapeMachine.Program`,
expanding each node into its nine `(workSymbol, querySymbol)` table entries and
replacing symbolic jump targets with integer row indices via `address`. -/
def program (e a b : Nat) : PNP.OracleTapeMachine.Program :=
  let ns := nodes e a b
  let symbols : List Symbol := [none,some false,some true]
  ns.map fun s => symbols.flatMap fun w => symbols.map fun q =>
    let r := s.instruction w q
    (address ns r.1,address ns r.2.1,r.2.2)

/-- Exact transition count expected for `program e a b` on an input word of
length `n`. -/
def cost (e a b n : Nat) : Nat :=
  (3*a+11)*n+3*e+3*b+20

/-- Target execution specification for `program e a b`: for every oracle `A` and
input word `x`, the machine executes for `cost e a b x.length` steps, halts
outputting `some (A packet)` where `packet = encode e x (a * |x| + b)`, and
produces the singleton oracle transcript `[packet]`. -/
def IntendedQuery : Prop :=
  ∀ (e a b : Nat) (A : Word → Bool) (x : Word),
    let p := program e a b
    let packet := PNP.BoundedAcceptance.encode e x (a*x.length+b)
    ∃ c : PNP.OracleTapeMachine.Config,
      PNP.ClockedSearch.Executes
        (PNP.OracleFuel.transition (PNP.OracleTapeMachine.machine p) A)
        (PNP.OracleTapeMachine.initial x) (cost e a b x.length) c ∧
      PNP.OracleTapeMachine.machine p c = .halt (some (A packet)) ∧
      PNP.OracleTapeMachine.transcript p A (cost e a b x.length)
        (PNP.OracleTapeMachine.initial x) = [packet]

end PNP.OneQueryCandidate
