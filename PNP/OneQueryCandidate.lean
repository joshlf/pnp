import PNP.OracleTapeMachine
import PNP.BoundedAcceptance

/-! UNVERIFIED CANDIDATE. One physically constructed oracle query. -/
namespace PNP.OneQueryCandidate
open PNP.BinaryMachine (Symbol Word)

structure Node where
  name : String
  instruction : Symbol → Symbol → String × String × Nat

def node (n : String)
    (f : Symbol → Symbol → String × String × Nat) : Node :=
  ⟨n,f⟩

def jump (n target : String) (op : Nat) : Node :=
  node n (fun _ _ => (target,target,op))

def emit (name : String) (xs : Word) (out : String) : List Node :=
  (List.range xs.length).flatMap fun i =>
    let n := name++toString i
    [jump n (n++"R") (if xs[i]?.getD false then 10 else 9),
     jump (n++"R")
       (if i+1=xs.length then out else name++toString (i+1)) 7]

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

def address (ns : List Node) (n : String) : Nat :=
  (ns.takeWhile fun x => x.name != n).length

def program (e a b : Nat) : PNP.OracleTapeMachine.Program :=
  let ns := nodes e a b
  let symbols : List Symbol := [none,some false,some true]
  ns.map fun s => symbols.flatMap fun w => symbols.map fun q =>
    let r := s.instruction w q
    (address ns r.1,address ns r.2.1,r.2.2)

def cost (e a b n : Nat) : Nat :=
  (3*a+11)*n+3*e+3*b+20

/-- Proposed exact trace and singleton-transcript contract. -/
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
