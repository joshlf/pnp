import PNP.OneQueryTableFacts

/-!
# Transition-Table Lookup Lemmas for the One-Query Oracle Machine (`PNP.OracleOneQueryRows`)

This module specializes the generic node-table lookup and range lemmas of
`PNP.OneQueryTableFacts` to the individual named control states of the
parameterized one-query oracle reduction machine `OneQueryCandidate.program e a b`:

- Counting input bits (`"count"`), copying the input word (`"copy"`),
- Restoring the work-tape head (`"restore1Scan"`, `"restore2Scan"`),
- Writing the affine step-budget parameter (`"exp"`),
- Rewinding the query tape and issuing the single oracle query
  (`"queryBackScan"`, `"ask"`), and
- Proving every fixed state label lies within `(program e a b).length`
  (`static_range`).

These lookup equations are consumed by `PNP.OracleOneQueryStages` to prove
exact physical step counts for each phase of the one-query reduction.
-/

namespace PNP.OracleOneQueryRows
open PNP.OneQueryCandidate PNP.OneQueryTableFacts
open PNP.OracleTapeMachine

/-- Any unconditional `jump n out op` node present in `nodes e a b` resolves
under `lookup` to `(addr out, addr out, op)` regardless of tape contents. -/
 theorem jump_lookup (e a b : Nat) (n out : String) (op : Nat)
    (hm : jump n out op∈nodes e a b) (W Q : Tape) :
    lookup (program e a b) (addr e a b n,W,Q)=some (addr e a b out,addr e a b out,op) := by
  simpa only [jump,node] using named_lookup e a b (jump n out op) hm W Q

/-- Any `jump n out op` node present in `nodes e a b` has a valid in-bounds
control-state address in `program e a b`. -/
 theorem jump_range (e a b : Nat) (n out : String) (op : Nat)
    (hm : jump n out op∈nodes e a b) : addr e a b n<(program e a b).length := by
  simpa only [jump,node] using named_range e a b (jump n out op) hm

/-- Transition-table row for `"count"`: writes a `true` bit (opcode `10`) to
the query tape for each nonblank input bit on the work tape, and terminates the
unary length field with `false` (opcode `9`) upon reaching a blank cell. -/
 theorem lookup_count (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "count",W,Q)=
      some (addr e a b (if W.2.1=none then "countEndR" else "countQR"),
        addr e a b (if W.2.1=none then "countEndR" else "countQR"),
        if W.2.1=none then 9 else 10) := by
  have h := named_lookup e a b (node "count" (fun w _ =>
    if w=none then ("countEndR","countEndR",9) else ("countQR","countQR",10)))
    (by simp [nodes]) W Q
  by_cases hw : W.2.1=none <;> simpa [node,hw] using h

/-- Transition-table row for `"copy"`: copies each nonblank Boolean symbol from
the work tape onto the query tape (opcode `10` for `true`, `9` for `false`),
and transitions to `"restore2Scan"` moving work-tape left (opcode `1`) on blank. -/
 theorem lookup_copy (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "copy",W,Q)=
      some (match W.2.1 with
      | none => (addr e a b "restore2Scan",addr e a b "restore2Scan",1)
      | some z => (addr e a b "copyQR",addr e a b "copyQR",if z then 10 else 9)) := by
  have h := named_lookup e a b (node "copy" (fun w _ => match w with
    | none => ("restore2Scan","restore2Scan",1)
    | some z => ("copyQR","copyQR",if z then 10 else 9))) (by
      simp only [nodes,List.mem_append]
      apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inr
      simp only [List.mem_cons,List.not_mem_nil]
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      exact Or.inl rfl) W Q
  cases hw : W.2.1 <;> simpa [node,hw] using h

/-- Transition-table row for `"restore1Scan"`: scans left over nonblank work-tape
cells (opcode `1`) and steps right into `"copy"` (opcode `2`) at the left blank
boundary. -/
 theorem lookup_restore1 (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "restore1Scan",W,Q)=
      some (if W.2.1=none then (addr e a b "copy",addr e a b "copy",2)
        else (addr e a b "restore1Scan",addr e a b "restore1Scan",1)) := by
  have h := named_lookup e a b (node "restore1Scan" (fun w _ =>
    if w=none then ("copy","copy",2) else ("restore1Scan","restore1Scan",1)))
    (by simp [nodes]) W Q
  by_cases hw : W.2.1=none <;> simpa [node,hw] using h

/-- Transition-table row for `"restore2Scan"`: rewinds the work tape to its left
blank boundary and steps right into `"exp"` (when `b = 0`) or `"beta0"` (when
`b > 0`) to begin emitting the affine fuel suffix `a * |x| + b`. -/
 theorem lookup_restore2 (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "restore2Scan",W,Q)=
      some (if W.2.1=none then
        (addr e a b (if b=0 then "exp" else "beta0"),addr e a b (if b=0 then "exp" else "beta0"),2)
        else (addr e a b "restore2Scan",addr e a b "restore2Scan",1)) := by
  have h := named_lookup e a b (node "restore2Scan" (fun w _ =>
    if w=none then
      let target := if b=0 then "exp" else "beta0"
      (target,target,2)
    else ("restore2Scan","restore2Scan",1))) (by simp [nodes]) W Q
  by_cases hw : W.2.1=none <;> simpa [node,hw] using h

/-- Transition-table row for `"exp"`: on a blank work-tape cell, terminates the
unary fuel field with `false` (`"expEndR"`, opcode `9`); on a nonblank cell,
either skips right (`a = 0`) or begins emitting `a` unary `true` bits (`"exp0R"`). -/
 theorem lookup_exp (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "exp",W,Q)=
      some (if W.2.1=none then (addr e a b "expEndR",addr e a b "expEndR",9)
        else if a=0 then (addr e a b "exp",addr e a b "exp",2)
        else (addr e a b "exp0R",addr e a b "exp0R",10)) := by
  by_cases ha : a=0
  · have h := named_lookup e a b (node "exp" (fun w _ =>
      if w=none then ("expEndR","expEndR",9) else ("exp","exp",2)))
      (by simp [nodes,ha]) W Q
    split_ifs with hw <;> simpa [node,ha,hw] using h
  · have h := named_lookup e a b (node "exp" (fun w _ =>
      if w=none then ("expEndR","expEndR",9) else ("exp0R","exp0R",10)))
      (by simp [nodes,ha]) W Q
    split_ifs with hw <;> simpa [node,ha,hw] using h

/-- Transition-table row for `"queryBackScan"`: scans left over the query tape
(opcode `6`) until reaching its left blank boundary, then steps right (opcode
`7`) into `"ask"` so the query-tape head sits at the first bit of the packet. -/
 theorem lookup_queryScan (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "queryBackScan",W,Q)=
      some (if Q.2.1=none then (addr e a b "ask",addr e a b "ask",7)
        else (addr e a b "queryBackScan",addr e a b "queryBackScan",6)) := by
  have h := named_lookup e a b (node "queryBackScan" (fun _ q =>
    if q=none then ("ask","ask",7) else ("queryBackScan","queryBackScan",6)))
    (by simp [nodes]) W Q
  by_cases hq : Q.2.1=none <;> simpa [node,hq] using h

/-- Transition-table row for `"ask"`: issues oracle query opcode `11`, branching
to `"false"` on answer `false` and `"true"` on answer `true`. -/
 theorem lookup_ask (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "ask",W,Q)=
      some (addr e a b "false",addr e a b "true",11) :=
  named_lookup e a b (node "ask" (fun _ _ => ("false","true",11))) (by simp [nodes]) W Q

/-- Every fixed control-state name in `OneQueryNames.fixed` (excluding `"expWR"`
when `a = 0`, where that loop node is omitted) resolves to an in-bounds state
index in `program e a b`. -/
 theorem static_range (e a b : Nat) (n : String)
    (hn : n∈PNP.OneQueryNames.fixed) (he : n="expWR"→a≠0) :
    addr e a b n<(program e a b).length := by
  have hm : n∈(nodes e a b).map Node.name := by
    rw [names_eq]
    by_cases ha : a=0
    · have hne : n≠"expWR" := by intro h; exact he h ha
      simp [PNP.OneQueryNames.fixed] at hn
      rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
        subst n <;> simp_all [coreNames,tailNames,expNames,PNP.OneQueryNames.fixed]
    · simp [PNP.OneQueryNames.fixed] at hn
      rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
        subst n <;> simp [coreNames,tailNames,expNames,PNP.OneQueryNames.fixed,ha]
  obtain ⟨z,hz,hname⟩ := List.mem_map.mp hm
  simpa only [hname] using named_range e a b z hz

end PNP.OracleOneQueryRows
