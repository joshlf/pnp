import PNP.OneQueryTableFacts

namespace PNP.OracleOneQueryRows
open PNP.OneQueryCandidate PNP.OneQueryTableFacts
open PNP.OracleTapeMachine

 theorem jump_lookup (e a b : Nat) (n out : String) (op : Nat)
    (hm : jump n out op∈nodes e a b) (W Q : Tape) :
    lookup (program e a b) (addr e a b n,W,Q)=some (addr e a b out,addr e a b out,op) := by
  simpa only [jump,node] using named_lookup e a b (jump n out op) hm W Q

 theorem jump_range (e a b : Nat) (n out : String) (op : Nat)
    (hm : jump n out op∈nodes e a b) : addr e a b n<(program e a b).length := by
  simpa only [jump,node] using named_range e a b (jump n out op) hm

 theorem lookup_count (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "count",W,Q)=
      some (addr e a b (if W.2.1=none then "countEndR" else "countQR"),
        addr e a b (if W.2.1=none then "countEndR" else "countQR"),
        if W.2.1=none then 9 else 10) := by
  have h := named_lookup e a b (node "count" (fun w _ =>
    if w=none then ("countEndR","countEndR",9) else ("countQR","countQR",10)))
    (by simp [nodes]) W Q
  by_cases hw : W.2.1=none <;> simpa [node,hw] using h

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

 theorem lookup_restore1 (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "restore1Scan",W,Q)=
      some (if W.2.1=none then (addr e a b "copy",addr e a b "copy",2)
        else (addr e a b "restore1Scan",addr e a b "restore1Scan",1)) := by
  have h := named_lookup e a b (node "restore1Scan" (fun w _ =>
    if w=none then ("copy","copy",2) else ("restore1Scan","restore1Scan",1)))
    (by simp [nodes]) W Q
  by_cases hw : W.2.1=none <;> simpa [node,hw] using h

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

 theorem lookup_queryScan (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "queryBackScan",W,Q)=
      some (if Q.2.1=none then (addr e a b "ask",addr e a b "ask",7)
        else (addr e a b "queryBackScan",addr e a b "queryBackScan",6)) := by
  have h := named_lookup e a b (node "queryBackScan" (fun _ q =>
    if q=none then ("ask","ask",7) else ("queryBackScan","queryBackScan",6)))
    (by simp [nodes]) W Q
  by_cases hq : Q.2.1=none <;> simpa [node,hq] using h

 theorem lookup_ask (e a b : Nat) (W Q : Tape) :
    lookup (program e a b) (addr e a b "ask",W,Q)=
      some (addr e a b "false",addr e a b "true",11) :=
  named_lookup e a b (node "ask" (fun _ _ => ("false","true",11))) (by simp [nodes]) W Q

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
