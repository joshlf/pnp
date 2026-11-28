import PNP.OracleOneQueryRows
import PNP.OracleOneQueryLoops
import PNP.OracleOneQueryFinish

namespace PNP.OracleOneQueryStages
open PNP.OneQueryCandidate PNP.OneQueryTableFacts PNP.OracleOneQueryRows
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore PNP.OracleOneQueryLoops PNP.OracleOneQueryScans
open PNP.BinaryMachine (Word)

 theorem reg (e a b : Nat) (n : String) (hn : n∈PNP.OneQueryNames.fixed)
    (hne : n≠"expWR") : addr e a b n<(program e a b).length :=
  static_range e a b n hn (fun h => False.elim (hne h))

 theorem count_bits (e a b : Nat) (xs : Word) (L R V : List Symbol) :
    Quiet (program e a b) (wc (addr e a b "count") L (xs.map some++R) (V,none,[])) (3*xs.length)
      (wc (addr e a b "count") ((xs.map some).reverse++L) R
        (List.replicate xs.length (some true)++V,none,[])) := by
  have h := process_one_bit (program e a b) (addr e a b "count")
    (addr e a b "countQR") (addr e a b "countWR") (fun _ => true) xs L R V
    (by intro bit l r v; simpa using lookup_count e a b (l,some bit,r) (v,none,[]))
    (by intro bit l r v; exact jump_lookup e a b "countQR" "countWR" 7 (by simp [nodes]) _ _)
    (by intro bit l r v; exact jump_lookup e a b "countWR" "count" 2 (by simp [nodes]) _ _)
    (reg e a b "count" (by decide) (by decide))
    (reg e a b "countQR" (by decide) (by decide))
    (reg e a b "countWR" (by decide) (by decide))
  simpa using h

 theorem count_end (e a b : Nat) (L R V : List Symbol) :
    Quiet (program e a b) (addr e a b "count",(L,none,R),(V,none,[])) 2
      (addr e a b "restore1",(L,none,R),(some false::V,none,[])) :=
  end_zero _ _ _ _ _ _ (by simpa using lookup_count e a b (L,none,R) (V,none,[]))
    (jump_lookup e a b "countEndR" "restore1" 7 (by simp [nodes]) _ _)
    (reg e a b "countEndR" (by decide) (by decide))
    (reg e a b "restore1" (by decide) (by decide))

 theorem restore_first (e a b : Nat) (xs : Word) (L R : List Symbol) (Q : Tape)
    (hb : L.head?.getD none=none) :
    Quiet (program e a b) (addr e a b "restore1",((xs.map some).reverse++L,none,R),Q)
      (xs.length+2) (wc (addr e a b "copy") (none::L.tail) (xs.map some++none::R) Q) :=
  restore_work _ _ _ _ xs L R Q hb
    (by intro l r; exact jump_lookup e a b "restore1" "restore1Scan" 1 (by simp [nodes]) _ _)
    (by intro bit l r; simpa using lookup_restore1 e a b (l,some bit,r) Q)
    (by intro l r; simpa using lookup_restore1 e a b (l,none,r) Q)
    (reg e a b "restore1Scan" (by decide) (by decide))
    (reg e a b "copy" (by decide) (by decide))

 theorem copy_bits (e a b : Nat) (xs : Word) (L R V : List Symbol) :
    Quiet (program e a b) (wc (addr e a b "copy") L (xs.map some++R) (V,none,[])) (3*xs.length)
      (wc (addr e a b "copy") ((xs.map some).reverse++L) R
        ((xs.map some).reverse++V,none,[])) := by
  have h := process_one_bit (program e a b) (addr e a b "copy")
    (addr e a b "copyQR") (addr e a b "copyWR") id xs L R V
    (by intro bit l r v; exact lookup_copy e a b (l,some bit,r) (v,none,[]))
    (by intro bit l r v; exact jump_lookup e a b "copyQR" "copyWR" 7 (by simp [nodes]) _ _)
    (by intro bit l r v; exact jump_lookup e a b "copyWR" "copy" 2 (by simp [nodes]) _ _)
    (reg e a b "copy" (by decide) (by decide))
    (reg e a b "copyQR" (by decide) (by decide))
    (reg e a b "copyWR" (by decide) (by decide))
  simpa using h

 theorem beta_target_range (e a b : Nat) :
    addr e a b (if b=0 then "exp" else "beta0")<(program e a b).length := by
  by_cases hb : b=0
  · simpa [hb] using reg e a b "exp" (by decide) (by decide)
  · have hi : 0<(List.replicate b true).length := by simpa using Nat.pos_of_ne_zero hb
    have hm := emit_write_mem "beta" (List.replicate b true) "exp" 0 hi
    have hz : jump ("beta"++toString 0) (("beta"++toString 0)++"R")
        (if (List.replicate b true)[0]?.getD false then 10 else 9)∈nodes e a b := by
      simp only [nodes,List.mem_append]
      exact Or.inl (Or.inl (Or.inr hm))
    have hr := named_range e a b _ hz
    change addr e a b "beta0"<(program e a b).length at hr
    simpa only [hb,↓reduceIte] using hr

 theorem restore_second (e a b : Nat) (xs : Word) (L R : List Symbol) (Q : Tape)
    (hb : L.head?.getD none=none) :
    Quiet (program e a b) (addr e a b "copy",((xs.map some).reverse++L,none,R),Q)
      (xs.length+2)
      (wc (addr e a b (if b=0 then "exp" else "beta0")) (none::L.tail) (xs.map some++none::R) Q) :=
  restore_work _ _ _ _ xs L R Q hb
    (by intro l r; exact lookup_copy e a b (l,none,r) Q)
    (by intro bit l r; simpa using lookup_restore2 e a b (l,some bit,r) Q)
    (by intro l r; simpa using lookup_restore2 e a b (l,none,r) Q)
    (reg e a b "restore2Scan" (by decide) (by decide)) (beta_target_range e a b)

 theorem exp_end (e a b : Nat) (L R V : List Symbol) :
    Quiet (program e a b) (addr e a b "exp",(L,none,R),(V,none,[])) 2
      (addr e a b "queryBack",(L,none,R),(some false::V,none,[])) :=
  end_zero _ _ _ _ _ _ (by simpa using lookup_exp e a b (L,none,R) (V,none,[]))
    (jump_lookup e a b "expEndR" "queryBack" 7 (by simp [nodes]) _ _)
    (reg e a b "expEndR" (by decide) (by decide))
    (reg e a b "queryBack" (by decide) (by decide))

 theorem query_restore (e a b : Nat) (packet : Word) (W : Tape) :
    Quiet (program e a b) (addr e a b "queryBack",W,((packet.map some).reverse,none,[]))
      (packet.length+2) (qc (addr e a b "ask") W [none] (packet.map some++[none])) :=
  restore_query _ _ _ _ packet W
    (by intro l r; exact jump_lookup e a b "queryBack" "queryBackScan" 6 (by simp [nodes]) _ _)
    (by intro bit l r; simpa using lookup_queryScan e a b W (l,some bit,r))
    (by intro l r; simpa using lookup_queryScan e a b W (l,none,r))
    (reg e a b "queryBackScan" (by decide) (by decide))
    (reg e a b "ask" (by decide) (by decide))

 theorem query_finish (e a b : Nat) (A : Word→Bool) (packet : Word) (L R : List Symbol) :
    let Q : Tape := ([none],(packet.map some++[none]).head?.getD none,(packet.map some++[none]).tail)
    let c := (addr e a b "halt",(L,some (A packet),R),Q)
    Executes (PNP.OracleFuel.transition (machine (program e a b)) A)
      (qc (addr e a b "ask") (L,none,R) [none] (packet.map some++[none])) 2 c ∧
      machine (program e a b) c=.halt (some (A packet)) ∧
      transcript (program e a b) A 2
        (qc (addr e a b "ask") (L,none,R) [none] (packet.map some++[none]))=[packet] := by
  apply PNP.OracleOneQueryFinish.finish
  · exact PNP.OracleOneQueryFinish.queryWord_cursor packet [none]
  · exact lookup_ask e a b _ _
  · exact reg e a b "false" (by decide) (by decide)
  · exact reg e a b "true" (by decide) (by decide)
  · exact reg e a b "halt" (by decide) (by decide)
  · intro bit
    cases bit with
    | false => exact jump_lookup e a b "false" "halt" 4 (by simp [nodes]) _ _
    | true => exact jump_lookup e a b "true" "halt" 5 (by simp [nodes]) _ _
  · intro bit
    exact jump_lookup e a b "halt" "halt" 0 (by simp [nodes]) _ _

end PNP.OracleOneQueryStages
