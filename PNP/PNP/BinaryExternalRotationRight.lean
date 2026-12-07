import PNP.BinaryMovingPacketFuel
import PNP.BinaryExternalRotationCopy
import PNP.BinaryExternalRotationTables

/-! Reinstantiation in the initializer table: all installed instruction lookups
are proved in this containing program, including its changed return labels.

 Exact physical right rotation of the protected dispatcher/fuel packet.
The neighboring target symbol is held in one of three finite-control branches;
the terminal theorem is literal finite-tape equality, including blank extension. -/
namespace PNP.BinaryExternalRotationRight
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.SelectedDispatchCandidate (Block Ref)
open PNP.ExternalInitializerBlocks
open PNP.BinaryMovingPacketFuelCore
open PNP.BinaryExternalRotationTables
open PNP.BinaryMovingPacketRotationCore (copies_right)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem node_ref_lookup (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (a : Symbol)
    (hr : row[Encodable.encode a]?=some (ref target op)) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n row hb a
  rw [hr] at h
  simpa only [Option.map_some,ref,Nat.add_zero] using h

private theorem prefix_mem (i : Nat) (b : Block)
    (hi : (rightBlocks "ready")[i]?=some b) : b∈blocks :=
  right_mem b (List.mem_of_getElem? hi)

private theorem branch_mem_at (b : Nat) (hb : b<3) (i : Nat) (a : Block)
    (hi : (rightBranch b)[i]?=some a) : a∈blocks :=
  right_branch_mem b hb a (List.mem_of_getElem? hi)

private theorem delimiter_copy_mem (b : Nat) (hb : b<3) (a : Block)
    (ha : a∈copyOne ("R"++toString b++".del") 2
      [some ("R"++toString b++".fuel"),none,none]) : a∈blocks := by
  apply right_branch_mem b hb
  simp only [rightBranch,List.mem_append,ha,or_true,true_or]

private theorem fuel_copy_mem (b : Nat) (hb : b<3) (a : Block)
    (ha : a∈copyOne ("R"++toString b++".fuel") 2
      [some ("R"++toString b++".sep"),some ("R"++toString b++".fuel"),some ("R"++toString b++".fuel")]) : a∈blocks := by
  apply right_branch_mem b hb
  simp only [rightBranch,List.mem_append,ha,or_true,true_or]

private theorem separator_copy_mem (b : Nat) (hb : b<3) (a : Block)
    (ha : a∈copyOne ("R"++toString b++".sep") 2
      [none,some ("R"++toString b++".data"),none]) : a∈blocks := by
  apply right_branch_mem b hb
  simp only [rightBranch,List.mem_append,ha,or_true,true_or]

private theorem data_copy_mem (b : Nat) (hb : b<3) (a : Block)
    (ha : a∈copyOne ("R"++toString b++".data") 2
      [some ("R"++toString b++".data"),none,some ("R"++toString b++".data")]
      [badRef,ref ("R"++toString b++".first") 2,badRef]) : a∈blocks := by
  apply right_branch_mem b hb
  simp only [rightBranch,List.mem_append,ha,or_true,true_or]

/-- The forward scan stops at the counter's left delimiter. -/
private theorem reach_fuel (D : List Symbol) (fuel : Word) (L : List Symbol)
    (s : Symbol) (R : List Symbol) (hD : PNP.MovingPacketLayout.DataValid D) :
    Executes (step program) (front (addr "R.enter") D fuel L s R) (D.length+4)
      (PNP.BinaryCounter.field (addr "R.cross") (markedLeft D L s) fuel (some false::R)) := by
  have he := prefix_mem 0 (jump "R.enter" "R.mark" 2) rfl
  have hm := prefix_mem 1 (node "R.mark" [ref "R.advance" 4,badRef,badRef]) rfl
  have ha := prefix_mem 2 (jump "R.advance" "R.scanD" 2) rfl
  have hd := prefix_mem 3 (node "R.scanD" [ref "R.scanD" 2,ref "R.cross" 2,ref "R.scanD" 2]) rfl
  have hc := prefix_mem 4 (node "R.cross" [ref "R.scanFuel" 2,badRef,badRef]) rfl
  apply visit program (addr "R.enter") (addr "R.mark") (addr "R.advance") (addr "R.scanD")
    (addr "R.cross") D fuel L s R
  · exact jump_lookup _ _ _ he s
  · exact node_ref_lookup _ _ _ _ hm none rfl
  · exact jump_lookup _ _ _ ha (some false)
  · intro a ha'; rcases hD a ha' with rfl|rfl
    · exact node_ref_lookup _ _ _ _ hd none rfl
    · exact node_ref_lookup _ _ _ _ hd (some true) rfl
  · exact node_ref_lookup _ _ _ _ hd (some false) rfl
  · exact node_range _ _ hm
  · exact jump_range _ _ _ ha
  · exact node_range _ _ hd
  · exact node_range _ _ hc

/-- Locate and remember the target neighbor; the two backward steps put the
head on the fuel's last delimiter, ready for copying from right to left. -/
theorem prepare (D : List Symbol) (fuel : Word) (L : List Symbol)
    (s : Symbol) (R : List Symbol) (hD : PNP.MovingPacketLayout.DataValid D) :
    Executes (step program) (front (addr "R.enter") D fuel L s R) (D.length+fuel.length+10)
      (addr ("R"++toString (Encodable.encode (R.head?.getD none))++".del"),
       (fuel.map some).reverse++none::markedLeft D L s,none,some false::some false::R.tail) := by
  let a := R.head?.getD none
  let b := Encodable.encode a
  have hb : b<3 := symbol_lt_three a
  have hc := prefix_mem 4 (node "R.cross" [ref "R.scanFuel" 2,badRef,badRef]) rfl
  have hf := prefix_mem 5 (node "R.scanFuel" [ref "R.end" 2,ref "R.scanFuel" 2,ref "R.scanFuel" 2]) rfl
  have he := prefix_mem 6 (node "R.end" [badRef,ref "R.capture" 2,badRef]) rfl
  have hx := prefix_mem 7 (node "R.capture" ((List.range 3).map fun j => ref ("R.back"++toString j) 4)) rfl
  have hbck := branch_mem_at b hb 0 (jump ("R.back"++toString b) ("R"++toString b++".skip") 1) rfl
  have hskip := branch_mem_at b hb 1 (jump ("R"++toString b++".skip") ("R"++toString b++".del") 1) rfl
  have h₀ := reach_fuel D fuel L s R hD
  have h₁ : step program (PNP.BinaryCounter.field (addr "R.cross") (markedLeft D L s) fuel (some false::R))=
      some (cursor (addr "R.scanFuel") (none::markedLeft D L s) (fuel.map some++none::some false::R)) := by
    apply node_step_auto "R.cross" "R.scanFuel" _ 2 hc rfl
    rfl
  have h₂ := scan_right program (addr "R.scanFuel") (fuel.map some) (none::markedLeft D L s)
    (none::some false::R) (node_range _ _ hf) (by
      intro x hx'; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx'
      cases v <;> exact node_ref_lookup _ _ _ _ hf _ rfl)
  have h₃ : step program (cursor (addr "R.scanFuel") ((fuel.map some).reverse++none::markedLeft D L s)
      (none::some false::R))=
      some (addr "R.end",none::((fuel.map some).reverse++none::markedLeft D L s),some false,R) := by
    apply node_step_auto "R.scanFuel" "R.end" _ 2 hf rfl
    rfl
  have h₄ : step program (addr "R.end",none::((fuel.map some).reverse++none::markedLeft D L s),some false,R)=
      some (addr "R.capture",some false::none::((fuel.map some).reverse++none::markedLeft D L s),a,R.tail) := by
    apply node_step_auto "R.end" "R.capture" _ 2 he rfl
    rfl
  have h₅ : step program (addr "R.capture",some false::none::((fuel.map some).reverse++none::markedLeft D L s),a,R.tail)=
      some (addr ("R.back"++toString b),some false::none::((fuel.map some).reverse++none::markedLeft D L s),some false,R.tail) := by
    apply node_step_auto "R.capture" ("R.back"++toString b) _ 4 hx
    · change ((List.range 3).map fun j => ref ("R.back"++toString j) 4)[b]?=_
      rw [List.getElem?_map,List.getElem?_range hb]
      rfl
    · rfl
  have h₆ : step program (addr ("R.back"++toString b),some false::none::((fuel.map some).reverse++none::markedLeft D L s),some false,R.tail)=
      some (addr ("R"++toString b++".skip"),none::((fuel.map some).reverse++none::markedLeft D L s),some false,some false::R.tail) := by
    exact jump_step_auto _ _ _ hbck rfl
  have h₇ : step program (addr ("R"++toString b++".skip"),none::((fuel.map some).reverse++none::markedLeft D L s),some false,some false::R.tail)=
      some (addr ("R"++toString b++".del"),(fuel.map some).reverse++none::markedLeft D L s,none,some false::some false::R.tail) := by
    exact jump_step_auto _ _ _ hskip rfl
  have h := executes_trans h₀ (Executes.next h₁ (executes_trans h₂
    (Executes.next h₃ (Executes.next h₄ (Executes.next h₅
      (Executes.next h₆ (Executes.next h₇ (Executes.refl _))))))))
  simp only [List.length_map,b,a] at h
  convert h using 1
  omega

/-- Backwards copying transfers every packet cell one position right. The
source neighbor remembered in finite control is restored at the new target head. -/
theorem copy_packet (D : List Symbol) (fuel : Word) (L : List Symbol)
    (s a : Symbol) (R : List Symbol) (hD : PNP.MovingPacketLayout.DataValid D) :
    Executes (step program)
      (addr ("R"++toString (Encodable.encode a)++".del"),
       (fuel.map some).reverse++none::markedLeft D L s,none,some false::some false::R)
      (4*D.length+4*fuel.length+16)
      (front (addr "ready") D fuel (s::L) a R) := by
  let b := Encodable.encode a
  let p := "R"++toString b
  have hb : b<3 := symbol_lt_three a
  have hdel := PNP.BinaryExternalRotationCopy.copy_right (p++".del") (p++".fuel")
    [some (p++".fuel"),none,none] (List.replicate 3 badRef)
    (delimiter_copy_mem b hb) none rfl
    ((fuel.map some).reverse++none::markedLeft D L s) (some false::some false::R)
  simp only [List.tail_cons] at hdel
  obtain ⟨g,hfuel⟩ := copies_right program (addr (p++".fuel")) (fuel.map some).reverse
    (markedLeft D L s) (none::some false::R) none none (by
      intro x hx l r gap
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      have he : ([some (p++".sep"),some (p++".fuel"),some (p++".fuel")][Encodable.encode (some v)]?).join=
          some (p++".fuel") := by cases v <;> rfl
      simpa only [List.tail_cons] using PNP.BinaryExternalRotationCopy.copy_right
        (p++".fuel") (p++".fuel")
        [some (p++".sep"),some (p++".fuel"),some (p++".fuel")] (List.replicate 3 badRef)
        (fuel_copy_mem b hb) (some v) he l (gap::r))
  simp only [List.reverse_reverse,List.length_reverse,List.length_map] at hfuel
  have hblank := PNP.BinaryExternalRotationCopy.copy_right (p++".fuel") (p++".sep")
    [some (p++".sep"),some (p++".fuel"),some (p++".fuel")] (List.replicate 3 badRef)
    (fuel_copy_mem b hb) none rfl (markedLeft D L s) (g::(fuel.map some++none::some false::R))
  simp only [List.tail_cons] at hblank
  have hsep := PNP.BinaryExternalRotationCopy.copy_right (p++".sep") (p++".data")
    [none,some (p++".data"),none] (List.replicate 3 badRef)
    (separator_copy_mem b hb) (some false) rfl (D.reverse++some false::s::L)
    (none::none::(fuel.map some++none::some false::R))
  simp only [List.tail_cons] at hsep
  obtain ⟨g',hdata⟩ := copies_right program (addr (p++".data")) D.reverse
    (s::L) (some false::none::(fuel.map some++none::some false::R)) (some false) (some false) (by
      intro x hx l r gap
      have he : ([some (p++".data"),none,some (p++".data")][Encodable.encode x]?).join=some (p++".data") := by
        rcases hD x (List.mem_reverse.mp hx) with rfl|rfl <;> rfl
      simpa only [List.tail_cons] using PNP.BinaryExternalRotationCopy.copy_right
        (p++".data") (p++".data") [some (p++".data"),none,some (p++".data")]
        [badRef,ref (p++".first") 2,badRef] (data_copy_mem b hb) x he l (gap::r))
  simp only [List.reverse_reverse,List.length_reverse] at hdata
  have hsource := data_copy_mem b hb _ (PNP.ExternalRotationCopyNodes.source_mem (p++".data") 2
    [some (p++".data"),none,some (p++".data")] [badRef,ref (p++".first") 2,badRef])
  have hfirst := branch_mem_at b hb 27 (jump (p++".first") (p++".back") 3) rfl
  have hback := branch_mem_at b hb 28 (jump (p++".back") (p++".head") 1) rfl
  have hhead := branch_mem_at b hb 29 (jump (p++".head") "ready" (b+3)) rfl
  let rest := D++some false::none::(fuel.map some++none::some false::R)
  have h₁ : step program (addr (p++".data"),s::L,some false,g'::rest)=
      some (addr (p++".first"),some false::s::L,g',rest) := by
    apply node_step_auto (p++".data") (p++".first") _ 2 hsource rfl
    rfl
  have h₂ : step program (addr (p++".first"),some false::s::L,g',rest)=
      some (addr (p++".back"),some false::s::L,none,rest) := by
    exact jump_step_auto _ _ _ hfirst rfl
  have h₃ : step program (addr (p++".back"),some false::s::L,none,rest)=
      some (addr (p++".head"),s::L,some false,none::rest) := by
    exact jump_step_auto _ _ _ hback rfl
  have h₄ : step program (addr (p++".head"),s::L,some false,none::rest)=
      some (front (addr "ready") D fuel (s::L) a R) := by
    apply jump_step_auto _ _ _ hhead
    simp only [packet,List.cons_append,List.append_assoc]
    exact PNP.BinaryMovingPacketRotationCore.write_action a _
  have h := executes_trans hdel (executes_trans hfuel (executes_trans hblank
    (executes_trans hsep (executes_trans hdata
      (Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.next h₄ (Executes.refl _)))))))))
  convert h using 1
  omega

/-- The entire supplied right adapter, at its exact physical runtime. The
right target tape may be empty: its default blank is copied back explicitly. -/
theorem packet_move_right (D : List Symbol) (fuel : Word) (L : List Symbol)
    (s : Symbol) (R : List Symbol) (hD : PNP.MovingPacketLayout.DataValid D) :
    Executes (step program)
      (addr "R.enter",L,s,PNP.MovingPacketLayout.packet D fuel++R)
      (5*(PNP.MovingPacketLayout.packet D fuel).length+1)
      (addr "ready",s::L,R.head?.getD none,PNP.MovingPacketLayout.packet D fuel++R.tail) := by
  have hp := prepare D fuel L s R hD
  have hc := copy_packet D fuel L s (R.head?.getD none) R.tail hD
  have h := executes_trans hp hc
  simp only [PNP.BinaryMovingPacketFuel.front_eq] at h
  convert h using 1
  rw [PNP.MovingPacketLayout.packet_length]
  omega

/-- The same exact count consists of ordinary three-symbol TM0 transitions. -/
theorem actual_moves (D : List Symbol) (fuel : Word) (L : List Symbol)
    (s : Symbol) (R : List Symbol) (hD : PNP.MovingPacketLayout.DataValid D) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (addr "R.enter",L,s,PNP.MovingPacketLayout.packet D fuel++R))
      (5*(PNP.MovingPacketLayout.packet D fuel).length+1)
      (toConfig (addr "ready",s::L,R.head?.getD none,PNP.MovingPacketLayout.packet D fuel++R.tail)) :=
  executes_toTM0 program (packet_move_right D fuel L s R hD)

end PNP.BinaryExternalRotationRight
