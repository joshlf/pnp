import PNP.BinaryExternalRotationCopy
import PNP.BinaryExternalRotationTables
import Mathlib.Tactic.Tauto

/-! Reinstantiation in the initializer table: all installed instruction lookups
are proved in this containing program, including its changed return labels.

 The literal left packet rotation. The old target head is remembered in one
of three control branches. Every copied cell, return scan, and fence restoration
is counted; the finite tape representation is preserved without trimming. -/
namespace PNP.BinaryExternalRotationLeft
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.SelectedDispatchCandidate (Block Ref)
open  PNP.ExternalInitializerBlocks
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.BinaryExternalRotationTables
open PNP.BinaryMovingPacketFuelCore (packet front reverseCursor scan_left)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem node_compat (n : String) (rs : List Ref) :
    PNP.ExternalInitializerCandidate.node n rs=PNP.MovingPacketCandidate.node n rs := rfl
private theorem go_compat (n out : String) (op : Nat) :
    PNP.ExternalInitializerCandidate.go n out op=PNP.MovingPacketCandidate.jump n out op := rfl
attribute [local simp] node_compat go_compat

private theorem row_lookup (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (a : Symbol)
    (hr : row[Encodable.encode a]?=some (ref target op)) :
    lookup program (addr n) a=some (addr target,op) := by
  rw [node_lookup n row hb a,hr]
  rfl

/-- The left-rotation copies its two segments and all intervening delimiters. -/
private theorem copying (D : List Symbol) (fuel : Word) (L R : List Symbol) (s : Symbol)
    (hD : ∀a∈D,a=none ∨ a=some true) :
    let p := "L"++toString (Encodable.encode s)
    Executes (step program)
      (cursor (addr (p++".data")) (none::some false::L)
        (D++some false::none::(fuel.map some++none::some false::R)))
      (4*D.length+4*fuel.length+12)
      (addr (p++".end"),none::none::((fuel.map some).reverse++none::some false::
        (D.reverse++some false::L)),some false,R) := by
  let p := "L"++toString (Encodable.encode s)
  have hm := left_branch_mem (Encodable.encode s) (symbol_lt_three s)
  have hd : ∀b∈copyOne (p++".data") 1
      [some (p++".data"),some (p++".del"),some (p++".data")],b∈blocks := by
    intro b hb
    apply hm b
    simp only [leftBranch,List.mem_append]
    dsimp only [p] at hb
    tauto
  have hb : ∀b∈copyOne (p++".del") 1 [some (p++".fuel"),none,none],b∈blocks := by
    intro b hb
    apply hm b
    simp only [leftBranch,List.mem_append]
    dsimp only [p] at hb
    tauto
  have hf : ∀b∈copyOne (p++".fuel") 1
      [some (p++".end"),some (p++".fuel"),some (p++".fuel")],b∈blocks := by
    intro b hb
    apply hm b
    simp only [leftBranch,List.mem_append]
    dsimp only [p] at hb
    tauto
  obtain ⟨g,h₁⟩ := PNP.BinaryMovingPacketRotationCore.copies_left program (addr (p++".data"))
    D (some false::L) (none::(fuel.map some++none::some false::R)) none (some false) (by
      intro a ha l r g
      exact PNP.BinaryExternalRotationCopy.copy_left (p++".data") (p++".data") _ _ hd a
        (by rcases hD a ha with rfl|rfl <;> rfl) (g::l) r)
  have h₂ := PNP.BinaryExternalRotationCopy.copy_left (p++".data") (p++".del") _ _ hd
    (some false) rfl (g::(D.reverse++some false::L))
    (none::(fuel.map some++none::some false::R))
  have h₃ := PNP.BinaryExternalRotationCopy.copy_left (p++".del") (p++".fuel") _ _ hb
    none rfl (some false::some false::(D.reverse++some false::L))
    (fuel.map some++none::some false::R)
  obtain ⟨g',h₄⟩ := PNP.BinaryMovingPacketRotationCore.copies_left program (addr (p++".fuel"))
    (fuel.map some) (none::some false::(D.reverse++some false::L))
    (some false::R) none none (by
      intro a ha l r g
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact PNP.BinaryExternalRotationCopy.copy_left (p++".fuel") (p++".fuel") _ _ hf (some b)
        (by cases b <;> rfl) (g::l) r)
  have h₅ := PNP.BinaryExternalRotationCopy.copy_left (p++".fuel") (p++".end") _ _ hf
    none rfl (g'::((fuel.map some).reverse++none::some false::(D.reverse++some false::L)))
    (some false::R)
  dsimp only [cursor,List.tail_cons,List.head?_cons,Option.getD_some] at h₂ h₃ h₅
  have h := executes_trans h₁ (executes_trans h₂ (executes_trans h₃ (executes_trans h₄ h₅)))
  convert h using 1
  simp only [List.length_map]
  omega

/-- Return over the copied packet, restore its first blank, and move onto the
literal previous target cell, including the default blank when L is empty. -/
private theorem returning (D : List Symbol) (fuel : Word) (L R : List Symbol) (s : Symbol)
    (hD : ∀a∈D,a=none ∨ a=some true) :
    let p := "L"++toString (Encodable.encode s)
    Executes (step program)
      (addr (p++".end"),none::none::((fuel.map some).reverse++none::some false::
        (D.reverse++some false::L)),some false,R)
      (D.length+fuel.length+11)
      (addr "rotate.back",L.tail,L.head?.getD none,packet D fuel++s::R) := by
  let p := "L"++toString (Encodable.encode s)
  have hm := left_branch_mem (Encodable.encode s) (symbol_lt_three s)
  let back := (fuel.map some).reverse++none::some false::(D.reverse++some false::L)
  have h₁ := node_step_auto (p++".end") (p++".writeFence")
    [badRef,ref (p++".writeFence") 1,badRef] 1
    (hm _ (by simp [leftBranch,p])) (t:=(none::none::back,some false,R)) rfl (by rfl)
  have h₂ := jump_step_auto (p++".writeFence") (p++".toOldEnd") 4
    (hm _ (by simp [leftBranch,p])) (t:=(none::back,none,some false::R)) (by rfl)
  have h₃ := jump_step_auto (p++".toOldEnd") (p++".oldHead") 2
    (hm _ (by simp [leftBranch,p])) (t:=(none::back,some false,some false::R)) (by rfl)
  have h₄ := jump_step_auto (p++".oldHead") (p++".retStart") (Encodable.encode s+3)
    (hm _ (by simp [leftBranch,p])) (t:=(some false::none::back,some false,R))
    (PNP.BinaryMovingPacketRotationCore.write_action s _)
  have h₅ := jump_step_auto (p++".retStart") (p++".retFence") 1
    (hm _ (by simp [leftBranch,p])) (t:=(some false::none::back,s,R)) (by rfl)
  have h₆ := node_step_auto (p++".retFence") (p++".retDel")
    [badRef,ref (p++".retDel") 1,badRef] 1
    (hm _ (by simp [leftBranch,p])) (t:=(none::back,some false,s::R)) rfl (by rfl)
  have h₇ := node_step_auto (p++".retDel") (p++".retFuel")
    [ref (p++".retFuel") 1,badRef,badRef] 1
    (hm _ (by simp [leftBranch,p])) (t:=(back,none,some false::s::R)) rfl (by rfl)
  have hscan := scan_left program (addr (p++".retFuel")) (fuel.map some).reverse
    (none::some false::(D.reverse++some false::L)) (none::some false::s::R)
    (node_range _ [ref (p++".retSep") 1,ref (p++".retFuel") 1,ref (p++".retFuel") 1]
      (hm _ (by simp [leftBranch,p]))) (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      apply row_lookup (p++".retFuel") (p++".retFuel")
        [ref (p++".retSep") 1,ref (p++".retFuel") 1,ref (p++".retFuel") 1] 1
        (hm _ (by simp [leftBranch,p])) (some b)
      cases b <;> rfl)
  simp only [List.reverse_reverse,List.length_reverse,List.length_map] at hscan
  have h₈ := node_step_auto (p++".retFuel") (p++".retSep")
    [ref (p++".retSep") 1,ref (p++".retFuel") 1,ref (p++".retFuel") 1] 1
    (hm _ (by simp [leftBranch,p]))
    (t:=(some false::(D.reverse++some false::L),none,fuel.map some++none::some false::s::R)) rfl (by rfl)
  have h₉ := node_step_auto (p++".retSep") (p++".retData")
    [badRef,ref (p++".retData") 1,badRef] 1
    (hm _ (by simp [leftBranch,p]))
    (t:=(D.reverse++some false::L,some false,none::(fuel.map some++none::some false::s::R))) rfl (by rfl)
  have hdata := scan_left program (addr (p++".retData")) D.reverse (some false::L)
    (some false::none::(fuel.map some++none::some false::s::R))
    (node_range _ [ref (p++".retData") 1,ref (p++".finish") 3,ref (p++".retData") 1]
      (hm _ (by simp [leftBranch,p]))) (by
      intro a ha
      apply row_lookup (p++".retData") (p++".retData")
        [ref (p++".retData") 1,ref (p++".finish") 3,ref (p++".retData") 1] 1
        (hm _ (by simp [leftBranch,p])) a
      rcases hD a (List.mem_reverse.mp ha) with rfl|rfl <;> rfl)
  simp only [List.reverse_reverse,List.length_reverse] at hdata
  have h₁₀ := node_step_auto (p++".retData") (p++".finish")
    [ref (p++".retData") 1,ref (p++".finish") 3,ref (p++".retData") 1] 3
    (hm _ (by simp [leftBranch,p]))
    (t:=(L,some false,D++some false::none::(fuel.map some++none::some false::s::R))) rfl (by rfl)
  have h₁₁ := jump_step_auto (p++".finish") "rotate.back" 1
    (hm _ (by simp [leftBranch,p]))
    (t:=(L,none,D++some false::none::(fuel.map some++none::some false::s::R))) (by rfl)
  dsimp only [left,right,write,reverseCursor,List.tail_cons,List.head?_cons,Option.getD_some,back]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇ hscan h₈ h₉ hdata h₁₀ h₁₁
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.next h₄
    (Executes.next h₅ (Executes.next h₆ (Executes.next h₇ (executes_trans hscan
      (Executes.next h₈ (Executes.next h₉ (executes_trans hdata
        (Executes.next h₁₀ (Executes.next h₁₁ (Executes.refl _)))))))))))))
  convert h using 1
  · omega
  · simp [packet,List.append_assoc]

/-- Exact left movement of the packet across the current target symbol. -/
theorem packet_move_left (D : List Symbol) (fuel : Word) (L : List Symbol) (s : Symbol)
    (R : List Symbol) (hD : ∀a∈D,a=none ∨ a=some true) :
    Executes (step program) (addr "L.enter",L,s,packet D fuel++R)
      (5*(packet D fuel).length+1)
      (addr "rotate.back",L.tail,L.head?.getD none,packet D fuel++s::R) := by
  let p := "L"++toString (Encodable.encode s)
  have hm := left_branch_mem (Encodable.encode s) (symbol_lt_three s)
  have hentry : node "L.enter" ((List.range 3).map fun b =>ref ("L"++toString b++".advance") 4)∈blocks :=
    left_mem _ (List.mem_of_getElem? (show (leftBlocks "rotate.back")[0]?=some _ from rfl))
  have h₁ := node_step_auto "L.enter" (p++".advance")
    ((List.range 3).map fun b =>ref ("L"++toString b++".advance") 4) 4 hentry
    (t:=(L,s,packet D fuel++R)) (by cases s with
      | none => rfl
      | some b => cases b <;> rfl) (by rfl)
  have h₂ := jump_step_auto (p++".advance") (p++".skip") 2
    (hm _ (by simp [leftBranch,p]))
    (t:=(L,some false,packet D fuel++R)) (by rfl)
  have h₃ := node_step_auto (p++".skip") (p++".data")
    [ref (p++".data") 2,badRef,badRef] 2
    (hm _ (by simp [leftBranch,p]))
    (t:=(some false::L,none,(D++some false::none::(fuel.map some++[none,some false]))++R)) rfl (by rfl)
  have hc := copying D fuel L R s hD
  have hr := returning D fuel L R s hD
  dsimp only [write,right,packet,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons] at h₁ h₂ h₃
  dsimp only [cursor] at hc
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h₁ h₂ h₃ hc hr
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (executes_trans hc hr)))
  convert h using 1
  · simp [packet]
  · simp [packet]
    omega

end PNP.BinaryExternalRotationLeft
