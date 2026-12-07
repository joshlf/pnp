import PNP.ExternalInitializerBlocks
import PNP.BinaryExternalCrossCore
import PNP.BinaryExternalInsertCore

/-!
# Counted Field Crossing and Blank Insertion in the Initializer Table (`PNP.BinaryExternalHelpers`)

This module instantiates the generic multi-field scanning (`BinaryExternalCrossCore`)
and single-blank insertion (`BinaryExternalInsertCore`) lemmas inside the
concrete `ExternalInitializerCandidate.program` table:

- Block-membership lookup helpers (`node_ref_lookup`, `bits_bit`, `bits_blank`,
  `bits_range`, `bits_target_range`) and single-field scans (`bits_right`,
  `bits_left`).
- Multi-field crossings (`cross_right`, `cross_left`) across a nonempty list of
  blank-delimited Boolean words `ws` in exact cost `total ws + ws.length + 1`.
- Blank-insertion execution (`insert_blank`) shifting a word `w` one cell right
  into an explicitly reserved trailing blank in exact cost `5 * w.length + 5`.
-/
namespace PNP.BinaryExternalHelpers
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryMovingPacketFuelCore
open PNP.SelectedDispatchCandidate (Block Ref)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryExternalCrossCore
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Resolves an instruction lookup for named node `n` on symbol `a` whenever
`node n rs ∈ blocks` and entry `a` of `rs` is `ref target op`. -/
 theorem node_ref_lookup (n target : String) (rs : List Ref) (op : Nat)
    (hb : node n rs∈blocks) (a : Symbol) (hr : rs[Encodable.encode a]?=some (ref target op)) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n rs hb a
  rw [hr] at h
  simpa only [Option.map_some,ref,Nat.add_zero] using h

/-- A `bits` scanner node loops on every Boolean symbol `some b` with move
opcode `dir`. -/
 theorem bits_bit (n target : String) (dir op : Nat)
    (hm : bits n dir target op∈blocks) (b : Bool) :
    lookup program (addr n) (some b)=some (addr n,dir) := by
  cases b <;> exact node_ref_lookup n n _ dir hm _ rfl

/-- A `bits` scanner node transitions to `target` with opcode `op` upon reading
blank `none`. -/
 theorem bits_blank (n target : String) (dir op : Nat)
    (hm : bits n dir target op∈blocks) :
    lookup program (addr n) none=some (addr target,op) :=
  node_ref_lookup n target _ op hm _ rfl

/-- The resolved address of any installed `bits` node is in bounds of `program`. -/
 theorem bits_range (n target : String) (dir op : Nat)
    (hm : bits n dir target op∈blocks) : addr n<program.length := node_range n _ hm

/-- The exit target address of any installed `bits` node is in bounds of
`program`. -/
 theorem bits_target_range (n target : String) (dir op : Nat)
    (hm : bits n dir target op∈blocks) : addr target<program.length :=
  node_target_range n target _ op hm none rfl

/-- Rightward `bits` scan across an encoded Boolean word `w` in `w.length`
steps. -/
 theorem bits_right (n target : String) (op : Nat) (w : Word) (L R : List Symbol)
    (hm : bits n 2 target op∈blocks) :
    Executes (step program) (cursor (addr n) L (w.map some++R)) w.length
      (cursor (addr n) ((w.map some).reverse++L) R) := by
  simpa only [List.length_map] using scan_right program (addr n) (w.map some) L R
    (bits_range n target 2 op hm) (by
      intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact bits_bit n target 2 op hm b)

/-- Leftward `bits` scan across an encoded Boolean word `w` in `w.length`
steps. -/
 theorem bits_left (n target : String) (op : Nat) (w : Word) (L R : List Symbol)
    (hm : bits n 1 target op∈blocks) :
    Executes (step program) (reverseCursor (addr n) (w.map some++L) R) w.length
      (reverseCursor (addr n) L ((w.map some).reverse++R)) := by
  simpa only [List.length_map] using scan_left program (addr n) (w.map some) L R
    (bits_range n target 1 op hm) (by
      intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact bits_bit n target 1 op hm b)

/-- Extracts the entry `go` block from an installed `cross` gadget. -/
 theorem cross_entry_mem (n out : String) (dir k : Nat)
    (hsub : ∀ b∈cross n dir out k,b∈blocks) : go n (n++".0") dir∈blocks :=
  hsub _ (by simp [cross])

/-- Extracts the `i`-th per-field `bits` block (`i < k`) from an installed
`cross` gadget. -/
 theorem cross_scan_mem (n out : String) (dir k i : Nat) (hi : i<k)
    (hsub : ∀ b∈cross n dir out k,b∈blocks) :
    bits (n++"."++toString i) dir (if i+1=k then out else n++"."++toString (i+1))
      (if i+1=k then 3 else dir)∈blocks := by
  apply hsub
  simp only [cross,List.mem_append,List.mem_map]
  exact Or.inr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- Rightward traversal across a nonempty chain of blank-delimited words `ws`
via an installed `cross n 2 out ws.length` gadget in exact cost
`total ws + ws.length + 1`. -/
 theorem cross_right (n out : String) (ws : List Word) (L R : List Symbol)
    (hne : ws≠[]) (hsub : ∀ b∈cross n 2 out ws.length,b∈blocks) :
    Executes (step program) (addr n,L,none,fieldChain ws++R)
      (total ws+ws.length+1) (addr out,passed ws L,none,R) := by
  have hp := cross_entry_mem n out 2 ws.length hsub
  have hh (i : Nat) (hi : i<ws.length) := cross_scan_mem n out 2 ws.length i hi hsub
  have hw : 0<ws.length := by cases ws <;> simp_all
  have hlast := hh (ws.length-1) (by omega)
  have he : ws.length-1+1=ws.length := by omega
  simp only [he,↓reduceIte] at hlast
  have hi : step program (addr n,L,none,fieldChain ws++R)=
      some (cursor (addr (n++".0")) (none::L) (fieldChain ws++R)) := go_step_auto _ _ _ hp rfl
  have h := scan_fields_right program (fun i => addr (n++"."++toString i)) (addr out) ws L R hne
    (fun i hi => bits_range _ _ _ _ (hh i hi)) (bits_target_range _ _ _ _ hlast)
    (fun i hi b => bits_bit _ _ _ _ (hh i hi) b) (by
      intro i hi
      have hd := bits_blank _ _ _ _ (hh i hi)
      split_ifs at hd ⊢ <;> exact hd)
  simp only [show n++"."++toString (0 : Nat)=n++".0" by rw [String.append_assoc]; rfl] at h
  simpa only [Nat.add_comm] using Executes.next hi h

/-- Leftward traversal across a nonempty chain of blank-delimited words `ws`
via an installed `cross n 1 out ws.length` gadget in exact cost
`total ws + ws.length + 1`. -/
 theorem cross_left (n out : String) (ws : List Word) (L R : List Symbol)
    (hne : ws≠[]) (hsub : ∀ b∈cross n 1 out ws.length,b∈blocks) :
    Executes (step program) (addr n,fieldChain ws++L,none,R)
      (total ws+ws.length+1) (addr out,L,none,passed ws R) := by
  have hp := cross_entry_mem n out 1 ws.length hsub
  have hh (i : Nat) (hi : i<ws.length) := cross_scan_mem n out 1 ws.length i hi hsub
  have hw : 0<ws.length := by cases ws <;> simp_all
  have hlast := hh (ws.length-1) (by omega)
  have he : ws.length-1+1=ws.length := by omega
  simp only [he,↓reduceIte] at hlast
  have hi : step program (addr n,fieldChain ws++L,none,R)=
      some (reverseCursor (addr (n++".0")) (fieldChain ws++L) (none::R)) := go_step_auto _ _ _ hp rfl
  have h := scan_fields_left program (fun i => addr (n++"."++toString i)) (addr out) ws L R hne
    (fun i hi => bits_range _ _ _ _ (hh i hi)) (bits_target_range _ _ _ _ hlast)
    (fun i hi b => bits_bit _ _ _ _ (hh i hi) b) (by
      intro i hi
      have hd := bits_blank _ _ _ _ (hh i hi)
      split_ifs at hd ⊢ <;> exact hd)
  simp only [show n++"."++toString (0 : Nat)=n++".0" by rw [String.append_assoc]; rfl] at h
  simpa only [Nat.add_comm] using Executes.next hi h

/-- Extracts the `i`-th block from an installed `insertBlank n out` gadget. -/
 theorem insert_mem (n out : String) (hsub : ∀ b∈insertBlank n out,b∈blocks)
    (i : Nat) (b : Block) (hi : (insertBlank n out)[i]?=some b) : b∈blocks :=
  hsub b (List.mem_of_getElem? hi)

/-- Inserts a leading blank before word `w` by shifting `w` one cell right into
the explicitly reserved trailing blank (`w ++ [none, none] ↦ [none] ++ w ++
[none]`), taking exact cost `5 * w.length + 5`. -/
 theorem insert_blank (n out : String) (w : Word) (L R : List Symbol)
    (hsub : ∀ b∈insertBlank n out,b∈blocks) :
    Executes (step program) (addr n,L,none,w.map some++none::none::R) (5*w.length+5)
      (addr out,L,none,none::(w.map some++none::R)) := by
  have he := insert_mem n out hsub 0 (go n (n++".scan") 2) rfl
  have hs := insert_mem n out hsub 1 (bits (n++".scan") 2 (n++".back") 1) rfl
  have hb := insert_mem n out hsub 2 (row (n++".back") (ref (n++".finishR") 2)
    (ref (n++".w0") 2) (ref (n++".w1") 2)) rfl
  have hw (b : Bool) : go (n++".w"++toString (if b then 1 else 0 : Nat))
      (n++".ret"++toString (if b then 1 else 0 : Nat)) (Encodable.encode (some b : Symbol)+3)∈blocks := by
    cases b
    · exact insert_mem n out hsub 3 _ rfl
    · exact insert_mem n out hsub 5 _ rfl
  have hr (b : Bool) : go (n++".ret"++toString (if b then 1 else 0 : Nat)) (n++".skip") 1∈blocks := by
    cases b
    · exact insert_mem n out hsub 4 _ rfl
    · exact insert_mem n out hsub 6 _ rfl
  have hk := insert_mem n out hsub 7 (go (n++".skip") (n++".back") 1) rfl
  have hf := insert_mem n out hsub 8 (go (n++".finishR") (n++".finishL") 3) rfl
  have hl := insert_mem n out hsub 9 (go (n++".finishL") out 1) rfl
  apply PNP.BinaryExternalInsertCore.inserts program (addr n) (addr (n++".scan")) (addr (n++".back"))
    (addr (n++".finishR")) (addr (n++".finishL")) (addr out) (addr (n++".skip"))
    (fun b => addr (n++".w"++toString (if b then 1 else 0 : Nat)))
    (fun b => addr (n++".ret"++toString (if b then 1 else 0 : Nat))) w L R
  · exact go_lookup _ _ _ he none
  · exact bits_bit _ _ _ _ hs
  · exact bits_blank _ _ _ _ hs
  · intro b; cases b <;> exact node_ref_lookup _ _ _ _ hb _ (by simp [String.append_assoc]; rfl)
  · intro b a; exact go_lookup _ _ _ (hw b) a
  · intro b; exact go_lookup _ _ _ (hr b) (some b)
  · intro b; exact go_lookup _ _ _ hk (some b)
  · exact node_ref_lookup _ _ _ _ hb none rfl
  · intro a; exact go_lookup _ _ _ hf a
  · exact go_lookup _ _ _ hl none
  · exact bits_range _ _ _ _ hs
  · exact node_range _ _ hb
  · exact go_range _ _ _ hf
  · exact go_range _ _ _ hl
  · exact node_target_range _ _ _ _ hl none rfl
  · exact go_range _ _ _ hk
  · intro b; exact go_range _ _ _ (hw b)
  · intro b; exact go_range _ _ _ (hr b)

end PNP.BinaryExternalHelpers
