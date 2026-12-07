import PNP.BinaryMovingPacketRotationCore
import PNP.ExternalRotationCopyNodes

/-! Reinstantiation in the initializer table: all installed instruction lookups
are proved in this containing program, including its changed return labels.

 The candidate's copyOne fragments execute four actual tape transitions.
Their source-cell value selects a finite-control branch; no numerical tape
operation, scan, or relocation cost is hidden in these lemmas. -/
namespace PNP.BinaryExternalRotationCopy
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.SelectedDispatchCandidate (Ref)
open  PNP.ExternalInitializerBlocks PNP.ExternalRotationCopyNodes
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 3000000

private theorem tag_bound (s : Symbol) : Encodable.encode s<3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Literal left-copy fragment, including its advance to the next source. -/
theorem copy_left (n next : String) (targets : List (Option String)) (other : List Ref)
    (hsub : ∀ b∈copyOne n 1 targets other,b∈blocks)
    (s : Symbol) (hs : (targets[Encodable.encode s]?).join=some next)
    (L R : List Symbol) :
    Executes (step program) (addr n,L,s,R) 4
      (cursor (addr next) (s::s::L.tail) R) := by
  obtain ⟨hw,hb,ha⟩ := children_mem n 1 (Encodable.encode s) targets other next (tag_bound s) hs
  have hwm := hsub _ hw
  have hbm := hsub _ hb
  have ham := hsub _ ha
  apply PNP.BinaryMovingPacketRotationCore.copy_left program (addr n)
    (addr (n++".w"++toString (Encodable.encode s)))
    (addr (n++".r"++toString (Encodable.encode s)))
    (addr (n++".k"++toString (Encodable.encode s))) (addr next) L R s
  · exact source_lookup n 1 targets other next s hsub hs
  · intro a; exact jump_lookup _ _ _ hwm a
  · exact jump_lookup _ _ _ hbm s
  · exact jump_lookup _ _ _ ham s
  · exact jump_range _ _ _ hwm
  · exact jump_range _ _ _ hbm
  · exact jump_range _ _ _ ham
  · exact node_target_range _ next (List.replicate 3 (ref next 2)) 2 ham none rfl

/-- Literal right-copy fragment, including its advance to the next source. -/
theorem copy_right (n next : String) (targets : List (Option String)) (other : List Ref)
    (hsub : ∀ b∈copyOne n 2 targets other,b∈blocks)
    (s : Symbol) (hs : (targets[Encodable.encode s]?).join=some next)
    (L R : List Symbol) :
    Executes (step program) (addr n,L,s,R) 4
      (reverseCursor (addr next) L (s::s::R.tail)) := by
  obtain ⟨hw,hb,ha⟩ := children_mem n 2 (Encodable.encode s) targets other next (tag_bound s) hs
  have hwm := hsub _ hw
  have hbm := hsub _ hb
  have ham := hsub _ ha
  apply PNP.BinaryMovingPacketRotationCore.copy_right program (addr n)
    (addr (n++".w"++toString (Encodable.encode s)))
    (addr (n++".r"++toString (Encodable.encode s)))
    (addr (n++".k"++toString (Encodable.encode s))) (addr next) L R s
  · exact source_lookup n 2 targets other next s hsub hs
  · intro a; exact jump_lookup _ _ _ hwm a
  · exact jump_lookup _ _ _ hbm s
  · exact jump_lookup _ _ _ ham s
  · exact jump_range _ _ _ hwm
  · exact jump_range _ _ _ hbm
  · exact jump_range _ _ _ ham
  · exact node_target_range _ next (List.replicate 3 (ref next 1)) 1 ham none rfl

end PNP.BinaryExternalRotationCopy
