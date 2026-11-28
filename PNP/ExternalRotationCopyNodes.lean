import PNP.ExternalInitializerBlocks

/-! Reinstantiation in the initializer table: all installed instruction lookups
are proved in this containing program, including its changed return labels.

 Membership and four literal instruction lookups for each copyOne cell path. -/
namespace PNP.ExternalRotationCopyNodes
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref)
open  PNP.ExternalInitializerBlocks
open PNP.MovingPacketCandidate (node ref jump badRef copyOne leftBlocks rightBlocks)
open PNP.ExternalInitializerCandidate (program blocks)
set_option maxHeartbeats 3000000

/-- The source-cell branch row from the supplied candidate, unchanged. -/
def sourceRow (n : String) (dir : Nat) (targets : List (Option String)) (other : List Ref) : List Ref :=
  (List.range 3).map fun b =>
    match (targets[b]?).join with
    | none => (other[b]?).getD badRef
    | some _ => ref (n++".w"++toString b) dir

theorem source_mem (n : String) (dir : Nat) (targets : List (Option String)) (other : List Ref) :
    node n (sourceRow n dir targets other)∈copyOne n dir targets other := by
  unfold copyOne
  exact List.mem_append_right _ (by exact List.mem_cons_self)

theorem children_mem (n : String) (dir b : Nat) (targets : List (Option String))
    (other : List Ref) (next : String) (hb : b<3) (ht : (targets[b]?).join=some next) :
    jump (n++".w"++toString b) (n++".r"++toString b) (b+3)∈copyOne n dir targets other ∧
    jump (n++".r"++toString b) (n++".k"++toString b) (3-dir)∈copyOne n dir targets other ∧
    jump (n++".k"++toString b) next (3-dir)∈copyOne n dir targets other := by
  have h : ∀ c∈[jump (n++".w"++toString b) (n++".r"++toString b) (b+3),
      jump (n++".r"++toString b) (n++".k"++toString b) (3-dir),
      jump (n++".k"++toString b) next (3-dir)],c∈copyOne n dir targets other := by
    intro c hc
    unfold copyOne
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range.mpr hb,?_⟩
    simpa only [ht] using hc
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp)⟩

theorem source_lookup (n : String) (dir : Nat) (targets : List (Option String))
    (other : List Ref) (next : String) (a : Symbol)
    (hsub : ∀ b∈copyOne n dir targets other,b∈blocks)
    (ht : (targets[Encodable.encode a]?).join=some next) :
    lookup program (addr n) a=some (addr (n++".w"++toString (Encodable.encode a)),dir) := by
  have hl := node_lookup n (sourceRow n dir targets other)
    (hsub _ (source_mem n dir targets other)) a
  have hrow : (sourceRow n dir targets other)[Encodable.encode a]?=
      some (ref (n++".w"++toString (Encodable.encode a)) dir) := by
    have ha := PNP.DecoderResources.symbol_index_le_two a
    simp only [sourceRow,List.getElem?_map]
    rw [List.getElem?_range (by omega),Option.map_some,ht]
  rw [hrow] at hl
  simpa only [Option.map_some,ref,Nat.add_zero] using hl

end PNP.ExternalRotationCopyNodes
