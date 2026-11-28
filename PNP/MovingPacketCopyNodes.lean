import PNP.MovingPacketBlocks

/-!
# Moving-Packet `copyOne` Node Membership and Lookups

Extracts block membership (`source_mem`, `children_mem`) and source-row lookup
(`source_lookup`) for the four-node `copyOne` single-cell copy gadgets inside
`PNP.MovingPacketCandidate.blocks`.
-/
namespace PNP.MovingPacketCopyNodes
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref)
open PNP.MovingPacketCandidate PNP.MovingPacketBlocks
set_option maxHeartbeats 3000000

/-- Three-entry branch row installed at the source node `n` of a `copyOne`
gadget: branches to `n.w<b>` in direction `dir` when `targets[b]` is `some _`,
and falls back to `other[b]` (or `badRef`) otherwise. -/
def sourceRow (n : String) (dir : Nat) (targets : List (Option String)) (other : List Ref) : List Ref :=
  (List.range 3).map fun b =>
    match (targets[b]?).join with
    | none => (other[b]?).getD badRef
    | some _ => ref (n++".w"++toString b) dir

/-- The entry node `node n (sourceRow ...)` belongs to `copyOne n dir targets other`. -/
theorem source_mem (n : String) (dir : Nat) (targets : List (Option String)) (other : List Ref) :
    node n (sourceRow n dir targets other)∈copyOne n dir targets other := by
  unfold copyOne
  exact List.mem_append_right _ (by exact List.mem_cons_self)

/-- Whenever `b < 3` and `(targets[b]?).join = some next`, the three helper jump
nodes `n.w<b>`, `n.r<b>`, and `n.k<b>` implementing write, return, and advance
belong to `copyOne n dir targets other`. -/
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

/-- Resolves global lookup at `addr n` on symbol `a` to
`some (addr (n.w<encode a>), dir)` whenever `copyOne` is installed in `blocks`
and `targets[encode a]` is active. -/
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

end PNP.MovingPacketCopyNodes
