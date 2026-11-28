import PNP.MovingPacketBlocks
import PNP.MovingPacketTableMetadata

/-!
# Moving-Packet Automatic Target-Range Step Helpers

Uses `PNP.MovingPacketTableMetadata.references_valid` to discharge global
target-state range obligations automatically for single-state `node` and `jump`
blocks (`node_step_auto`, `jump_step_auto`) and verifies `action_range` for all
five active action entry points.
-/
namespace PNP.MovingPacketReferences
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (Block Ref)
open PNP.MovingPacketCandidate PNP.MovingPacketBlocks
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- Any `ref target op` appearing in an installed `node n row ∈ blocks`
automatically satisfies `addr target < program.length`. -/
theorem node_target_range (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (a : Symbol)
    (hr : row[Encodable.encode a]?=some (ref target op)) : addr target<program.length := by
  have hm : ref target op∈row := List.mem_of_getElem? hr
  obtain ⟨b,hb',he,hq⟩ := PNP.MovingPacketTableMetadata.references_valid _ hb
    (0,row) (by simp [node,PNP.SelectedDispatchCandidate.block]) (ref target op) hm
  have h := named_range b hb' 0 hq
  simpa only [ref,Nat.add_zero,he] using h

/-- Executes one transition of an installed `node n row ∈ blocks` without
requiring the caller to supply an explicit `addr target < program.length` proof. -/
theorem node_step_auto (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) {t t' : TapeData}
    (hr : row[Encodable.encode t.2.1]?=some (ref target op)) (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') :=
  node_step n target row op hb (node_target_range n target row op hb t.2.1 hr) hr ha

/-- Executes one transition of an installed uniform `jump n target op ∈ blocks`
with automatic target-range discharge. -/
theorem jump_step_auto (n target : String) (op : Nat) (hb : jump n target op∈blocks)
    {t t' : TapeData} (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  apply node_step_auto n target (List.replicate 3 (ref target op)) op hb _ ha
  rcases t with ⟨l,a,r⟩
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Every active-opcode action entry `actionEntry k` (`1 ≤ k ≤ 5`) lies
strictly within `program.length`. -/
theorem action_range (k : Nat) (hk : 1≤k ∧ k≤5) : addr (actionEntry k)<program.length := by
  rw [PNP.MovingPacketTableFacts.program_length]
  unfold addr
  rw [PNP.DispatchTableFacts.address_layout,PNP.MovingPacketTableMetadata.layout_eq]
  obtain ⟨hlo,hhi⟩ := hk
  interval_cases k <;> decide

end PNP.MovingPacketReferences
