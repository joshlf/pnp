import PNP.MovingPacketTerminal

/-!
# Moving-Packet Write-Opcode Execution

Lifts the three target write opcodes (`3`, `4`, `5`) into
`PNP.MovingPacketCandidate.program`: each write updates only the common head
cell, leaves the moving packet and both exterior frames untouched, and returns
control to `"dispatch"` in one physical step.
-/
namespace PNP.MovingPacketWrites
open PNP.BinaryMachine PNP.MovingPacketCandidate PNP.MovingPacketBlocks

/-- Writing symbol `s` onto the target tape `t` commutes with `embed`, updating
only the shared head cell. -/
theorem embed_write (label e d M : Nat) (fuel : Word) (t : TapeData) (s : Symbol) :
    (embed label e M fuel (d,write s t)).2=write s (embed label e M fuel (d,t)).2 := rfl

/-- Lifts any write action (`3 ≤ op ≤ 5`) from the simulated tape `t` to the
embedded moving-packet tape at dispatch state `0`. -/
theorem action_lift (op : Nat) (hlo : 3≤op) (hhi : op≤5)
    (e d M : Nat) (fuel : Word) (t t' : TapeData) (ha : action op t=some t') :
    action op (embed 0 e M fuel (d,t)).2=some (embed 0 e M fuel (d,t')).2 := by
  interval_cases op <;> simp [action] at ha ⊢
  all_goals subst t'; rfl

/-- Executes any write action (`3 ≤ op ≤ 5`) at `addr (actionEntry op)` in
`MovingPacketCandidate.program`, returning to dispatch state `0` with updated
tape `t'` in one step. -/
theorem write_step (op : Nat) (hlo : 3≤op) (hhi : op≤5)
    (e d M : Nat) (fuel : Word) (t t' : TapeData) (ha : action op t=some t') :
    step program (embed (addr (actionEntry op)) e M fuel (d,t))=
      some (embed 0 e M fuel (d,t')) :=
  PNP.MovingPacketTerminal.write_action_step op hlo hhi (action_lift op hlo hhi e d M fuel t t' ha)

end PNP.MovingPacketWrites
