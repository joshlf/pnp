import PNP.MovingPacketTerminal

/-! Lifting the three write opcodes preserves the moving packet and both target
frames. The packet is not normalized or reconstructed by this transition. -/
namespace PNP.MovingPacketWrites
open PNP.BinaryMachine PNP.MovingPacketCandidate PNP.MovingPacketBlocks

/-- A target write changes exactly the common head cell. -/
theorem embed_write (label e d M : Nat) (fuel : Word) (t : TapeData) (s : Symbol) :
    (embed label e M fuel (d,write s t)).2=write s (embed label e M fuel (d,t)).2 := rfl

theorem action_lift (op : Nat) (hlo : 3≤op) (hhi : op≤5)
    (e d M : Nat) (fuel : Word) (t t' : TapeData) (ha : action op t=some t') :
    action op (embed 0 e M fuel (d,t)).2=some (embed 0 e M fuel (d,t')).2 := by
  interval_cases op <;> simp [action] at ha ⊢
  all_goals subst t'; rfl

/-- Each of the three actual caller rows returns to dispatch in one step. -/
theorem write_step (op : Nat) (hlo : 3≤op) (hhi : op≤5)
    (e d M : Nat) (fuel : Word) (t t' : TapeData) (ha : action op t=some t') :
    step program (embed (addr (actionEntry op)) e M fuel (d,t))=
      some (embed 0 e M fuel (d,t')) :=
  PNP.MovingPacketTerminal.write_action_step op hlo hhi (action_lift op hlo hhi e d M fuel t t' ha)

end PNP.MovingPacketWrites
