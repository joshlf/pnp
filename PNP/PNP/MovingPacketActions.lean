import PNP.BinaryMovingPacketLeft
import PNP.BinaryMovingPacketRight
import PNP.MovingPacketWrites
import PNP.MovingPacketCycle

/-!
# Moving-Packet Target-Action Contract

Discharges `PNP.MovingPacketCycle.ActionSpec` (`action_spec`) for all five
active target opcodes: left and right moves via the literal packet rotations
(`move_left`, `move_right`, each costing `5 * ((e + M + 6) + fuel.length + 4) + 1`
steps) and the three write opcodes via one-step transitions in
`PNP.MovingPacketWrites`.
-/
namespace PNP.MovingPacketActions
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.MovingPacketBlocks PNP.MovingPacketLayout

/-- Identifies the scan-core packet helper `BinaryMovingPacketFuelCore.packet`
with `MovingPacketLayout.packet`. -/
theorem core_packet_eq (D : List Symbol) (fuel : Word) :
    PNP.BinaryMovingPacketFuelCore.packet D fuel=packet D fuel := by
  simp [PNP.BinaryMovingPacketFuelCore.packet,packet,List.append_assoc]

/-- Executes target left-move opcode (`op = 1`) by rotating the moving packet
one cell left across the tape in `5 * ((e + M + 6) + fuel.length + 4) + 1`
physical steps, returning to dispatch state `0` with `left t`. -/
theorem move_left (e d M : Nat) (fuel : Word) (t : TapeData) (hd : d≤M) :
    Executes (step program) (embed (addr (actionEntry 1)) e M fuel (d,t))
      (5*((e+M+6)+fuel.length+4)+1) (embed 0 e M fuel (d,left t)) := by
  have h := PNP.BinaryMovingPacketLeft.packet_move_left (dataTail e d M) fuel t.1 t.2.1 t.2.2
    (data_valid e d M)
  rw [core_packet_eq,←payload_packet,payload_length e d M fuel hd] at h
  simpa only [embed,left,actionEntry,↓reduceIte,dispatch_address] using h

/-- Executes target right-move opcode (`op = 2`) by rotating the moving packet
one cell right across the tape in `5 * ((e + M + 6) + fuel.length + 4) + 1`
physical steps, returning to dispatch state `0` with `right t`. -/
theorem move_right (e d M : Nat) (fuel : Word) (t : TapeData) (hd : d≤M) :
    Executes (step program) (embed (addr (actionEntry 2)) e M fuel (d,t))
      (5*((e+M+6)+fuel.length+4)+1) (embed 0 e M fuel (d,right t)) := by
  have h := PNP.BinaryMovingPacketRight.packet_move_right (dataTail e d M) fuel t.1 t.2.1 t.2.2
    (data_valid e d M)
  rw [←payload_packet,payload_length e d M fuel hd] at h
  simpa only [embed,right,actionEntry,show ¬(2:Nat)=1 by decide,↓reduceIte,dispatch_address] using h

/-- Discharges `MovingPacketCycle.ActionSpec` completely for all five active
opcodes (`1 ≤ op ≤ 5`), leaving no unproved action assumptions. -/
theorem action_spec : PNP.MovingPacketCycle.ActionSpec := by
  intro e d M fuel t t' op hd hop ha
  by_cases h1 : op=1
  · subst op
    have he : left t=t' := Option.some.inj ha
    subst t'
    exact ⟨_,le_rfl,move_left e d M fuel t hd⟩
  · by_cases h2 : op=2
    · subst op
      have he : right t=t' := Option.some.inj ha
      subst t'
      exact ⟨_,le_rfl,move_right e d M fuel t hd⟩
    · exact ⟨1,by omega,Executes.next
        (PNP.MovingPacketWrites.write_step op (by omega) hop.2 e d M fuel t t' ha)
        (Executes.refl _)⟩

end PNP.MovingPacketActions
