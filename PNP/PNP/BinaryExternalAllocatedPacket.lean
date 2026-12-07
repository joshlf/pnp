import PNP.BinaryExternalAllocation
import PNP.BinaryExternalParser

/-!
# Combined Allocation and Moving-Packet Construction (`PNP.BinaryExternalAllocatedPacket`)

This module composes the initializer's allocation phase
(`BinaryExternalAllocation.allocates`) with its packet-building phase
(`BinaryExternalPacket.constructs`), turning the parser's four-field output
`BinaryExternalParser.parsed e x s L (none^(5e+11) ++ R)` into the assembled
moving-simulator payload `MovingPacketCandidate.payload e 0 (4 * e + 2) (fuel s)`
at `"packet.done"` while keeping the three prefix fields `[1^e, 0^|x|, x]`
intact on the left tape and preserving arbitrary exterior frames `L, R`
(`prepares`, `actual_moves`).
-/
namespace PNP.BinaryExternalAllocatedPacket
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalCrossCore
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Exact physical transition count for allocation followed by reservoir/fuel
packet construction. -/
def cost (e n s : Nat) : Nat := PNP.BinaryExternalAllocation.cost e n s+26*e+7*s+65

/-- Expanded polynomial form of `cost e n s` (making the `s = 0` vs `s > 0`
term from `BinaryExternalAllocation.cost_eq` explicit). -/
theorem cost_eq (e n s : Nat) : cost e n s=
    23*e*e+8*e*n+10*e*s+145*e+10*n+31*s+194+
      (if s=0 then 0 else 10*e+14) := by
  rw [cost,PNP.BinaryExternalAllocation.cost_eq]
  ring

/-- Composes `BinaryExternalAllocation.allocates` and
`BinaryExternalPacket.constructs`: consumes `5e + 11` trailing blanks to build
the dispatcher payload `(e, 0, 4e + 2, fuel s)` at `"packet.done"` while
retaining `[1^e, 0^|x|, x]` to the left of the packet anchor. -/
theorem prepares (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) :
    Executes (step program)
      (PNP.BinaryExternalParser.parsed e x s L (List.replicate (5*e+11) none++R))
      (cost e x.length s)
      (addr "packet.done",passed [List.replicate e true,List.replicate x.length false,x] L,none,
        (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s)).tail++R) := by
  have ha := PNP.BinaryExternalAllocation.allocates e x s L (none::none::R)
  have hp := PNP.BinaryExternalPacket.constructs e s
    (passed [List.replicate e true,List.replicate x.length false,x] L) R
  simp only [fieldChain,List.flatMap_cons,List.flatMap_nil,List.map_replicate,List.append_nil,
    List.cons_append,List.nil_append,List.append_assoc] at ha
  have h := executes_trans ha hp
  have hpad : List.replicate (5*e+11) (none:Symbol)++R=
      List.replicate (5*e+9) none++none::none::R := by
    rw [show 5*e+11=(5*e+9)+2 by omega,List.replicate_add,List.append_assoc]
    rfl
  convert h using 1
  · simp only [PNP.BinaryExternalParser.parsed,hpad,PNP.BinaryExternalSourceLoop.blanks]
  · simp only [cost]
    omega

/-- Lifts `prepares` to physical transitions of Mathlib's `Turing.TM0.step`. -/
theorem actual_moves (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (PNP.BinaryExternalParser.parsed e x s L (List.replicate (5*e+11) none++R)))
      (cost e x.length s)
      (toConfig (addr "packet.done",passed [List.replicate e true,List.replicate x.length false,x] L,none,
        (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s)).tail++R)) :=
  executes_toTM0 program (prepares e x s L R)

end PNP.BinaryExternalAllocatedPacket
