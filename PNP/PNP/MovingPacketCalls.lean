import PNP.MovingPacketDispatch
import PNP.BinaryMovingPacketFuel
import PNP.MovingPacketLayout
import PNP.MovingPacketSemantics

/-!
# Moving-Packet Dispatcher and Fuel Call Wrappers

Reframes the concrete dispatcher call (`dispatch`) and positive/zero binary
fuel excursions (`positive`, `zero`) in terms of `MovingPacketCandidate.embed`
around the active simulated tape cell while preserving the literal finite left
and right tape lists.
-/
namespace PNP.MovingPacketCalls
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.MovingPacketBlocks PNP.MovingPacketLayout
open PNP.MovingPacketSemantics (out)
open PNP.BinaryCounter (value)

/-- Executes one full dispatch call in `MovingPacketCandidate.program`,
charging `PNP.DispatchCost.cost e c.1 c.2.2.1 + 1` steps (including the
installed port transfer) and updating the embedded state field to `(out e c).2`. -/
theorem dispatch (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    Executes (step program) (embed 0 e M fuel c) (PNP.DispatchCost.cost e c.1 c.2.2.1+1)
      (embed (addr (PNP.MovingPacketDispatch.tagTarget (out e c).1))
        e M fuel ((out e c).2,c.2)) := by
  rcases c with ⟨q,l,s,R⟩
  have hcap := dispatch_capacity e q M hq hM
  have h := PNP.MovingPacketDispatch.dispatch_call e q (M-q) s l (fuelSuffix fuel R) hcap.2
  simpa only [PNP.SelectedDispatchCandidate.initial,embed,payload,PNP.SelectedDispatchCandidate.store,
    fuelSuffix,List.append_assoc,List.nil_append,Nat.sub_add_cancel hcap.1] using h

/-- Positive-fuel excursion wrapper on the embedded moving packet: decrements
`fuel` by `1` without changing its bit width and lands at `actionEntry k` in at
most `2 * (e + M + 6) + 6 + (4 * fuel.length + 3)` steps. -/
theorem positive (e d M k : Nat) (fuel : Word) (c : TapeData)
    (hd : d≤M) (hk : 1≤k ∧ k≤5) (hp : 0<value fuel) :
    ∃ fuel' t,
      Executes (step program) (embed (addr ("F"++toString k++".enter")) e M fuel (d,c)) t
        (embed (addr (actionEntry k)) e M fuel' (d,c)) ∧
      t≤2*(e+M+6)+6+(4*fuel.length+3) ∧ fuel'.length=fuel.length ∧
      value fuel'+1=value fuel := by
  obtain ⟨fuel',t,he,ht,hw,hv⟩ := PNP.BinaryMovingPacketFuel.positive_of_value k hk
    (dataTail e d M) (data_valid e d M) fuel hp c.1 c.2.1 c.2.2
  refine ⟨fuel',t,?_,?_,hw,hv⟩
  · simpa only [embed,payload_packet] using he
  · simpa only [data_length e d M hd,show e+M+5+1=e+M+6 by omega] using ht

/-- Zero-fuel excursion wrapper on the embedded moving packet: restores the
all-zero `fuel` word and routes to `"fail"` in exactly
`2 * (e + M + 6) + 6 + (4 * fuel.length + 3)` steps. -/
theorem zero (e d M k : Nat) (fuel : Word) (c : TapeData)
    (hd : d≤M) (hk : 1≤k ∧ k≤5) (hz : value fuel=0) :
    Executes (step program) (embed (addr ("F"++toString k++".enter")) e M fuel (d,c))
      (2*(e+M+6)+6+(4*fuel.length+3))
      (embed (addr "fail") e M fuel (d,c)) := by
  have h := PNP.BinaryMovingPacketFuel.zero_of_value k hk (dataTail e d M)
    (data_valid e d M) fuel hz c.1 c.2.1 c.2.2
  simpa only [embed,payload_packet,data_length e d M hd,
    show e+M+5+1=e+M+6 by omega] using h

end PNP.MovingPacketCalls
