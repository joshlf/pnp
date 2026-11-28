import PNP.MovingPacketDispatch
import PNP.BinaryMovingPacketFuel
import PNP.MovingPacketLayout
import PNP.MovingPacketSemantics

/-! Reframe the concrete dispatcher and fuel traces around the physical target
cell. Each equality preserves the literal finite left/right tape lists. -/
namespace PNP.MovingPacketCalls
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.MovingPacketBlocks PNP.MovingPacketLayout
open PNP.MovingPacketSemantics (out)
open PNP.BinaryCounter (value)

/-- Actual dispatch includes one charged transfer from its installed public port. -/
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

/-- The complete fuel excursion on the fixed-width arithmetic packet. -/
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
