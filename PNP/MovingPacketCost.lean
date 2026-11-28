import PNP.MovingPacketLayout

/-! The proposed whole-cycle ledger. These inequalities become physical bounds
only when combined with the concrete dispatch, fuel and target-action traces. -/
namespace PNP.MovingPacketCost
open PNP.BinaryMachine PNP.MovingPacketCandidate

def dispatchBound (e : Nat) : Nat := 256*(2*e+4)^4
def cycle (e M width : Nat) : Nat := dispatchBound e+7*(e+M+6)+9*width+31

@[simp] theorem budget_eq (e M width T : Nat) : budget e M width T=(T+1)*cycle e M width := rfl

theorem dispatch_le (e q : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s≤dispatchBound e := by
  exact (PNP.DispatchCostBounds.quartic_bound e q s).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem terminal_le (e q M width : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s+1≤cycle e M width := by
  have h := dispatch_le e q s hq
  unfold cycle
  omega

theorem fuel_zero_le (e q M width : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s+1+(2*(e+M+6)+6+(4*width+3))≤cycle e M width := by
  have h := dispatch_le e q s hq
  unfold cycle
  omega

/-- One active cycle charges dispatch, one preserving port transfer, the entire
counter excursion, and the larger of the two rotations or a one-step write. -/
theorem active_cycle_le (e q M width fuelCost actionCost : Nat) (s : Symbol)
    (hq : q≤e) (hf : fuelCost≤2*(e+M+6)+6+(4*width+3))
    (ha : actionCost≤5*((e+M+6)+width+4)+1) :
    PNP.DispatchCost.cost e q s+1+fuelCost+actionCost≤cycle e M width := by
  have hd := dispatch_le e q s hq
  unfold cycle
  omega

/-- Fixed fuel width makes the per-cycle charge uniform during the loop. -/
theorem accumulate (e M width T smaller t rest : Nat)
    (hv : smaller+1=T) (ht : t≤cycle e M width)
    (hr : rest≤budget e M width smaller) : t+rest≤budget e M width T := by
  rw [budget_eq] at hr ⊢
  calc
    _ ≤ cycle e M width+(smaller+1)*cycle e M width := Nat.add_le_add ht hr
    _ = (T+1)*cycle e M width := by rw [hv,Nat.add_mul]; omega

end PNP.MovingPacketCost
