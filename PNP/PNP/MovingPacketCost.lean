import PNP.MovingPacketLayout

/-!
# Moving-Packet Per-Cycle Cost Accounting

Establishes the uniform per-cycle step budget (`cycle`) and additive
accumulation lemma (`accumulate`) used to bound the total runtime of
`PNP.MovingPacketCandidate.program` across all simulated steps.

## Scope and modeling boundaries
- This module proves purely arithmetic inequalities relating `DispatchCost.cost`,
  fuel-excursion bounds, and rotation/write bounds to `MovingPacketCandidate.budget`;
  the corresponding physical execution traces are supplied by
  `MovingPacketCalls`, `MovingPacketActions`, and `MovingPacketCycle`.
-/
namespace PNP.MovingPacketCost
open PNP.BinaryMachine PNP.MovingPacketCandidate

/-- Uniform quartic upper bound `256 * (2 * e + 4)^4` on dispatcher runtime
whenever the simulated state satisfies `q ≤ e`. -/
def dispatchBound (e : Nat) : Nat := 256*(2*e+4)^4
/-- Uniform per-cycle step budget covering dispatch, port transfer, fuel
excursion, and either a packet rotation or a single-step write. -/
def cycle (e M width : Nat) : Nat := dispatchBound e+7*(e+M+6)+9*width+31

/-- Expresses `MovingPacketCandidate.budget` directly as `(T + 1) * cycle e M width`. -/
@[simp] theorem budget_eq (e M width T : Nat) : budget e M width T=(T+1)*cycle e M width := rfl

/-- Bounds `DispatchCost.cost e q s` by `dispatchBound e` for any live state `q ≤ e`. -/
theorem dispatch_le (e q : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s≤dispatchBound e := by
  exact (PNP.DispatchCostBounds.quartic_bound e q s).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- A terminal dispatch plus its 1-step port transfer fits inside one `cycle`. -/
theorem terminal_le (e q M width : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s+1≤cycle e M width := by
  have h := dispatch_le e q s hq
  unfold cycle
  omega

/-- A dispatch, 1-step port transfer, and zero-fuel excursion fit inside one `cycle`. -/
theorem fuel_zero_le (e q M width : Nat) (s : Symbol) (hq : q≤e) :
    PNP.DispatchCost.cost e q s+1+(2*(e+M+6)+6+(4*width+3))≤cycle e M width := by
  have h := dispatch_le e q s hq
  unfold cycle
  omega

/-- One active cycle charging dispatch, one port transfer, a bounded fuel
excursion, and a bounded rotation or write action fits inside `cycle e M width`. -/
theorem active_cycle_le (e q M width fuelCost actionCost : Nat) (s : Symbol)
    (hq : q≤e) (hf : fuelCost≤2*(e+M+6)+6+(4*width+3))
    (ha : actionCost≤5*((e+M+6)+width+4)+1) :
    PNP.DispatchCost.cost e q s+1+fuelCost+actionCost≤cycle e M width := by
  have hd := dispatch_le e q s hq
  unfold cycle
  omega

/-- Adds one bounded cycle (`≤ cycle e M width`) to a remaining simulation
budget for `smaller = T - 1` steps, yielding `≤ budget e M width T`. -/
theorem accumulate (e M width T smaller t rest : Nat)
    (hv : smaller+1=T) (ht : t≤cycle e M width)
    (hr : rest≤budget e M width smaller) : t+rest≤budget e M width T := by
  rw [budget_eq] at hr ⊢
  calc
    _ ≤ cycle e M width+(smaller+1)*cycle e M width := Nat.add_le_add ht hr
    _ = (T+1)*cycle e M width := by rw [hv,Nat.add_mul]; omega

end PNP.MovingPacketCost
