import PNP.SelectedDispatchCandidate

/-! Exact branch-count specification for the concrete dispatcher. The execution
proof connects these expressions to physical traces; these definitions alone
are not a machine-runtime theorem. -/
namespace PNP.DispatchCost
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (copyCost)
open PNP.SelectedListDecoder (select)
open PNP.PromotionSelectorCandidate (headCost)

def outer (e q : Nat) : Nat :=
  copyCost e q+PNP.SelectorCost.cost q q e+e+5

def inner (e q a r : Nat) : Nat :=
  outer e q+2*e+7+PNP.BinarySelectorIndexReset.cost a q r+PNP.SelectorCost.cost a a r

def cleanup (e q a r j : Nat) : Nat :=
  let d := (Nat.unpair j).1
  let o := (Nat.unpair j).2
  inner e q a r+PNP.BinaryUnaryUnpair.cost j+PNP.BinaryOpcodeClassifier.cost o+
    headCost j d o+headCost a d 0+2*(a+j+d)+14

def active (e q a r j : Nat) : Nat :=
  let d := (Nat.unpair j).1
  cleanup e q a r j+2*e+6+copyCost e d+PNP.SelectorCost.cost d d e

def firstClear (i : Nat) : Nat := PNP.BinaryUnaryClear.First.cost i 0

def secondClear (i u : Nat) : Nat := 2*i+4*u+5

/-- Full exact count with the same optional selections used by the numerical
specification. Opcode zero does not perform a successor lookup. -/
def cost (e q : Nat) (s : Symbol) : Nat :=
  match select e q with
  | 0 => outer e q+firstClear q+e+3
  | r+1 =>
    let a := Encodable.encode s
    match select r a with
    | 0 => inner e q a r+firstClear a+e+3
    | j+1 =>
      let d := (Nat.unpair j).1
      let o := (Nat.unpair j).2
      if o=0 then cleanup e q a r j+firstClear d+e+4
      else if o≤5 then
        match select e d with
        | 0 => active e q a r j+firstClear d+e+3
        | u+1 => active e q a r j+secondClear d u+e+3
      else cleanup e q a r j+firstClear d+e+3

end PNP.DispatchCost
