import PNP.SelectedDispatchCandidate

/-!
Exact branch-by-branch step-count specification for the concrete dispatcher.

Each helper accumulates the step count through a stage of the dispatch pipeline
(`outer` -> `inner` -> `cleanup` -> `active`), followed by a clearing phase
(`firstClear` or `secondClear`). These are purely arithmetic specifications;
connecting them to actual machine execution is the job of the dispatch
execution proof.
-/
namespace PNP.DispatchCost
open PNP.BinaryMachine
open PNP.SelectedDispatchCandidate (copyCost)
open PNP.SelectedListDecoder (select)
open PNP.PromotionSelectorCandidate (headCost)

/-- Step count through the outer state-row lookup: copying program code `e`
past state label `q`, running the outer selector, and bridging back (`e + 5`). -/
def outer (e q : Nat) : Nat :=
  copyCost e q+PNP.SelectorCost.cost q q e+e+5

/-- Cumulative step count through the inner symbol lookup on row payload `r`
at symbol index `a`, including `outer`, resetting the selector index from `q`
to `a`, and running the inner selector. -/
def inner (e q a r : Nat) : Nat :=
  outer e q+2*e+7+PNP.BinarySelectorIndexReset.cost a q r+PNP.SelectorCost.cost a a r

/-- Cumulative step count through decoding instruction code `j` into `(d, o)`,
classifying opcode `o`, and promoting successor label `d` past the temporary
`j` and `a` fields. -/
def cleanup (e q a r j : Nat) : Nat :=
  let d := (Nat.unpair j).1
  let o := (Nat.unpair j).2
  inner e q a r+PNP.BinaryUnaryUnpair.cost j+PNP.BinaryOpcodeClassifier.cost o+
    headCost j d o+headCost a d 0+2*(a+j+d)+14

/-- Cumulative step count for an active opcode (`1 ≤ o ≤ 5`): extends `cleanup`
by copying `e` past successor label `d` and running the successor-row selector
to verify that row `d` exists in program `e`. -/
def active (e q a r j : Nat) : Nat :=
  let d := (Nat.unpair j).1
  cleanup e q a r j+2*e+6+copyCost e d+PNP.SelectorCost.cost d d e

/-- Step count of clearing a single unary index field `i` on an absent, halt,
or invalid-opcode exit branch. -/
def firstClear (i : Nat) : Nat := PNP.BinaryUnaryClear.First.cost i 0

/-- Step count of clearing a present successor-row payload `u` while keeping
successor label `i` on a valid active exit branch. -/
def secondClear (i u : Nat) : Nat := 2*i+4*u+5

/-- Full exact branch-by-branch step count matching the optional selections in
`SelectedDispatchCandidate.result`. Opcode `0` (explicit halt) skips successor
lookup and clears `d` directly. -/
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
