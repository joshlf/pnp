import PNP.MovingPacketCalls
import PNP.MovingPacketIteration
import PNP.MovingPacketTerminal

/-!
# Single Simulation Cycle of the Moving-Packet Machine

Combines one dispatcher call, terminal/active branching, fuel-counter testing,
and an abstract `ActionSpec` to establish `MovingPacketIteration.CycleSpec`
(`cycle_of_action`).

## Scope and modeling boundaries
- Dispatch runs *before* testing fuel, preserving `BinaryMachine`'s convention
  that an explicit halt is observed even at zero remaining fuel and charging
  one fuel decrement per active simulated transition.
- `ActionSpec` isolates the five target action obligations (two rotations and
  three writes), which are discharged concretely in `PNP.MovingPacketActions`.
-/
namespace PNP.MovingPacketCycle
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.MovingPacketBlocks PNP.MovingPacketLayout
open PNP.MovingPacketSemantics (out)
open PNP.BinaryCounter (value executes_trans)
open PNP.MovingPacketDispatch (tagTarget)

/-- Any terminal dispatch tag (`tag < 3`: `"fail"`, `"false"`, `"true"`) halts
in `program` and reports `none` for tag `0` or the physical head symbol `t.2.1`
for tags `1` and `2`. -/
theorem terminal (tag : Nat) (h : tag<3) (t : TapeData) :
    step program (addr (tagTarget tag),t)=none ∧
    haltOutput program (addr (tagTarget tag),t)=(if tag=0 then none else t.2.1) := by
  interval_cases tag <;> simp [tagTarget]

/-- Every active dispatch tag (`tag ≥ 3`) routes to the corresponding fuel
excursion entry `"F<tag - 2>.enter"`. -/
theorem active_target (tag : Nat) (h : 3≤tag) :
    tagTarget tag="F"++toString (tag-2)++".enter" := by
  simp only [tagTarget,show ¬tag=0 by omega,show ¬tag=1 by omega,
    show ¬tag=2 by omega,↓reduceIte]

/-- Physical target-action contract required by `cycle_of_action`: every active
opcode `1 ≤ op ≤ 5` transforms the embedded configuration from `actionEntry op`
back to dispatch state `0` with updated tape `t'` within
`5 * ((e + M + 6) + fuel.length + 4) + 1` steps. -/
def ActionSpec : Prop := ∀ (e d M : Nat) (fuel : Word) (t t' : TapeData) (op : Nat),
    d≤M → 1≤op ∧ op≤5 → action op t=some t' →
    ∃ n, n≤5*((e+M+6)+fuel.length+4)+1 ∧
      Executes (step program) (embed (addr (actionEntry op)) e M fuel (d,t)) n
        (embed 0 e M fuel (d,t'))

/-- Discharges `MovingPacketIteration.CycleSpec` from `ActionSpec`: every
simulator cycle either halts with the exact `boundedRun` observation (on a
terminal tag or exhausted fuel) or completes one simulated transition while
decrementing `value fuel` by `1` within one `cycle` budget. -/
theorem cycle_of_action (haction : ActionSpec) (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) : PNP.MovingPacketIteration.CycleSpec e M fuel c := by
  have hd := PNP.MovingPacketCalls.dispatch e M fuel c hq hM
  have hl : (out e c).2≤e := result_label_le e c.1 c.2.2.1
  have hlM : (out e c).2≤M := by omega
  by_cases ht : (out e c).1<3
  · left
    refine ⟨PNP.DispatchCost.cost e c.1 c.2.2.1+1,
      embed (addr (tagTarget (out e c).1)) e M fuel ((out e c).2,c.2),
      PNP.MovingPacketCost.terminal_le e c.1 M fuel.length c.2.2.1 hq,hd,?_,?_⟩
    · exact (terminal (out e c).1 ht _).1
    · rw [PNP.MovingPacketSemantics.nonactive_all_budgets e c (value fuel) ht]
      exact (terminal (out e c).1 ht _).2
  · have ha : 3≤(out e c).1 := by omega
    obtain ⟨t',hat,hstep,hlabel,hlo,hhi,hobs⟩ := PNP.MovingPacketSemantics.active_result e c ha
    rw [active_target _ ha] at hd
    by_cases hz : value fuel=0
    · left
      have hf := PNP.MovingPacketCalls.zero e (out e c).2 M ((out e c).1-2)
        fuel c.2 hlM ⟨hlo,hhi⟩ hz
      refine ⟨PNP.DispatchCost.cost e c.1 c.2.2.1+1+(2*(e+M+6)+6+(4*fuel.length+3)),
        embed (addr "fail") e M fuel ((out e c).2,c.2),
        PNP.MovingPacketCost.fuel_zero_le e c.1 M fuel.length c.2.2.1 hq,
        executes_trans hd hf,PNP.MovingPacketTerminal.fail_step _,?_⟩
      rw [show haltOutput program (embed (addr "fail") e M fuel ((out e c).2,c.2))=none from
        PNP.MovingPacketTerminal.fail_output _,hz]
      exact hobs.symm
    · right
      obtain ⟨fuel',tf,hf,htf,hw,hv⟩ := PNP.MovingPacketCalls.positive e (out e c).2 M
        ((out e c).1-2) fuel c.2 hlM ⟨hlo,hhi⟩ (by omega)
      obtain ⟨ta,hta,hea⟩ := haction e (out e c).2 M fuel' c.2 t'
        ((out e c).1-2) hlM ⟨hlo,hhi⟩ hat
      refine ⟨PNP.DispatchCost.cost e c.1 c.2.2.1+1+tf+ta,fuel',((out e c).2,t'),
        ?_,hw,hv,hstep,hlabel,executes_trans (executes_trans hd hf) hea⟩
      rw [hw] at hta
      exact PNP.MovingPacketCost.active_cycle_le e c.1 M fuel.length tf ta c.2.2.1 hq htf hta

end PNP.MovingPacketCycle
