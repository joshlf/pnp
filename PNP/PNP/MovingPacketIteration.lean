import PNP.MovingPacketCost
import PNP.MovingPacketSemantics

/-! Composition of charged physical cycles. The hypothesis here is discharged
for the literal candidate in MovingPacketSimulator; it is not a machine instance
by itself. Each continuing cycle consumes exactly one unit of target fuel. -/
namespace PNP.MovingPacketIteration
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.BinaryCounter (value executes_trans)

/-- A cycle either produces the bounded answer or executes one target action
and returns to the dispatcher with one less fuel unit at the same bit width. -/
def CycleSpec (e M : Nat) (fuel : Word) (c : Config) : Prop :=
  (∃ t final,
    t≤PNP.MovingPacketCost.cycle e M fuel.length ∧
    Executes (step program) (embed 0 e M fuel c) t final ∧
    step program final=none ∧
    haltOutput program final=haltOutput (decodeProgram e)
      (boundedRun (decodeProgram e) (value fuel) c).1) ∨
  (∃ t fuel' c',
    t≤PNP.MovingPacketCost.cycle e M fuel.length ∧
    fuel'.length=fuel.length ∧ value fuel'+1=value fuel ∧
    step (decodeProgram e) c=some c' ∧ c'.1≤e ∧
    Executes (step program) (embed 0 e M fuel c) t (embed 0 e M fuel' c'))

/-- Strong induction follows the stored binary value, rather than its width. -/
theorem output_of_cycles
    (hcycle : ∀ e M fuel c, c.1≤e → 4*e+2≤M → CycleSpec e M fuel c) :
    IntendedOutput := by
  intro e M fuel c hq hM
  generalize hv : value fuel=T
  induction T using Nat.strong_induction_on generalizing fuel c with
  | h T ih =>
    rcases hcycle e M fuel c hq hM with ⟨t,final,ht,he,hs,ho⟩ |
      ⟨t,fuel',c',ht,hw,hv',hstep,hq',he⟩
    · refine ⟨t,final,?_,he,hs,?_⟩
      · rw [PNP.MovingPacketCost.budget_eq]
        exact ht.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
      · simpa only [hv] using ho
    · have hlt : value fuel'<T := by omega
      obtain ⟨rest,final,hr,her,hs,ho⟩ := ih (value fuel') hlt fuel' c' hq' rfl
      refine ⟨t+rest,final,?_,executes_trans he her,hs,?_⟩
      · rw [hw] at hr
        exact PNP.MovingPacketCost.accumulate e M fuel.length T (value fuel') t rest
          (by omega) ht hr
      · rw [←hv,←hv',PNP.MovingPacketSemantics.output_succ _ c c' _ hstep]
        exact ho

end PNP.MovingPacketIteration
