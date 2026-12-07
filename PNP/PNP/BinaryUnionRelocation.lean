import PNP.BinarySubroutineComposition
import PNP.BinaryObservation

/-! A successful Boolean halt survives ordinary table relocation. This uses
its actual opcode-zero instruction, whose successor is intentionally ignored. -/
namespace PNP.BinaryUnionRelocation
open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.ClockedSearch

/-- No validity condition on the halt instruction's successor is needed. -/
theorem halt_output (pre p post : Program) (c : Config) (b : Bool)
    (h : haltOutput p c=some b) :
    haltOutput (linked pre p post) (shiftConfig pre.length c)=some b := by
  obtain ⟨q,hq,hb⟩ := (PNP.BinaryObservation.haltOutput_some_iff p c b).mp h
  apply (PNP.BinaryObservation.haltOutput_some_iff _ _ b).mpr
  refine ⟨pre.length+q,?_,hb⟩
  simpa only [shiftConfig,hq,Option.map_some,relocateInstruction] using
    lookup_linked pre p post c.1 c.2.2.1 (lookup_label_lt hq)

/-- Exact source counts and successful terminal outputs transfer together. -/
theorem successful_trace (pre p post : Program) (x : Word) (fuel : Nat) (b : Bool)
    (h : evaluate p x fuel=some b) :
    ∃ t≤fuel, ∃ c, Executes (step (linked pre p post))
      (shiftConfig pre.length (initial x)) t c ∧
      haltOutput (linked pre p post) c=some b := by
  obtain ⟨t,ht,c,hc,ho⟩ := (evaluate_spec p x fuel b).mp h
  exact ⟨t,ht,shiftConfig pre.length c,executes_linked pre post hc,
    halt_output pre p post c b ho⟩

end PNP.BinaryUnionRelocation
