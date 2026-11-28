import PNP.BinaryExternalInitialization
import PNP.BinaryExternalBaseline

/-! A concrete ordinary one-tape baseline decider with the proposed exponential
clock, for every external input. No initialization premise remains. -/
namespace PNP.BinaryExternalDecider
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate

/-- The exact supplied baseline contract, with all machine premises discharged. -/
theorem intended_baseline : IntendedBaseline :=
  PNP.BinaryExternalBaseline.baseline_of_initialization
    PNP.BinaryExternalInitialization.intended_initialization

theorem evaluates (y : Word) :
    evaluate baselineProgram y (2^(5*y.length+18))=
      some (PNP.BoundedAcceptance.baseline y) := by
  simpa only [evalCode,baselineCode,decodeProgram_encode] using intended_baseline y

/-- Physical halt and Boolean tape output, within the same external-word clock. -/
theorem actual_moves (y : Word) : ∃ t≤2^(5*y.length+18), ∃ final,
    Executes (Turing.TM0.step (machine baselineProgram))
      (Turing.TM0.init (y.map some)) t final ∧
    Turing.TM0.step (machine baselineProgram) final=none ∧
    final.Tape.head=some (PNP.BoundedAcceptance.baseline y) :=
  evaluate_actual_transitions baselineProgram y _ (evaluates y)

/-- Every actual prefix stays inside the standard coarse physical tape bound. -/
theorem prefix_span (y : Word) (t : Nat) (c : Config)
    (he : Executes (step baselineProgram) (initial y) t c) (ht : t≤2^(5*y.length+18)) :
    PNP.BinaryTapeResources.span c.2≤y.length+2^(5*y.length+18)+1 := by
  have hs := PNP.BinaryTapeResources.span_executes baselineProgram he
  have hi := PNP.BinaryTapeResources.span_initial y
  omega

end PNP.BinaryExternalDecider
