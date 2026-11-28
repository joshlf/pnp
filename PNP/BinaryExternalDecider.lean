import PNP.BinaryExternalInitialization
import PNP.BinaryExternalBaseline

/-!
# Closed Concrete Exponential-Clock Baseline Decider (`PNP.BinaryExternalDecider`)

This module discharges the last remaining initialization hypothesis of
`BinaryExternalBaseline` via `BinaryExternalInitialization.intended_initialization`,
yielding a completely unconditional concrete one-tape `BinaryMachine` decider
(`ExternalInitializerCandidate.baselineProgram`) for
`BoundedAcceptance.baseline`:

- `intended_baseline` / `evaluates`: on every binary word `y`, `baselineProgram`
  halts and outputs `some (BoundedAcceptance.baseline y)` within the explicit
  exponential clock `2^(5 * y.length + 18)`.
- `actual_moves`: witnesses the halting execution directly in Mathlib's
  `Turing.TM0.step` semantics.
- `prefix_span`: bounds the physical tape span along any execution prefix up to
  the clock by `y.length + 2^(5 * y.length + 18) + 1`.
-/
namespace PNP.BinaryExternalDecider
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate

/-- Discharges `IntendedBaseline` unconditionally by combining
`BinaryExternalBaseline.baseline_of_initialization` with
`BinaryExternalInitialization.intended_initialization`. -/
theorem intended_baseline : IntendedBaseline :=
  PNP.BinaryExternalBaseline.baseline_of_initialization
    PNP.BinaryExternalInitialization.intended_initialization

/-- On every external input word `y`, `baselineProgram` decides
`BoundedAcceptance.baseline y` within `2^(5 * y.length + 18)` steps. -/
theorem evaluates (y : Word) :
    evaluate baselineProgram y (2^(5*y.length+18))=
      some (PNP.BoundedAcceptance.baseline y) := by
  simpa only [evalCode,baselineCode,decodeProgram_encode] using intended_baseline y

/-- Direct Mathlib `Turing.TM0.step` witness for `evaluates`: halts in at most
`2^(5 * y.length + 18)` transitions with `some (BoundedAcceptance.baseline y)`
under the tape head. -/
theorem actual_moves (y : Word) : ∃ t≤2^(5*y.length+18), ∃ final,
    Executes (Turing.TM0.step (machine baselineProgram))
      (Turing.TM0.init (y.map some)) t final ∧
    Turing.TM0.step (machine baselineProgram) final=none ∧
    final.Tape.head=some (PNP.BoundedAcceptance.baseline y) :=
  evaluate_actual_transitions baselineProgram y _ (evaluates y)

/-- Coarse tape-span bound along any prefix of length `t ≤ 2^(5 * y.length + 18)`
of `baselineProgram` on input `y`. -/
theorem prefix_span (y : Word) (t : Nat) (c : Config)
    (he : Executes (step baselineProgram) (initial y) t c) (ht : t≤2^(5*y.length+18)) :
    PNP.BinaryTapeResources.span c.2≤y.length+2^(5*y.length+18)+1 := by
  have hs := PNP.BinaryTapeResources.span_executes baselineProgram he
  have hi := PNP.BinaryTapeResources.span_initial y
  omega

end PNP.BinaryExternalDecider
