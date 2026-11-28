import PNP.BinaryExternalAllocatedPacket
import PNP.BinaryExternalPlacement
import PNP.BinaryExternalMalformed
import PNP.ExternalInitializerBounds

/-!
# Complete End-to-End External Initializer Verification (`PNP.BinaryExternalInitialization`)

This module closes the `ExternalInitializerCandidate.IntendedInitialization`
contract for `ExternalInitializerCandidate.program` on every ordinary external
input word `y : Word`:

- **Valid inputs (`continuation`, `valid`, `actual_moves`)**: composes
  `BinaryExternalParser.valid`, `BinaryExternalAllocatedPacket.prepares`, and
  `BinaryExternalPlacement.initialized` (quotienting only exterior trailing
  blank padding via `BinaryTapeCongruence`), reaching a configuration
  tape-congruent to `prepared (addr "ready") e x s` in exact step count
  `validCost e x.length s ≤ 256 * (y.length + 1)^2`.
- **Malformed inputs (`intended_initialization`)**: delegates directly to
  `BinaryExternalMalformed.malformed`, halting with `some false` at
  `"rejectHalt"` within the same quadratic budget.
-/
namespace PNP.BinaryExternalInitialization
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalParser
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Composes allocation, packet construction, packet placement, and scratch
erasure from `parsed e x s [] (none^(5e+11))` to `prepared (addr "ready") e x s`. -/
theorem continuation (e : Nat) (x : Word) (s : Nat) :
    Executes (step program)
      (parsed e x s [] (List.replicate (5*e+11) none))
      (PNP.BinaryExternalAllocatedPacket.cost e x.length s+
        PNP.BinaryExternalPlacement.cost e x.length s)
      (prepared (addr "ready") e x s) := by
  have ha := PNP.BinaryExternalAllocatedPacket.prepares e x s [] []
  simp only [PNP.BinaryExternalCrossCore.passed,List.foldl_cons,List.foldl_nil,
    List.map_replicate,List.reverse_replicate,←List.map_reverse,List.append_nil] at ha
  exact executes_trans ha (PNP.BinaryExternalPlacement.initialized e x s)

/-- Appending `k` trailing blanks to the right of `parsed e x s [] []` yields
the same `TM0` tape (`toConfig`), confirming that all workspace comes from
already-available exterior blanks. -/
theorem parsed_padding (e : Nat) (x : Word) (s k : Nat) :
    toConfig (parsed e x s [] (List.replicate k none))=
      toConfig (parsed e x s [] []) := by
  have h := PNP.BinaryTapeCongruence.padding (addr "parsed") []
    (List.replicate e (some true)++none::(List.replicate x.length (some false)++none::
      (x.map some++none::(List.replicate s (some true)++[none])))) none 0 k
  simpa only [parsed,List.replicate_zero,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] using h

/-- Algebraic identity showing that the sum of parser, allocation/packet, and
placement costs equals `ExternalInitializerCandidate.validCost e n s`. -/
theorem total_cost (e n s : Nat) :
    parserCost e n s+ (PNP.BinaryExternalAllocatedPacket.cost e n s+
      PNP.BinaryExternalPlacement.cost e n s)=validCost e n s := by
  rw [PNP.BinaryExternalAllocatedPacket.cost_eq]
  unfold parserCost PNP.BinaryExternalPlacement.cost validCost
  ring

/-- Complete valid-input initialization from `initial (BoundedAcceptance.encode
e x s)`: reaches a configuration tape-congruent to `prepared (addr "ready") e x s`
in exact cost `validCost e x.length s`. -/
theorem valid (e : Nat) (x : Word) (s : Nat) :
    ∃ c, Executes (step program) (initial (PNP.BoundedAcceptance.encode e x s))
      (validCost e x.length s) c ∧ toConfig c=toConfig (prepared (addr "ready") e x s) := by
  obtain ⟨c,hc,he⟩ := PNP.BinaryExternalParser.valid e x s
  obtain ⟨d,hd,hend⟩ := PNP.BinaryTapeCongruence.executes program (continuation e x s)
    ((parsed_padding e x s (5*e+11)).trans he.symm)
  refine ⟨d,?_,hend.symm⟩
  rw [←total_cost]
  exact executes_trans hc hd

/-- Discharges the complete `IntendedInitialization` contract for every binary
word `y` (both valid and malformed) with no remaining premises. -/
theorem intended_initialization : IntendedInitialization := by
  intro y
  cases hp : PNP.BoundedAcceptance.parse y with
  | none => exact PNP.BinaryExternalMalformed.malformed y hp
  | some p =>
    rcases p with ⟨e,x,s⟩
    refine ⟨?_,?_⟩
    · rw [PNP.BoundedAcceptance.parse_sound y e x s hp]
      exact valid e x s
    · have h := PNP.ExternalInitializerBounds.valid_parsed_bound y e x s hp
      exact h.trans (Nat.mul_le_mul_right _ (by decide : 32≤256))

/-- Lifts `valid` directly into Mathlib's `Turing.TM0.step` semantics starting
from `Turing.TM0.init ((BoundedAcceptance.encode e x s).map some)`. -/
theorem actual_moves (e : Nat) (x : Word) (s : Nat) :
    Executes (Turing.TM0.step (machine program))
      (Turing.TM0.init ((PNP.BoundedAcceptance.encode e x s).map some))
      (validCost e x.length s) (toConfig (prepared (addr "ready") e x s)) := by
  obtain ⟨c,hc,he⟩ := valid e x s
  simpa only [initial_corresponds,he] using executes_toTM0 program hc

end PNP.BinaryExternalInitialization
