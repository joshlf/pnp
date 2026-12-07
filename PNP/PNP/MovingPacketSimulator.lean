import PNP.MovingPacketActions
import PNP.BinaryTapeResources

/-!
# Moving-Packet Bounded Universal Simulator

Discharges `PNP.MovingPacketCandidate.IntendedOutput` (`intended_output`) for
the concrete 2,917-state three-symbol `TM0` machine
`PNP.MovingPacketCandidate.program`, proving that it simulates `boundedRun` of
any encoded target program `decodeProgram e` for `value fuel` steps within
`budget e M fuel.length (value fuel)` transitions and satisfies an explicit
intermediate tape-span bound (`intermediate_span`, `bounded_prefix_span`).

## Scope and modeling boundaries
- Assumes the input configuration is already placed in the moving-packet layout
  `embed 0 e M fuel c` with `c.1 ≤ e` and `4 * e + 2 ≤ M`; constructing that
  packet from an unframed external input word is proved separately.
- `actual_moves` and `code_bounded_output` transfer the simulation contract
  directly to Mathlib's `Turing.TM0.step` and the unchanged `Encodable` program
  enumeration.
-/
namespace PNP.MovingPacketSimulator
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.BinaryCounter (value)
open PNP.BinaryTapeResources (span)

/-- Discharges `MovingPacketCandidate.IntendedOutput` for the literal
2,917-state simulator table by combining `MovingPacketIteration.output_of_cycles`,
`MovingPacketCycle.cycle_of_action`, and `MovingPacketActions.action_spec`. -/
theorem intended_output : IntendedOutput :=
  PNP.MovingPacketIteration.output_of_cycles
    (PNP.MovingPacketCycle.cycle_of_action PNP.MovingPacketActions.action_spec)

/-- Running `boundedRun program` for `budget e M fuel.length (value fuel)` steps
on `embed 0 e M fuel c` produces the exact same `haltOutput` as running
`decodeProgram e` on `c` for `value fuel` steps. -/
theorem bounded_output (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    haltOutput program (boundedRun program (budget e M fuel.length (value fuel))
      (embed 0 e M fuel c)).1=
      haltOutput (decodeProgram e) (boundedRun (decodeProgram e) (value fuel) c).1 := by
  obtain ⟨t,final,ht,he,hs,ho⟩ := intended_output e M fuel c hq hM
  rw [boundedRun_eq,run_of_executes_to_halt _ he hs _ ht]
  exact ho

/-- Transfers `intended_output` directly into Mathlib's ordinary three-symbol
`Turing.TM0.step` semantics with the same step bound and halting output. -/
theorem actual_moves (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    ∃ t final, t≤budget e M fuel.length (value fuel) ∧
      Executes (Turing.TM0.step (machine program)) (toConfig (embed 0 e M fuel c)) t
        (toConfig final) ∧
      Turing.TM0.step (machine program) (toConfig final)=none ∧
      haltOutput program final=
        haltOutput (decodeProgram e) (boundedRun (decodeProgram e) (value fuel) c).1 := by
  obtain ⟨t,final,ht,he,hs,ho⟩ := intended_output e M fuel c hq hM
  refine ⟨t,final,ht,executes_toTM0 program he,?_,ho⟩
  rw [←step_corresponds,hs]
  rfl

/-- Decoding `MovingPacketCandidate.code` recovers `MovingPacketCandidate.program`. -/
@[simp] theorem decode_simulator_code : decodeProgram code=program := by simp [code]

/-- Restates `bounded_output` for `decodeProgram code`, showing the simulator
resides in the unchanged numerical program enumeration. -/
theorem code_bounded_output (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    haltOutput (decodeProgram code)
      (boundedRun (decodeProgram code) (budget e M fuel.length (value fuel))
        (embed 0 e M fuel c)).1=
      haltOutput (decodeProgram e) (boundedRun (decodeProgram e) (value fuel) c).1 := by
  simpa only [decode_simulator_code] using bounded_output e M fuel c hq hM

/-- Specializes `bounded_output` to an already prepared initial word
configuration `initial x` with minimal capacity `M = 4 * e + 2`, matching
`evalCode e x (value fuel)`. -/
theorem prepared_word (e : Nat) (fuel x : Word) :
    haltOutput program (boundedRun program (budget e (4*e+2) fuel.length (value fuel))
      (embed 0 e (4*e+2) fuel (initial x))).1=evalCode e x (value fuel) := by
  exact bounded_output e (4*e+2) fuel (initial x) (Nat.zero_le _) le_rfl

/-- Exact finite-zipper tape span of `embed label e M fuel c` whenever `c.1 ≤ M`. -/
theorem span_embed (label e M : Nat) (fuel : Word) (c : Config) (hq : c.1≤M) :
    span (embed label e M fuel c).2=span c.2+(e+M+6)+fuel.length+4 := by
  simp only [span,embed,List.length_append,PNP.MovingPacketLayout.payload_length e c.1 M fuel hq]
  omega

/-- Coarse intermediate tape-span bound for every configuration `d` reached
within `t ≤ budget e M fuel.length (value fuel)` steps, derived directly from
the per-step span growth bound `span_executes`. -/
theorem intermediate_span (e M : Nat) (fuel : Word) (c d : Config) (t : Nat)
    (hq : c.1≤e) (hM : 4*e+2≤M)
    (he : Executes (step program) (embed 0 e M fuel c) t d)
    (ht : t≤budget e M fuel.length (value fuel)) :
    span d.2≤span c.2+(e+M+6)+fuel.length+4+budget e M fuel.length (value fuel) := by
  have h := PNP.BinaryTapeResources.span_executes program he
  rw [span_embed 0 e M fuel c (by omega)] at h
  omega

/-- Uniform tape-span bound applied to any `boundedRun program t` prefix with
`t ≤ budget e M fuel.length (value fuel)`. -/
theorem bounded_prefix_span (e M : Nat) (fuel : Word) (c : Config) (t : Nat)
    (hq : c.1≤e) (hM : 4*e+2≤M) (ht : t≤budget e M fuel.length (value fuel)) :
    span (boundedRun program t (embed 0 e M fuel c)).1.2≤
      span c.2+(e+M+6)+fuel.length+4+budget e M fuel.length (value fuel) :=
  intermediate_span e M fuel c _ _ hq hM (boundedRun_executes program t _)
    ((boundedRun_count_le program t _).trans ht)

end PNP.MovingPacketSimulator
