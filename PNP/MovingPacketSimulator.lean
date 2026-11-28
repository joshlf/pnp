import PNP.MovingPacketActions
import PNP.BinaryTapeResources

/-! The supplied 2,917-state table is a counted universal simulator on the stated
prepared packet representation. External input preparation is not included. -/
namespace PNP.MovingPacketSimulator
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.BinaryCounter (value)
open PNP.BinaryTapeResources (span)

/-- All physical interfaces are discharged for the literal candidate table. -/
theorem intended_output : IntendedOutput :=
  PNP.MovingPacketIteration.output_of_cycles
    (PNP.MovingPacketCycle.cycle_of_action PNP.MovingPacketActions.action_spec)

/-- Supplying the proposed budget to the actual bounded runner suffices. -/
theorem bounded_output (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    haltOutput program (boundedRun program (budget e M fuel.length (value fuel))
      (embed 0 e M fuel c)).1=
      haltOutput (decodeProgram e) (boundedRun (decodeProgram e) (value fuel) c).1 := by
  obtain ⟨t,final,ht,he,hs,ho⟩ := intended_output e M fuel c hq hM
  rw [boundedRun_eq,run_of_executes_to_halt _ he hs _ ht]
  exact ho

/-- The same count bounds ordinary three-symbol TM0 transitions. -/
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

@[simp] theorem decode_simulator_code : decodeProgram code=program := by simp [code]

/-- The simulator belongs to the unchanged numerical program enumeration. -/
theorem code_bounded_output (e M : Nat) (fuel : Word) (c : Config)
    (hq : c.1≤e) (hM : 4*e+2≤M) :
    haltOutput (decodeProgram code)
      (boundedRun (decodeProgram code) (budget e M fuel.length (value fuel))
        (embed 0 e M fuel c)).1=
      haltOutput (decodeProgram e) (boundedRun (decodeProgram e) (value fuel) c).1 := by
  simpa only [decode_simulator_code] using bounded_output e M fuel c hq hM

/-- A decoded word is simulated after its packet has already been prepared. -/
theorem prepared_word (e : Nat) (fuel x : Word) :
    haltOutput program (boundedRun program (budget e (4*e+2) fuel.length (value fuel))
      (embed 0 e (4*e+2) fuel (initial x))).1=evalCode e x (value fuel) := by
  exact bounded_output e (4*e+2) fuel (initial x) (Nat.zero_le _) le_rfl

/-- Exact size of the prepared finite tape representation. -/
theorem span_embed (label e M : Nat) (fuel : Word) (c : Config) (hq : c.1≤M) :
    span (embed label e M fuel c).2=span c.2+(e+M+6)+fuel.length+4 := by
  simp only [span,embed,List.length_append,PNP.MovingPacketLayout.payload_length e c.1 M fuel hq]
  omega

/-- Any actual intermediate prefix within the supplied budget satisfies a
coarse arena bound. This follows from charged transitions, not endpoint frames. -/
theorem intermediate_span (e M : Nat) (fuel : Word) (c d : Config) (t : Nat)
    (hq : c.1≤e) (hM : 4*e+2≤M)
    (he : Executes (step program) (embed 0 e M fuel c) t d)
    (ht : t≤budget e M fuel.length (value fuel)) :
    span d.2≤span c.2+(e+M+6)+fuel.length+4+budget e M fuel.length (value fuel) := by
  have h := PNP.BinaryTapeResources.span_executes program he
  rw [span_embed 0 e M fuel c (by omega)] at h
  omega

/-- A uniform arena bound also covers every bounded-run prefix. -/
theorem bounded_prefix_span (e M : Nat) (fuel : Word) (c : Config) (t : Nat)
    (hq : c.1≤e) (hM : 4*e+2≤M) (ht : t≤budget e M fuel.length (value fuel)) :
    span (boundedRun program t (embed 0 e M fuel c)).1.2≤
      span c.2+(e+M+6)+fuel.length+4+budget e M fuel.length (value fuel) :=
  intermediate_span e M fuel c _ _ hq hM (boundedRun_executes program t _)
    ((boundedRun_count_le program t _).trans ht)

end PNP.MovingPacketSimulator
