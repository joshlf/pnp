import PNP.BinaryExternalBaselineAssembly

/-! The literal external baseline decides the bounded-acceptance language once
its stated ordinary-input initialization theorem is supplied. The prepared kernel
and all linking/Booleanization obligations are already discharged here. -/
namespace PNP.BinaryExternalBaseline
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.ExternalInitializerCandidate
open PNP.BinaryExternalBaselineAssembly
open PNP.ExternalInitializerBounds
set_option maxHeartbeats 3000000

/-- Blank cells released to the left by physical preparation represent the same
infinite tape as the prepared simulator's ordinary empty left frame. -/
theorem prepared_equiv (e : Nat) (x : Word) (s : Nat) :
    toConfig (prepared 0 e x s)=toConfig
      (PNP.MovingPacketCandidate.embed 0 e (4*e+2) (fuel s) (initial x)) := by
  exact PNP.BinaryTapeCongruence.left_blanks 0 (e+x.length+3)
    ((x.map some).head?.getD none)
    (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s) ++ (x.map some).tail)

/-- A genuinely prepared packet executes the relocated Booleanized kernel.
The bound includes its final charged Boolean write. -/
theorem kernel_prepared (e : Nat) (x : Word) (s : Nat) :
    ∃ t d, t≤PNP.MovingPacketCandidate.budget e (4*e+2) (s+1) (2^s)+1 ∧
      Executes (step baselineProgram) (prepared 484 e x s) t d ∧
      haltOutput baselineProgram d=some (decide (evalCode e x (2^s)=some true)) := by
  obtain ⟨t,c,ht,he,hs,ho⟩ := PNP.MovingPacketSimulator.intended_output
    e (4*e+2) (fuel s) (initial x) (Nat.zero_le _) le_rfl
  obtain ⟨d,hd,hcd⟩ := PNP.BinaryTapeCongruence.executes
    PNP.MovingPacketCandidate.program he (prepared_equiv e x s).symm
  have hds : step PNP.MovingPacketCandidate.program d=none :=
    (PNP.BinaryTapeCongruence.step_none PNP.MovingPacketCandidate.program hcd).mp hs
  have hdo : haltOutput PNP.MovingPacketCandidate.program d=evalCode e x (2^s) := by
    rw [←PNP.BinaryTapeCongruence.observation PNP.MovingPacketCandidate.program hcd]
    simpa only [fuel_value,evalCode,evaluate] using ho
  have hh := PNP.BinaryBooleanize.executes_answer PNP.MovingPacketCandidate.program hd
    (show (prepared 0 e x s).1<PNP.MovingPacketCandidate.program.length by
      change 0<PNP.MovingPacketCandidate.program.length
      rw [PNP.MovingPacketTableFacts.program_length]
      decide) hds
  have hg := kernel_execution hh
  refine ⟨t+1,shiftConfig 484 (PNP.BinaryBooleanize.final PNP.MovingPacketCandidate.program d),?_,?_,?_⟩
  · simpa only [fuel_length,fuel_value] using Nat.add_le_add_right ht 1
  · simpa only [shiftConfig,prepared,Nat.add_zero] using hg
  · rw [kernel_final_output]
    simp only [PNP.BinaryBooleanize.answer,hdo]

/-- The ready continuation is a real additional write, so this complete call
has two transitions beyond the prepared kernel's reported source runtime. -/
theorem ready_prepared (e : Nat) (x : Word) (s : Nat) :
    ∃ t d, t≤1+PNP.MovingPacketCandidate.budget e (4*e+2) (s+1) (2^s)+1 ∧
      Executes (step baselineProgram) (prepared 480 e x s) t d ∧
      haltOutput baselineProgram d=some (decide (evalCode e x (2^s)=some true)) := by
  obtain ⟨t,d,ht,he,ho⟩ := kernel_prepared e x s
  refine ⟨t+1,d,by omega,?_,ho⟩
  exact Executes.next (ready_step (prepared 480 e x s).2) he

/-- Actual successful initialization plus quotient equality suffices: finite
blank padding never changes either the subsequent physical count or output. -/
theorem valid_input (y : Word) (e : Nat) (x : Word) (s : Nat)
    (hp : PNP.BoundedAcceptance.parse y=some (e,x,s))
    (hi : ∃ c, Executes (step program) (initial y) (validCost e x.length s) c ∧
      toConfig c=toConfig (prepared (PNP.SelectedDispatchCandidate.address blocks "ready") e x s))
    (hb : validCost e x.length s≤256*(y.length+1)^2) :
    evaluate baselineProgram y (2^(5*y.length+18))=
      some (PNP.BoundedAcceptance.baseline y) := by
  obtain ⟨c,hc,hce⟩ := hi
  rw [ready_address] at hce
  have he := initial_execution hc
  obtain ⟨t,d,ht,hd,ho⟩ := ready_prepared e x s
  obtain ⟨d',hd',hdd'⟩ := PNP.BinaryTapeCongruence.executes baselineProgram hd hce.symm
  have htotal := executes_trans he hd'
  have hout : haltOutput baselineProgram d'=some (PNP.BoundedAcceptance.baseline y) := by
    rw [←PNP.BinaryTapeCongruence.observation baselineProgram hdd',ho]
    simp [PNP.BoundedAcceptance.baseline,hp]
  have hparams := PNP.BoundedAcceptance.parsed_bounds y e x s hp
  have hclock := complete_clock e s y.length hparams.1 hparams.2.2
  exact (evaluate_spec baselineProgram y _ _).mpr
    ⟨validCost e x.length s+t,by omega,d',htotal,hout⟩

/-- A rejected encoding keeps its physical false output in the larger table. -/
theorem malformed_input (y : Word) (hp : PNP.BoundedAcceptance.parse y=none)
    (hi : ∃ t c, t≤256*(y.length+1)^2 ∧
      Executes (step program) (initial y) t c ∧
      c.1=PNP.SelectedDispatchCandidate.address blocks "rejectHalt" ∧
      c.2.2.1=some false ∧ step program c=none) :
    evaluate baselineProgram y (2^(5*y.length+18))=
      some (PNP.BoundedAcceptance.baseline y) := by
  obtain ⟨t,c,ht,he,hq,hb,_⟩ := hi
  have ho := reject_output c (by simpa only [reject_address] using hq) hb
  rw [PNP.BoundedAcceptance.baseline_malformed y hp]
  exact (evaluate_spec baselineProgram y _ false).mpr
    ⟨t,ht.trans (rejection_clock y.length),c,initial_execution he,ho⟩

/-- This conditional theorem isolates the sole remaining input-preparation
premise. Every simulator, table-linking, time, and output obligation is proved. -/
theorem baseline_of_initialization (h : IntendedInitialization) : IntendedBaseline := by
  intro y
  change evaluate (decodeProgram baselineCode) y _=_
  have hcode : decodeProgram baselineCode=baselineProgram := by simp [baselineCode]
  rw [hcode]
  have hi := h y
  cases hp : PNP.BoundedAcceptance.parse y with
  | none =>
    simp only [hp] at hi
    exact malformed_input y hp hi
  | some p =>
    rcases p with ⟨e,x,s⟩
    simp only [hp] at hi
    exact valid_input y e x s hp hi.1 hi.2

end PNP.BinaryExternalBaseline
