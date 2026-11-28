import PNP.BinaryExternalBaselineTable

/-! Exact-count execution and output interfaces for the literal baseline assembly. -/
namespace PNP.BinaryExternalBaselineAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.SelectedDispatchCandidate (address)
open PNP.ExternalInitializerCandidate
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem lookup_initial (q : Nat) (a : Symbol) (hq : q<program.length) (hne : q≠480) :
    lookup baselineProgram q a=lookup program q a := by
  unfold lookup
  rw [baseline_split,List.getElem?_append_left (by simpa only [initPrefix_length,
    PNP.ExternalInitializerTableFacts.program_length] using hq)]
  unfold initPrefix
  rw [List.getElem?_set_ne (Ne.symm hne)]

theorem initial_step {c d : Config} (h : step program c=some d) :
    step baselineProgram c=some d := by
  obtain ⟨q,op,t,hl,hq,ha,rfl⟩ := (PNP.BinaryObservation.step_some_iff program c d).mp h
  have hc := lookup_label_lt hl
  have hn : c.1≠480 := by
    intro he
    simp only [lookup,he,ready_empty,Option.bind_some,List.getElem?_nil] at hl
    cases hl
  have hq' : q<baselineProgram.length := by
    rw [PNP.ExternalInitializerTableFacts.program_length] at hq
    rw [PNP.ExternalInitializerTableFacts.baseline_program_length]
    omega
  simp only [step,lookup_initial c.1 c.2.2.1 hc hn,hl,Option.bind_some,hq',↓reduceIte,
    ha,Option.map_some]

theorem initial_execution {c d : Config} {t : Nat}
    (h : Executes (step program) c t d) : Executes (step baselineProgram) c t d := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (initial_step hs) ih

theorem ready_lookup (a : Symbol) : lookup baselineProgram 480 a=
    some (484,Encodable.encode a+3) := by
  unfold lookup
  rw [baseline_split,List.getElem?_append_left (by rw [initPrefix_length]; decide)]
  unfold initPrefix
  rw [List.getElem?_set_self (by rw [PNP.ExternalInitializerTableFacts.program_length]; decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- The entry transfer preserves whichever of the three symbols is under the head,
while charging exactly one physical write. -/
theorem ready_step (t : TapeData) : step baselineProgram (480,t)=some (484,t) := by
  simp only [step,ready_lookup,Option.bind_some,
    PNP.ExternalInitializerTableFacts.baseline_program_length,show 484<3402 by decide,↓reduceIte]
  rcases t with ⟨l,a,r⟩
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem reject_lookup (a : Symbol) : lookup baselineProgram 482 a=some (482,0) := by
  rw [lookup_initial 482 a (by rw [PNP.ExternalInitializerTableFacts.program_length]; decide) (by decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem reject_output (c : Config) (hc : c.1=482) (hb : c.2.2.1=some false) :
    haltOutput baselineProgram c=some false := by
  simp [haltOutput,hc,reject_lookup,hb]

theorem kernel_linked : baselineProgram=linked initPrefix
    (booleanize PNP.MovingPacketCandidate.program) [] := by
  simp only [linked,initPrefix_length,List.append_nil]
  exact baseline_split

theorem kernel_execution {c d : Config} {t : Nat}
    (h : Executes (step (booleanize PNP.MovingPacketCandidate.program)) c t d) :
    Executes (step baselineProgram) (shiftConfig 484 c) t (shiftConfig 484 d) := by
  rw [kernel_linked]
  simpa only [initPrefix_length] using executes_linked initPrefix [] h

theorem kernel_lookup (q : Nat) (a : Symbol)
    (hq : q<(booleanize PNP.MovingPacketCandidate.program).length) :
    lookup baselineProgram (484+q) a=
      (lookup (booleanize PNP.MovingPacketCandidate.program) q a).map (relocateInstruction 484) := by
  rw [kernel_linked]
  simpa only [initPrefix_length] using lookup_linked initPrefix
    (booleanize PNP.MovingPacketCandidate.program) [] q a hq

/-- Explicit halt opcodes remain halted after relocation into the larger table. -/
theorem kernel_final_output (c : Config) :
    haltOutput baselineProgram (shiftConfig 484
      (PNP.BinaryBooleanize.final PNP.MovingPacketCandidate.program c))=
      some (PNP.BinaryBooleanize.answer PNP.MovingPacketCandidate.program c) := by
  simp only [haltOutput,shiftConfig,PNP.BinaryBooleanize.final]
  rw [kernel_lookup _ _ (by rw [PNP.BinaryBooleanize.length]; omega),PNP.BinaryBooleanize.lookup_final]
  simp [relocateInstruction,write]

end PNP.BinaryExternalBaselineAssembly
