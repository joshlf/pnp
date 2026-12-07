import PNP.BinaryExternalBaselineTable

/-!
# Execution and Output Transport for the Baseline Assembly (`PNP.BinaryExternalBaselineAssembly`)

Using the static table split from `BinaryExternalBaselineTable`, this module
provides the exact step-count transport and halting-output lemmas for
`ExternalInitializerCandidate.baselineProgram`:

- **Initializer prefix (`initial_step`, `initial_execution`, `reject_output`)**:
  every active transition of `program` runs identically inside `baselineProgram`
  (since row `480` was empty and cannot execute in `program`), and malformed-
  input rejections at row `482` still report `haltOutput = some false`.
- **Port handoff (`ready_step`)**: row `480` transfers to row `484` in one
  symbol-preserving write step.
- **Relocated kernel (`kernel_execution`, `kernel_final_output`)**: every trace
  of `booleanize MovingPacketCandidate.program` runs shifted by `+484` inside
  `baselineProgram` with identical step count and preserved explicit halt output.
-/
namespace PNP.BinaryExternalBaselineAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.SelectedDispatchCandidate (address)
open PNP.ExternalInitializerCandidate
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- Away from the patched `"ready"` port `480`, instruction lookup in
`baselineProgram` agrees verbatim with `program` for all `q < program.length`. -/
theorem lookup_initial (q : Nat) (a : Symbol) (hq : q<program.length) (hne : q≠480) :
    lookup baselineProgram q a=lookup program q a := by
  unfold lookup
  rw [baseline_split,List.getElem?_append_left (by simpa only [initPrefix_length,
    PNP.ExternalInitializerTableFacts.program_length] using hq)]
  unfold initPrefix
  rw [List.getElem?_set_ne (Ne.symm hne)]

/-- Every active step of `program` is preserved identically in `baselineProgram`. -/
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

/-- Lifts `initial_step` to multi-step executions of `program` with exact step
count preserved. -/
theorem initial_execution {c d : Config} {t : Nat}
    (h : Executes (step program) c t d) : Executes (step baselineProgram) c t d := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (initial_step hs) ih

/-- Instruction lookup at the patched `"ready"` port (`480`): maps each tape
symbol `a` to `(484, Encodable.encode a + 3)`. -/
theorem ready_lookup (a : Symbol) : lookup baselineProgram 480 a=
    some (484,Encodable.encode a+3) := by
  unfold lookup
  rw [baseline_split,List.getElem?_append_left (by rw [initPrefix_length]; decide)]
  unfold initPrefix
  rw [List.getElem?_set_self (by rw [PNP.ExternalInitializerTableFacts.program_length]; decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Port handoff at row `480`: transfers control to row `484` while preserving
whichever of the three symbols sits under the head, at the cost of one physical
write. -/
theorem ready_step (t : TapeData) : step baselineProgram (480,t)=some (484,t) := by
  simp only [step,ready_lookup,Option.bind_some,
    PNP.ExternalInitializerTableFacts.baseline_program_length,show 484<3402 by decide,↓reduceIte]
  rcases t with ⟨l,a,r⟩
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Row `482` (`"rejectHalt"`) retains its explicit halt instruction `(482, 0)`
on every symbol in `baselineProgram`. -/
theorem reject_lookup (a : Symbol) : lookup baselineProgram 482 a=some (482,0) := by
  rw [lookup_initial 482 a (by rw [PNP.ExternalInitializerTableFacts.program_length]; decide) (by decide)]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Any configuration at row `482` with `some false` under the head reports
`haltOutput baselineProgram c = some false`. -/
theorem reject_output (c : Config) (hc : c.1=482) (hb : c.2.2.1=some false) :
    haltOutput baselineProgram c=some false := by
  simp [haltOutput,hc,reject_lookup,hb]

/-- Rewrites `baseline_split` in terms of `BinarySubroutineComposition.linked`
with empty suffix so standard relocation lemmas apply. -/
theorem kernel_linked : baselineProgram=linked initPrefix
    (booleanize PNP.MovingPacketCandidate.program) [] := by
  simp only [linked,initPrefix_length,List.append_nil]
  exact baseline_split

/-- Transports any multi-step execution of the Booleanized moving-packet kernel
into `baselineProgram` shifted by `+484` with unchanged step count. -/
theorem kernel_execution {c d : Config} {t : Nat}
    (h : Executes (step (booleanize PNP.MovingPacketCandidate.program)) c t d) :
    Executes (step baselineProgram) (shiftConfig 484 c) t (shiftConfig 484 d) := by
  rw [kernel_linked]
  simpa only [initPrefix_length] using executes_linked initPrefix [] h

/-- Instruction lookup inside the relocated kernel (`484 + q`) matches the
relocated lookup of `booleanize MovingPacketCandidate.program`. -/
theorem kernel_lookup (q : Nat) (a : Symbol)
    (hq : q<(booleanize PNP.MovingPacketCandidate.program).length) :
    lookup baselineProgram (484+q) a=
      (lookup (booleanize PNP.MovingPacketCandidate.program) q a).map (relocateInstruction 484) := by
  rw [kernel_linked]
  simpa only [initPrefix_length] using lookup_linked initPrefix
    (booleanize PNP.MovingPacketCandidate.program) [] q a hq

/-- Explicit halt outputs of the Booleanized kernel survive relocation into
`baselineProgram` verbatim. -/
theorem kernel_final_output (c : Config) :
    haltOutput baselineProgram (shiftConfig 484
      (PNP.BinaryBooleanize.final PNP.MovingPacketCandidate.program c))=
      some (PNP.BinaryBooleanize.answer PNP.MovingPacketCandidate.program c) := by
  simp only [haltOutput,shiftConfig,PNP.BinaryBooleanize.final]
  rw [kernel_lookup _ _ (by rw [PNP.BinaryBooleanize.length]; omega),PNP.BinaryBooleanize.lookup_final]
  simp [relocateInstruction,write]

end PNP.BinaryExternalBaselineAssembly
