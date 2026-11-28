import PNP.ExternalInitializerCandidate
import PNP.BinaryTapeCongruence

/-! Boolean terminal normalization for the literal candidate transformation.
Successful instructions are validated against the old source-program length. -/
namespace PNP.BinaryBooleanize
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.ExternalInitializerCandidate (booleanInstruction booleanize)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 4000000

@[simp] theorem length (p : Program) : (booleanize p).length=p.length+1 := by
  simp [booleanize]

theorem lookup_source (p : Program) (q : Nat) (a : Symbol) (hq : q<p.length) :
    lookup (booleanize p) q a=some (booleanInstruction p q a) := by
  unfold lookup booleanize
  rw [List.getElem?_append_left (by simpa using hq),List.getElem?_map,List.getElem?_range hq]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem lookup_final (p : Program) (a : Symbol) :
    lookup (booleanize p) p.length a=some (p.length,0) := by
  unfold lookup booleanize
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_range,Nat.sub_self]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Existing active instructions do not change when the final row is added. -/
theorem step_preserved (p : Program) {c d : Config} (hs : step p c=some d) :
    step (booleanize p) c=some d := by
  obtain ⟨q,op,t,hl,hq,ha,rfl⟩ := (PNP.BinaryObservation.step_some_iff p c d).mp hs
  have hc := PNP.BinarySubroutineComposition.lookup_label_lt hl
  have hop : 1≤op ∧ op≤5 := PNP.BinaryObservation.action_success_iff op c.2 |>.mp (by simp [ha])
  have hi : booleanInstruction p c.1 c.2.2.1=(q,op) := by
    simp [booleanInstruction,hl,hq,hop]
  simp only [step,lookup_source p c.1 c.2.2.1 hc,hi,Option.bind_some,length,
    show q<p.length+1 by omega,↓reduceIte,ha,Option.map_some]

/-- Every successful source trace is retained with exactly its original count. -/
theorem executes_preserved (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) : Executes (step (booleanize p)) c t d := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_preserved p hs) ih

/-- The final source label stays within the old table, including a zero-step call. -/
theorem final_label_lt (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) : d.1<p.length := by
  induction h with
  | refl c => exact hc
  | next hs _ ih => exact ih (PNP.DecoderResources.step_label_lt p _ _ hs)

def answer (p : Program) (c : Config) : Bool := decide (haltOutput p c=some true)
def final (p : Program) (c : Config) : Config := (p.length,write (some (answer p c)) c.2)

theorem terminal_instruction (p : Program) (c : Config) (hs : step p c=none) :
    booleanInstruction p c.1 c.2.2.1=(p.length,if answer p c then 5 else 4) := by
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp [booleanInstruction,hl,answer,haltOutput]
  | some ins =>
    rcases ins with ⟨q,op⟩
    have hn : ¬(q<p.length ∧ 1≤op ∧ op≤5) := by
      rintro ⟨hq,hop⟩
      have ha := (PNP.BinaryObservation.action_success_iff op c.2).mpr hop
      cases he : action op c.2 with
      | none => simp [he] at ha
      | some t => simp [step,hl,hq,he] at hs
    by_cases hop : op=0 <;> simp [booleanInstruction,hl,hn,answer,haltOutput,hop]

/-- A terminal source case takes one real Boolean write, then enters explicit halt. -/
theorem terminal_step (p : Program) (c : Config) (hq : c.1<p.length) (hs : step p c=none) :
    step (booleanize p) c=some (final p c) := by
  simp only [step,lookup_source p c.1 c.2.2.1 hq,terminal_instruction p c hs,
    Option.bind_some,length,Nat.lt_succ_self,↓reduceIte]
  cases hb : answer p c <;> simp [hb,action,final]

@[simp] theorem final_halts (p : Program) (c : Config) : step (booleanize p) (final p c)=none := by
  simp [step,final,lookup_final,action]

@[simp] theorem final_output (p : Program) (c : Config) :
    haltOutput (booleanize p) (final p c)=some (answer p c) := by
  simp [haltOutput,final,lookup_final,write]

/-- A halting source run is Booleanized with exactly one additional transition. -/
theorem executes_answer (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none) :
    Executes (step (booleanize p)) c (t+1) (final p d) :=
  executes_trans (executes_preserved p h)
    (Executes.next (terminal_step p d (final_label_lt p h hc) hd) (Executes.refl _))

theorem bounded_answer (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    boundedRun (booleanize p) fuel c=(final p d,t+1) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (executes_answer p h hc hd) (final_halts p d) fuel hf

theorem bounded_output (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    haltOutput (booleanize p) (boundedRun (booleanize p) fuel c).1=some (answer p d) := by
  rw [bounded_answer p h hc hd fuel hf]
  exact final_output p d

/-- The transformed finite table uses the existing numerical enumeration. -/
def code (p : Program) : Nat := Encodable.encode (booleanize p)

@[simp] theorem decode_code (p : Program) : decodeProgram (code p)=booleanize p := by simp [code]

theorem code_output (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    haltOutput (decodeProgram (code p)) (boundedRun (decodeProgram (code p)) fuel c).1=
      some (answer p d) := by
  simpa only [decode_code] using bounded_output p h hc hd fuel hf

end PNP.BinaryBooleanize
