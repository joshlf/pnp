import PNP.ExternalInitializerCandidate
import PNP.BinaryTapeCongruence

/-!
# Boolean Terminal Normalization for `BinaryMachine` Programs (`PNP.BinaryBooleanize`)

This module verifies the `ExternalInitializerCandidate.booleanize` program
transformation, which appends a single explicit halt row at state `p.length`
and redirects every non-active source transition (missing lookup, out-of-range
target label, invalid opcode, or halt instruction) to a single Boolean write
(`5` if `haltOutput p c = some true`, else `4`) transitioning into state
`p.length`:

- `step_preserved` and `executes_preserved` show that every valid active
  transition of `p` (validated against the original `p.length`) is preserved
  verbatim with the exact same step count.
- `terminal_step` and `executes_answer` show that any halting source run of
  `t` steps from a valid starting label `c.1 < p.length` finishes in
  `booleanize p` in exactly `t + 1` steps at `final p d` with explicit halting
  output `some (decide (haltOutput p d = some true))` (`bounded_output`,
  `code_output`).
-/
namespace PNP.BinaryBooleanize
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.ExternalInitializerCandidate (booleanInstruction booleanize)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 4000000

/-- `booleanize p` adds exactly one terminal halt row to `p`. -/
@[simp] theorem length (p : Program) : (booleanize p).length=p.length+1 := by
  simp [booleanize]

/-- Every original state `q < p.length` in `booleanize p` looks up to
`some (booleanInstruction p q a)`. -/
theorem lookup_source (p : Program) (q : Nat) (a : Symbol) (hq : q<p.length) :
    lookup (booleanize p) q a=some (booleanInstruction p q a) := by
  unfold lookup booleanize
  rw [List.getElem?_append_left (by simpa using hq),List.getElem?_map,List.getElem?_range hq]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- The appended halt row at state `p.length` has explicit halt instruction
`(p.length, 0)` on every tape symbol. -/
theorem lookup_final (p : Program) (a : Symbol) :
    lookup (booleanize p) p.length a=some (p.length,0) := by
  unfold lookup booleanize
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_range,Nat.sub_self]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Every active transition `step p c = some d` of the source program is
preserved identically by `booleanize p`. -/
theorem step_preserved (p : Program) {c d : Config} (hs : step p c=some d) :
    step (booleanize p) c=some d := by
  obtain ⟨q,op,t,hl,hq,ha,rfl⟩ := (PNP.BinaryObservation.step_some_iff p c d).mp hs
  have hc := PNP.BinarySubroutineComposition.lookup_label_lt hl
  have hop : 1≤op ∧ op≤5 := PNP.BinaryObservation.action_success_iff op c.2 |>.mp (by simp [ha])
  have hi : booleanInstruction p c.1 c.2.2.1=(q,op) := by
    simp [booleanInstruction,hl,hq,hop]
  simp only [step,lookup_source p c.1 c.2.2.1 hc,hi,Option.bind_some,length,
    show q<p.length+1 by omega,↓reduceIte,ha,Option.map_some]

/-- Every active source execution trace is preserved by `booleanize p` with its
exact original step count `t`. -/
theorem executes_preserved (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) : Executes (step (booleanize p)) c t d := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_preserved p hs) ih

/-- Any execution starting with `c.1 < p.length` keeps its final control label
strictly below `p.length` (including `t = 0`). -/
theorem final_label_lt (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) : d.1<p.length := by
  induction h with
  | refl c => exact hc
  | next hs _ ih => exact ih (PNP.DecoderResources.step_label_lt p _ _ hs)

/-- Booleanized output of a terminal source configuration `c`: `true` iff
`haltOutput p c = some true`, and `false` for `some false` or `none`. -/
def answer (p : Program) (c : Config) : Bool := decide (haltOutput p c=some true)

/-- Normalized terminal configuration reached in `booleanize p` from a halted
source configuration `c`: control label `p.length` with `some (answer p c)`
written at the head. -/
def final (p : Program) (c : Config) : Config := (p.length,write (some (answer p c)) c.2)

/-- At any terminal source configuration (`step p c = none`),
`booleanInstruction` emits `(p.length, 5)` if `answer p c = true` and
`(p.length, 4)` otherwise. -/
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

/-- From any terminal source configuration with `c.1 < p.length`, `booleanize p`
performs one Boolean write step and transitions directly to `final p c`. -/
theorem terminal_step (p : Program) (c : Config) (hq : c.1<p.length) (hs : step p c=none) :
    step (booleanize p) c=some (final p c) := by
  simp only [step,lookup_source p c.1 c.2.2.1 hq,terminal_instruction p c hs,
    Option.bind_some,length,Nat.lt_succ_self,↓reduceIte]
  cases hb : answer p c <;> simp [hb,action,final]

/-- `final p c` halts immediately (`step = none`) in `booleanize p`. -/
@[simp] theorem final_halts (p : Program) (c : Config) : step (booleanize p) (final p c)=none := by
  simp [step,final,lookup_final,action]

/-- `final p c` reports the explicit Boolean output `some (answer p c)`. -/
@[simp] theorem final_output (p : Program) (c : Config) :
    haltOutput (booleanize p) (final p c)=some (answer p c) := by
  simp [haltOutput,final,lookup_final,write]

/-- A `t`-step halting source execution from `c.1 < p.length` becomes a
`(t + 1)`-step execution in `booleanize p` ending at `final p d`. -/
theorem executes_answer (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none) :
    Executes (step (booleanize p)) c (t+1) (final p d) :=
  executes_trans (executes_preserved p h)
    (Executes.next (terminal_step p d (final_label_lt p h hc) hd) (Executes.refl _))

/-- Bounded-run characterization of `booleanize p`: for any `fuel ≥ t + 1`,
`boundedRun` stops at `(final p d, t + 1)`. -/
theorem bounded_answer (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    boundedRun (booleanize p) fuel c=(final p d,t+1) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (executes_answer p h hc hd) (final_halts p d) fuel hf

/-- Bounded halting output of `booleanize p` equals `some (answer p d)` for
every `fuel ≥ t + 1`. -/
theorem bounded_output (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    haltOutput (booleanize p) (boundedRun (booleanize p) fuel c).1=some (answer p d) := by
  rw [bounded_answer p h hc hd fuel hf]
  exact final_output p d

/-- Natural-number program code of `booleanize p` in the unchanged `Encodable`
numbering. -/
def code (p : Program) : Nat := Encodable.encode (booleanize p)

/-- Decoding `code p` recovers `booleanize p`. -/
@[simp] theorem decode_code (p : Program) : decodeProgram (code p)=booleanize p := by simp [code]

/-- Code-indexed form of `bounded_output` via `decodeProgram (code p)`. -/
theorem code_output (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) (hc : c.1<p.length) (hd : step p d=none)
    (fuel : Nat) (hf : t+1≤fuel) :
    haltOutput (decodeProgram (code p)) (boundedRun (decodeProgram (code p)) fuel c).1=
      some (answer p d) := by
  simpa only [decode_code] using bounded_output p h hc hd fuel hf

end PNP.BinaryBooleanize
