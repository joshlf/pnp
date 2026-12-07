import PNP.SelectedDispatchCandidate

/-!
Branch equations for the dispatcher's numerical specification
`SelectedDispatchCandidate.result`.

These lemmas preserve the optional `0` / `payload + 1` numbering, allow
present-zero payloads (`r = 0`, `j = 0`, or `u = 0`), and handle explicit halt
(`opcode = 0`) before checking successor-row presence.
-/
namespace PNP.DispatchResult
open PNP.BinaryMachine PNP.SelectedListDecoder
open PNP.SelectedDispatchCandidate (result)

/-- Exit tag returned on an explicit halt instruction, encoding the simulated
tape symbol under the head (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def haltTag : Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- When state row `q` is absent from program code `e`, dispatch fails with `(0, 0)`. -/
@[simp] theorem outer_absent (e q : Nat) (s : Symbol) (h : select e q=0) :
    result e q s=(0,0) := by
  simp [result,lookupCode,instructionCode,h]

/-- When row `q` is present (`r + 1`) but symbol `s` has no entry in row `r`,
dispatch fails with `(0, 0)`. -/
@[simp] theorem inner_absent (e q r : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=0) :
    result e q s=(0,0) := by
  simp [result,lookupCode,instructionCode,hout,hin]

/-- Present outer and inner selections decode `lookupCode e q a` directly by
unpairing `j`, without any additional predecessor adjustment. -/
theorem lookup_present (e q a r j d o : Nat)
    (hout : select e q=r+1) (hin : select r a=j+1) (hpair : Nat.unpair j=(d,o)) :
    lookupCode e q a=some (d,o) := by
  simp [lookupCode,instructionCode,hout,hin,PNP.SquareShell.walk_eq_unpair,hpair]

/-- On opcode `0` (explicit halt), dispatch returns `(haltTag s, 0)` with no
successor-row validation hypothesis. -/
theorem halt_of_lookup (e q d : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,0)) :
    result e q s=(haltTag s,0) := by
  rw [PNP.SelectedDispatchCandidate.result.eq_def,hlookup]
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Explicit-halt branch stated directly in terms of outer/inner `select` and
`Nat.unpair`. -/
theorem halt_result (e q r j d : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,0)) : result e q s=(haltTag s,0) :=
  halt_of_lookup e q d s (lookup_present e q _ r j d 0 hout hin hpair)

/-- On an active opcode (`1 ≤ o ≤ 5`) whose successor row `d` is present
(`select e d = u + 1`), dispatch returns `(o + 2, d)`. -/
theorem active_of_lookup (e q d o u : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o))
    (hpos : 1≤o) (hfive : o≤5) (hnext : select e d=u+1) :
    result e q s=(o+2,d) := by
  have hn : o≠0 := by omega
  simp [result,hlookup,hn,hfive,rowPresent,hnext]

/-- Active-branch equation stated via raw selections. A present empty successor
row is valid: the payload `u` may equal `0`. -/
theorem active_present (e q r j d o u : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hpos : 1≤o) (hfive : o≤5)
    (hnext : select e d=u+1) : result e q s=(o+2,d) :=
  active_of_lookup e q d o u s (lookup_present e q _ r j d o hout hin hpair) hpos hfive hnext

/-- On a nonzero opcode whose successor row `d` is absent (`select e d = 0`),
dispatch fails with `(0, 0)`. -/
theorem absent_successor_of_lookup (e q d o : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o))
    (hpos : 1≤o) (hnext : select e d=0) : result e q s=(0,0) := by
  have hn : o≠0 := by omega
  simp [result,hlookup,hn,rowPresent,hnext]

/-- Absent-successor failure branch stated directly in terms of `select` and
`Nat.unpair`. -/
theorem active_absent (e q r j d o : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hpos : 1≤o) (hnext : select e d=0) :
    result e q s=(0,0) :=
  absent_successor_of_lookup e q d o s (lookup_present e q _ r j d o hout hin hpair) hpos hnext

/-- Any opcode strictly greater than `5` is invalid and yields `(0, 0)`. -/
theorem invalid_of_lookup (e q d o : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o)) (hbad : 5<o) :
    result e q s=(0,0) := by
  have hn : o≠0 := by omega
  have hfive : ¬o≤5 := by omega
  simp [result,hlookup,hn,hfive]

/-- Invalid-opcode failure branch stated directly in terms of `select` and
`Nat.unpair`. -/
theorem invalid_opcode (e q r j d o : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hbad : 5<o) : result e q s=(0,0) :=
  invalid_of_lookup e q d o s (lookup_present e q _ r j d o hout hin hpair) hbad

/-- Every numerical outcome tag lies in `0 .. 7`, matching the dispatcher's
eight physical exit rows. -/
theorem tag_lt_eight (e q : Nat) (s : Symbol) : (result e q s).1<8 := by
  cases hl : lookupCode e q (Encodable.encode s) with
  | none => simp [result,hl]
  | some ins =>
    rcases ins with ⟨d,o⟩
    by_cases ho : o=0
    · subst o
      rw [halt_of_lookup e q d s hl]
      cases s with
      | none => decide
      | some b => cases b <;> decide
    · by_cases hactive : o≤5 ∧ rowPresent e d=true
      · simpa [result,hl,ho,hactive] using (show o+2<8 by omega)
      · simp [result,hl,ho,hactive]

/-- Failure and halt return label `0`, while any returned active successor
label lies strictly below the saved program code `e`. No bound is asserted here
on the input state label `q`. -/
theorem label_zero_or_lt (e q : Nat) (s : Symbol) :
    (result e q s).2=0 ∨ (result e q s).2<e := by
  cases hl : lookupCode e q (Encodable.encode s) with
  | none => simp [result,hl]
  | some ins =>
    rcases ins with ⟨d,o⟩
    have hd := (PNP.DecoderResources.instruction_fields_lt e q (Encodable.encode s) (d,o) hl).1
    by_cases ho : o=0
    · subst o
      rw [halt_of_lookup e q d s hl]
      exact Or.inl rfl
    · by_cases hactive : o≤5 ∧ rowPresent e d=true
      · simp [result,hl,ho,hactive,hd]
      · simp [result,hl,ho,hactive]

end PNP.DispatchResult
