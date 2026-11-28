import PNP.SelectedDispatchCandidate

/-! Branch equations for the supplied dispatcher's numerical specification.
These preserve the original optional numbering, permit present-zero payloads,
and recognize explicit halt before inspecting successor-row presence. -/
namespace PNP.DispatchResult
open PNP.BinaryMachine PNP.SelectedListDecoder
open PNP.SelectedDispatchCandidate (result)

/-- The output observation uses the supplied simulated symbol, never a delimiter. -/
def haltTag : Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

@[simp] theorem outer_absent (e q : Nat) (s : Symbol) (h : select e q=0) :
    result e q s=(0,0) := by
  simp [result,lookupCode,instructionCode,h]

@[simp] theorem inner_absent (e q r : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=0) :
    result e q s=(0,0) := by
  simp [result,lookupCode,instructionCode,hout,hin]

/-- The instruction payload is split without another predecessor adjustment. -/
theorem lookup_present (e q a r j d o : Nat)
    (hout : select e q=r+1) (hin : select r a=j+1) (hpair : Nat.unpair j=(d,o)) :
    lookupCode e q a=some (d,o) := by
  simp [lookupCode,instructionCode,hout,hin,PNP.SquareShell.walk_eq_unpair,hpair]

/-- No successor-validation hypothesis occurs in the explicit-halt branch. -/
theorem halt_of_lookup (e q d : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,0)) :
    result e q s=(haltTag s,0) := by
  rw [PNP.SelectedDispatchCandidate.result.eq_def,hlookup]
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem halt_result (e q r j d : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,0)) : result e q s=(haltTag s,0) :=
  halt_of_lookup e q d s (lookup_present e q _ r j d 0 hout hin hpair)

theorem active_of_lookup (e q d o u : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o))
    (hpos : 1≤o) (hfive : o≤5) (hnext : select e d=u+1) :
    result e q s=(o+2,d) := by
  have hn : o≠0 := by omega
  simp [result,hlookup,hn,hfive,rowPresent,hnext]

/-- A present empty successor row is valid: the payload u may equal zero. -/
theorem active_present (e q r j d o u : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hpos : 1≤o) (hfive : o≤5)
    (hnext : select e d=u+1) : result e q s=(o+2,d) :=
  active_of_lookup e q d o u s (lookup_present e q _ r j d o hout hin hpair) hpos hfive hnext

theorem absent_successor_of_lookup (e q d o : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o))
    (hpos : 1≤o) (hnext : select e d=0) : result e q s=(0,0) := by
  have hn : o≠0 := by omega
  simp [result,hlookup,hn,rowPresent,hnext]

theorem active_absent (e q r j d o : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hpos : 1≤o) (hnext : select e d=0) :
    result e q s=(0,0) :=
  absent_successor_of_lookup e q d o s (lookup_present e q _ r j d o hout hin hpair) hpos hnext

theorem invalid_of_lookup (e q d o : Nat) (s : Symbol)
    (hlookup : lookupCode e q (Encodable.encode s)=some (d,o)) (hbad : 5<o) :
    result e q s=(0,0) := by
  have hn : o≠0 := by omega
  have hfive : ¬o≤5 := by omega
  simp [result,hlookup,hn,hfive]

theorem invalid_opcode (e q r j d o : Nat) (s : Symbol)
    (hout : select e q=r+1) (hin : select r (Encodable.encode s)=j+1)
    (hpair : Nat.unpair j=(d,o)) (hbad : 5<o) : result e q s=(0,0) :=
  invalid_of_lookup e q d o s (lookup_present e q _ r j d o hout hin hpair) hbad

/-- Every numerical outcome corresponds to one of the eight physical exits. -/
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

/-- Failure/halt return zero; any returned active label lies below the saved
program number. No bound is asserted here for an arbitrary input label q. -/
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
