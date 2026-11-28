import PNP.IndexedBoolReaderCandidate
import PNP.BinaryMovingPacketFuelCore
import Mathlib.Tactic.IntervalCases

/-! Row metadata for the literal 53-state candidate. General physical scan lemmas
are reused from BinaryMovingPacketFuelCore, with no block-move instruction. -/
namespace PNP.IndexedBoolReaderCore
open PNP.BinaryMachine PNP.IndexedBoolReaderCandidate

@[simp] theorem program_length (ar fr tr : Row) :
    (programWithExits ar fr tr).length=53 := rfl

@[simp] theorem standalone_length : program.length=53 := rfl

def base : Option Bool → Nat
  | none => 16
  | some false => 28
  | some true => 40

def resultRow (ar fr tr : Row) : Option Bool → Row
  | none => ar
  | some false => fr
  | some true => tr

theorem base_bound (o : Option Bool) : base o+11<53 := by
  cases o with | none => decide | some b => cases b <;> decide

theorem exit_eq (o : Option Bool) : IndexedBoolReaderCandidate.exit o=base o+11 := by
  cases o with | none => rfl | some b => cases b <;> rfl

theorem lookup_forward (ar fr tr : Row) (q : Nat) (a : Symbol) (hq : q<16) :
    lookup (programWithExits ar fr tr) q a=lookup forwardRows q a := by
  unfold lookup
  rw [programWithExits,List.append_assoc,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (show q<forwardRows.length from hq)]

theorem lookup_restore (ar fr tr : Row) (o : Option Bool) (i : Nat)
    (a : Symbol) (hi : i<12) :
    lookup (programWithExits ar fr tr) (base o+i) a=
      lookup (restoreRows (base o) (resultRow ar fr tr o)) i a := by
  cases o with
  | none => interval_cases i <;> rfl
  | some b => cases b <;> interval_cases i <;> rfl

theorem lookup_exit (ar fr tr : Row) (o : Option Bool) (a : Symbol) :
    lookup (programWithExits ar fr tr) (IndexedBoolReaderCandidate.exit o) a=
      (resultRow ar fr tr o)[Encodable.encode a]? := by
  rw [exit_eq,lookup_restore ar fr tr o 11 a (by decide)]
  rfl

/-- Standalone ports are empty, and do not conflate absence with false output. -/
theorem standalone_exit (o : Option Bool) (t : TapeData) :
    step program (IndexedBoolReaderCandidate.exit o,t)=none ∧
      haltOutput program (IndexedBoolReaderCandidate.exit o,t)=none := by
  have h : lookup program (IndexedBoolReaderCandidate.exit o) t.2.1=none := by
    rw [program,lookup_exit]
    cases o with | none => rfl | some b => cases b <;> rfl
  simp [step,haltOutput,h]

/-- All literal instruction targets, including the invalid-opcode sink, are
inside the standalone finite control. Caller-owned exit rows are unrestricted. -/
theorem standalone_targets : ∀ row∈program,∀ ins∈row,ins.1<53 := by decide

theorem forward_step (ar fr tr : Row) (q next op : Nat) (t t' : TapeData)
    (hq : q<16) (hn : next<53)
    (hl : lookup forwardRows q t.2.1=some (next,op))
    (ha : action op t=some t') :
    step (programWithExits ar fr tr) (q,t)=some (next,t') :=
  PNP.BinaryMovingPacketFuelCore.step_instruction _ _ _ _ _ _
    ((lookup_forward ar fr tr q _ hq).trans hl) (by simpa using hn) ha

theorem restore_step (ar fr tr : Row) (o : Option Bool) (i j op : Nat)
    (t t' : TapeData) (hi : i<11) (hj : j<12)
    (hl : lookup (restoreRows (base o) (resultRow ar fr tr o)) i t.2.1=
      some (base o+j,op)) (ha : action op t=some t') :
    step (programWithExits ar fr tr) (base o+i,t)=some (base o+j,t') :=
  PNP.BinaryMovingPacketFuelCore.step_instruction _ _ _ _ _ _
    ((lookup_restore ar fr tr o i _ (by omega)).trans hl)
    (by have := base_bound o; rw [program_length]; omega) ha

end PNP.IndexedBoolReaderCore
