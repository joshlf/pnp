import PNP.IndexedBoolReaderCandidate
import PNP.BinaryMovingPacketFuelCore
import Mathlib.Tactic.IntervalCases

/-!
# Indexed Boolean Reader Row Metadata and Step Lemmas

Provides state-range facts, row-lookup projections (`lookup_forward`,
`lookup_restore`, `lookup_exit`), and single-step wrappers (`forward_step`,
`restore_step`) for the literal 53-state indexed Boolean reader table
`PNP.IndexedBoolReaderCandidate.programWithExits`.

## Scope and modeling boundaries
- States `0..15` form the forward scan/shift block (`forwardRows`), while the
  three 12-state restoration blocks start at `base none = 16`,
  `base (some false) = 28`, and `base (some true) = 40`, ending at caller-owned
  exit rows `base o + 11`.
- Standalone exit rows are empty, halting cleanly without conflating out-of-range
  absence with a Boolean `false` output (`standalone_exit`).
-/
namespace PNP.IndexedBoolReaderCore
open PNP.BinaryMachine PNP.IndexedBoolReaderCandidate

/-- `programWithExits ar fr tr` always has exactly `53` control states. -/
@[simp] theorem program_length (ar fr tr : Row) :
    (programWithExits ar fr tr).length=53 := rfl

/-- The standalone reader `program` has `53` control states. -/
@[simp] theorem standalone_length : program.length=53 := rfl

/-- Starting state index of the 12-state restoration subtable for captured
optional bit `o` (`16` for `none`, `28` for `some false`, `40` for `some true`). -/
def base : Option Bool → Nat
  | none => 16
  | some false => 28
  | some true => 40

/-- Selects the caller-supplied exit row (`ar`, `fr`, or `tr`) corresponding to
the captured optional bit `o`. -/
def resultRow (ar fr tr : Row) : Option Bool → Row
  | none => ar
  | some false => fr
  | some true => tr

/-- Every restoration block's final state `base o + 11` lies strictly below `53`. -/
theorem base_bound (o : Option Bool) : base o+11<53 := by
  cases o with | none => decide | some b => cases b <;> decide

/-- Each candidate exit state `exit o` coincides with offset `11` inside the
restoration block starting at `base o`. -/
theorem exit_eq (o : Option Bool) : IndexedBoolReaderCandidate.exit o=base o+11 := by
  cases o with | none => rfl | some b => cases b <;> rfl

/-- Looking up any forward state `q < 16` in `programWithExits` delegates
directly to `forwardRows`. -/
theorem lookup_forward (ar fr tr : Row) (q : Nat) (a : Symbol) (hq : q<16) :
    lookup (programWithExits ar fr tr) q a=lookup forwardRows q a := by
  unfold lookup
  rw [programWithExits,List.append_assoc,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (show q<forwardRows.length from hq)]

/-- Looking up local offset `i < 12` inside restoration block `base o`
delegates directly to `restoreRows (base o) (resultRow ar fr tr o)`. -/
theorem lookup_restore (ar fr tr : Row) (o : Option Bool) (i : Nat)
    (a : Symbol) (hi : i<12) :
    lookup (programWithExits ar fr tr) (base o+i) a=
      lookup (restoreRows (base o) (resultRow ar fr tr o)) i a := by
  cases o with
  | none => interval_cases i <;> rfl
  | some b => cases b <;> interval_cases i <;> rfl

/-- Looking up the exit state `exit o` on symbol `a` indexes directly into the
caller-supplied `resultRow ar fr tr o`. -/
theorem lookup_exit (ar fr tr : Row) (o : Option Bool) (a : Symbol) :
    lookup (programWithExits ar fr tr) (IndexedBoolReaderCandidate.exit o) a=
      (resultRow ar fr tr o)[Encodable.encode a]? := by
  rw [exit_eq,lookup_restore ar fr tr o 11 a (by decide)]
  rfl

/-- All three standalone exit ports have empty rows, halting cleanly with
`haltOutput = none` so absence is never conflated with `some false`. -/
theorem standalone_exit (o : Option Bool) (t : TapeData) :
    step program (IndexedBoolReaderCandidate.exit o,t)=none ∧
      haltOutput program (IndexedBoolReaderCandidate.exit o,t)=none := by
  have h : lookup program (IndexedBoolReaderCandidate.exit o) t.2.1=none := by
    rw [program,lookup_exit]
    cases o with | none => rfl | some b => cases b <;> rfl
  simp [step,haltOutput,h]

/-- Every instruction target inside the standalone 53-state table (including
invalid-opcode sinks) lies strictly below `53`; caller exit rows are unchecked. -/
theorem standalone_targets : ∀ row∈program,∀ ins∈row,ins.1<53 := by decide

/-- Executes one transition inside the forward subtable (`q < 16`, `next < 53`)
of `programWithExits ar fr tr`. -/
theorem forward_step (ar fr tr : Row) (q next op : Nat) (t t' : TapeData)
    (hq : q<16) (hn : next<53)
    (hl : lookup forwardRows q t.2.1=some (next,op))
    (ha : action op t=some t') :
    step (programWithExits ar fr tr) (q,t)=some (next,t') :=
  PNP.BinaryMovingPacketFuelCore.step_instruction _ _ _ _ _ _
    ((lookup_forward ar fr tr q _ hq).trans hl) (by simpa using hn) ha

/-- Executes one transition inside restoration block `base o` (`i < 11`,
`j < 12`) of `programWithExits ar fr tr`. -/
theorem restore_step (ar fr tr : Row) (o : Option Bool) (i j op : Nat)
    (t t' : TapeData) (hi : i<11) (hj : j<12)
    (hl : lookup (restoreRows (base o) (resultRow ar fr tr o)) i t.2.1=
      some (base o+j,op)) (ha : action op t=some t') :
    step (programWithExits ar fr tr) (base o+i,t)=some (base o+j,t') :=
  PNP.BinaryMovingPacketFuelCore.step_instruction _ _ _ _ _ _
    ((lookup_restore ar fr tr o i _ (by omega)).trans hl)
    (by have := base_bound o; rw [program_length]; omega) ha

end PNP.IndexedBoolReaderCore
