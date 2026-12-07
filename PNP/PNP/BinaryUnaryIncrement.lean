import PNP.BinaryUnaryRecord
import Mathlib.Tactic.NormNum

/-!
# Physical increments of compact two-field unary records

This module constructs two finite-control three-symbol Turing machine programs
that operate on `PNP.BinaryUnaryRecord.record` layouts:

- `Second`: increments the second unary field `(a, b) ↦ (a, b + 1)` in
  `2*a + 2*b + 6` steps.
- `First`: increments the first unary field `(a, b) ↦ (a + 1, b)` in
  `2*a + (if b = 0 then 6 else 2*b + 8)` steps, shifting a nonempty second
  field right by one cell.

Both machines consume one explicitly reserved blank immediately following the
old final delimiter and return to the fixed leading anchor without performing
hidden allocation or disturbing exterior tape frames `l` and `r`. Each
namespace exposes a composable table `programWithExit` (with a caller-owned
exit row), a standalone halting `program`, exact step counts, linear bounds,
and count-preserving Mathlib `TM0` execution theorems.
-/
namespace PNP.BinaryUnaryIncrement
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

namespace Second
/-- Entry state: expects the head on the record's leading anchor blank and steps right. -/
abbrev enter : Nat := 0
/-- Rightward scan across the first unary field `1^a` up to the middle separator blank. -/
abbrev scanFirst : Nat := 1
/-- Rightward scan across the second unary field `1^b` up to its trailing delimiter blank. -/
abbrev scanSecond : Nat := 2
/-- Reversal state entered immediately after overwriting the trailing delimiter with `1`. -/
abbrev turn : Nat := 3
/-- Leftward return scan across the old `b` ones of the second field. -/
abbrev backSecond : Nat := 4
/-- Leftward return scan across the `a` ones of the first field to the leading anchor. -/
abbrev backFirst : Nat := 5
/-- Caller-owned exit state reached back at the leading anchor blank. -/
abbrev done : Nat := 6

/-- Seven-state finite transition table for incrementing the second unary field,
parameterized by `exitRow` at state `done` so callers can link it directly into
larger machines without modifying internal transitions. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  [[(scanFirst,2),(enter,0),(enter,0)],
   [(scanSecond,2),(enter,0),(scanFirst,2)],
   [(turn,5),(enter,0),(scanSecond,2)],
   [(backSecond,1),(backSecond,1),(backSecond,1)],
   [(backFirst,1),(enter,0),(backSecond,1)],
   [(done,3),(enter,0),(backFirst,1)],exitRow]
/-- Standalone halting version of the second-field incrementer, instantiated
with `PNP.BinaryCounter.haltRow` at state `done`. -/
def program : Program := programWithExit PNP.BinaryCounter.haltRow
variable (exitRow : List BinaryMachine.Instruction)

private theorem finish (a : Nat) (l tail : List Symbol) :
    Executes (step (programWithExit exitRow))
      (leftAt backFirst l (List.replicate a true) tail) (a+1)
      (done,l,none,List.replicate a (some true)++tail) := by
  have h := left_scan (programWithExit exitRow) backFirst (List.replicate a true) l tail
    (by norm_num [programWithExit]) (by intro b hb; simp only [List.mem_replicate] at hb; rcases hb with ⟨_,rfl⟩; rfl)
  simp only [List.length_replicate,List.reverse_replicate,List.map_replicate] at h
  exact executes_trans h (Executes.next (show step (programWithExit exitRow)
    (backFirst,l,none,List.replicate a (some true)++tail)=
      some (done,l,none,List.replicate a (some true)++tail) from rfl) (Executes.refl _))

/-- Increment the second field, move its final delimiter right one position by
consuming the reserved blank in `none :: r`, and return to the fixed record
anchor in exactly `2*a + 2*b + 6` transitions. The first field and exterior
frames `l` and `r` are unchanged. -/
theorem increments (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (record enter a b l (none::r)) (2*a+2*b+6)
      (record done a (b+1) l r) := by
  let left := List.replicate a (some true)++none::l
  let tail := List.replicate b (some true)++none::none::r
  have h0 : step (programWithExit exitRow) (record enter a b l (none::r))=
      some (cursor scanFirst (none::l) (List.replicate a (some true)++none::tail)) := by
    cases a <;> rfl
  have h1 := right_replicate (programWithExit exitRow) scanFirst (some true) a
    (none::l) (none::tail) (by norm_num [programWithExit]) rfl
  have h2 : step (programWithExit exitRow) (cursor scanFirst left (none::tail))=
      some (cursor scanSecond (none::left) tail) := by cases b <;> rfl
  have h3 := right_replicate (programWithExit exitRow) scanSecond (some true) b
    (none::left) (none::none::r) (by norm_num [programWithExit]) rfl
  have h4 : step (programWithExit exitRow)
      (cursor scanSecond (List.replicate b (some true)++none::left) (none::none::r))=
      some (turn,List.replicate b (some true)++none::left,some true,none::r) := rfl
  have h5 : step (programWithExit exitRow)
      (turn,List.replicate b (some true)++none::left,some true,none::r)=
      some (leftAt backSecond left (List.replicate b true) (some true::none::r)) := by
    cases b <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have h6 := left_scan (programWithExit exitRow) backSecond (List.replicate b true)
    left (some true::none::r) (by norm_num [programWithExit])
    (by intro x hx; simp only [List.mem_replicate] at hx; rcases hx with ⟨_,rfl⟩; rfl)
  simp only [List.length_replicate,List.reverse_replicate,List.map_replicate] at h6
  have h7 : step (programWithExit exitRow)
      (backSecond,left,none,List.replicate b (some true)++some true::none::r)=
      some (leftAt backFirst l (List.replicate a true)
        (none::(List.replicate b (some true)++some true::none::r))) := by
    cases a <;> simp only [left,List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have hf := finish exitRow a l (none::(List.replicate b (some true)++some true::none::r))
  have h := Executes.next h0 (executes_trans h1 (Executes.next h2
    (executes_trans h3 (Executes.next h4 (Executes.next h5 (executes_trans h6 (Executes.next h7 hf)))))))
  convert h using 1
  · omega
  · simp [record,List.replicate_succ',List.append_assoc]

/-- The standalone `program` halts immediately once it reaches `record done a b l r`. -/
@[simp] theorem halts (a b : Nat) (l r : List Symbol) : step program (record done a b l r)=none := rfl

/-- Bounded evaluation of the standalone `program` with any fuel `≥ 2*a + 2*b + 6`
terminates at `record done a (b + 1) l r` and charges exactly `2*a + 2*b + 6` steps. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : 2*a+2*b+6≤fuel) :
    boundedRun program fuel (record enter a b l (none::r))=
      (record done a (b+1) l r,2*a+2*b+6) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (increments PNP.BinaryCounter.haltRow a b l r)
    (halts _ _ _ _) fuel hf

/-- Exact transition count transferred to Mathlib's `Turing.TM0` model for `program`. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l (none::r)))
      (2*a+2*b+6) (toConfig (record done a (b+1) l r)) :=
  executes_toTM0 program (increments PNP.BinaryCounter.haltRow a b l r)
/-- Coarse linear upper bound `2*a + 2*b + 6 ≤ 2*(a + b + 4)` on the step count. -/
theorem linear_bound (a b : Nat) : 2*a+2*b+6 ≤ 2*(a+b+4) := by omega

/-- Natural-number encoding of the standalone second-field incrementer table. -/
def code : Nat := Encodable.encode program
/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]
/-- Count-preserving `Turing.TM0` execution for the machine decoded from `code`. -/
theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (record enter a b l (none::r))) (2*a+2*b+6)
      (toConfig (record done a (b+1) l r)) := by
  simpa only [decode_code] using actual_moves a b l r
end Second


namespace First
/-- Entry state: expects the head on the record's leading anchor blank and steps right. -/
abbrev enter : Nat := 0
/-- Rightward scan across the first unary field `1^a` up to the middle separator blank. -/
abbrev scanFirst : Nat := 1
/-- Step right past the newly written `1` that replaced the old middle separator. -/
abbrev cross : Nat := 2
/-- Test whether the second field is empty (`none`) or starts with `1` (`some true`). -/
abbrev inspect : Nat := 3
/-- Step right after replacing the first `1` of a nonempty second field with the new separator blank. -/
abbrev outAdvance : Nat := 4
/-- Rightward scan across the remaining `b - 1` ones of a nonempty second field. -/
abbrev outSecond : Nat := 5
/-- Reversal state entered after filling the old trailing delimiter with `1`. -/
abbrev turn : Nat := 6
/-- Leftward return scan across the shifted second field back to the middle separator. -/
abbrev backSecond : Nat := 7
/-- Leftward return scan across all `a + 1` ones of the incremented first field. -/
abbrev backFirst : Nat := 8
/-- Caller-owned exit state reached back at the leading anchor blank. -/
abbrev done : Nat := 9

/-- Ten-state finite transition table for incrementing the first unary field,
parameterized by `exitRow` at state `done` for table composition. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  [[(scanFirst,2),(enter,0),(enter,0)],
   [(cross,5),(enter,0),(scanFirst,2)],
   [(inspect,2),(inspect,2),(inspect,2)],
   [(backFirst,1),(enter,0),(outAdvance,3)],
   [(outSecond,2),(outSecond,2),(outSecond,2)],
   [(turn,5),(enter,0),(outSecond,2)],
   [(backSecond,1),(backSecond,1),(backSecond,1)],
   [(backFirst,1),(enter,0),(backSecond,1)],
   [(done,3),(enter,0),(backFirst,1)],exitRow]
/-- Standalone halting version of the first-field incrementer, instantiated
with `PNP.BinaryCounter.haltRow` at state `done`. -/
def program : Program := programWithExit PNP.BinaryCounter.haltRow
variable (exitRow : List BinaryMachine.Instruction)

private theorem finish (a : Nat) (l tail : List Symbol) :
    Executes (step (programWithExit exitRow))
      (leftAt backFirst l (List.replicate a true) tail) (a+1)
      (done,l,none,List.replicate a (some true)++tail) := by
  have h := left_scan (programWithExit exitRow) backFirst (List.replicate a true) l tail
    (by norm_num [programWithExit]) (by intro b hb; simp only [List.mem_replicate] at hb; rcases hb with ⟨_,rfl⟩; rfl)
  simp only [List.length_replicate,List.reverse_replicate,List.map_replicate] at h
  exact executes_trans h (Executes.next (show step (programWithExit exitRow)
    (backFirst,l,none,List.replicate a (some true)++tail)=
      some (done,l,none,List.replicate a (some true)++tail) from rfl) (Executes.refl _))

private theorem begins (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a b l (none::r)) (a+3)
      (cursor inspect (List.replicate (a+1) (some true)++none::l)
        (List.replicate b (some true)++none::none::r)) := by
  let tail := List.replicate b (some true)++none::none::r
  let left := List.replicate a (some true)++none::l
  have h0 : step (programWithExit exitRow) (record enter a b l (none::r))=
      some (cursor scanFirst (none::l) (List.replicate a (some true)++none::tail)) := by
    cases a <;> rfl
  have h1 := right_replicate (programWithExit exitRow) scanFirst (some true) a
    (none::l) (none::tail) (by norm_num [programWithExit]) rfl
  have h2 : step (programWithExit exitRow) (cursor scanFirst left (none::tail))=
      some (cross,left,some true,tail) := rfl
  have h3 : step (programWithExit exitRow) (cross,left,some true,tail)=
      some (cursor inspect (some true::left) tail) := by cases b <;> rfl
  have h := Executes.next h0 (executes_trans h1 (Executes.next h2 (Executes.next h3 (Executes.refl _))))
  simpa [left,tail,List.replicate_succ,Nat.add_assoc] using h

/-- Empty second fields (`b = 0`) need only fill the old middle separator and
repurpose the trailing delimiter as the new separator, consuming the reserved
blank in `none :: r` and returning in `2*a + 6` steps. -/
theorem increments_zero (a : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a 0 l (none::r)) (2*a+6)
      (record done (a+1) 0 l r) := by
  have hp := begins exitRow a 0 l r
  have hm : step (programWithExit exitRow)
      (cursor inspect (List.replicate (a+1) (some true)++none::l) (none::none::r))=
      some (leftAt backFirst l (List.replicate (a+1) true) (none::none::r)) := by
    simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate]
    rfl
  have h := executes_trans hp (Executes.next hm (finish exitRow (a+1) l (none::none::r)))
  convert h using 1
  · omega
  · simp [record]

/-- A nonempty second field (`b + 1`) shifts right by one cell: its leading `1`
becomes the new middle separator, the old final delimiter becomes its trailing
`1`, and the reserved blank in `none :: r` becomes the new final delimiter. All
travel and writes are charged in `2*a + 2*b + 10` transitions. -/
theorem increments_succ (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a (b+1) l (none::r))
      (2*a+2*b+10) (record done (a+1) (b+1) l r) := by
  let left := List.replicate (a+1) (some true)++none::l
  let tail := List.replicate b (some true)++none::none::r
  have h0 : step (programWithExit exitRow) (cursor inspect left (some true::tail))=
      some (outAdvance,left,none,tail) := rfl
  have h1 : step (programWithExit exitRow) (outAdvance,left,none,tail)=
      some (cursor outSecond (none::left) tail) := by cases b <;> rfl
  have h2 := right_replicate (programWithExit exitRow) outSecond (some true) b
    (none::left) (none::none::r) (by norm_num [programWithExit]) rfl
  have h3 : step (programWithExit exitRow)
      (cursor outSecond (List.replicate b (some true)++none::left) (none::none::r))=
      some (turn,List.replicate b (some true)++none::left,some true,none::r) := rfl
  have h4 : step (programWithExit exitRow)
      (turn,List.replicate b (some true)++none::left,some true,none::r)=
      some (leftAt backSecond left (List.replicate b true) (some true::none::r)) := by
    cases b <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate] <;> rfl
  have h5 := left_scan (programWithExit exitRow) backSecond (List.replicate b true)
    left (some true::none::r) (by norm_num [programWithExit])
    (by intro x hx; simp only [List.mem_replicate] at hx; rcases hx with ⟨_,rfl⟩; rfl)
  simp only [List.length_replicate,List.reverse_replicate,List.map_replicate] at h5
  have h6 : step (programWithExit exitRow)
      (backSecond,left,none,List.replicate b (some true)++some true::none::r)=
      some (leftAt backFirst l (List.replicate (a+1) true)
        (none::(List.replicate b (some true)++some true::none::r))) := by
    simp only [left,List.replicate_succ,List.cons_append,leftAt,List.map_replicate]
    rfl
  have hf := finish exitRow (a+1) l (none::(List.replicate b (some true)++some true::none::r))
  have hp := begins exitRow a (b+1) l r
  have h := executes_trans hp (Executes.next h0 (Executes.next h1
    (executes_trans h2 (Executes.next h3 (Executes.next h4 (executes_trans h5 (Executes.next h6 hf)))))))
  convert h using 1
  · omega
  · simp [record,List.replicate_succ',List.append_assoc]

/-- Exact physical transition count for incrementing the first field of `(a, b)`:
`2*a + 6` when `b = 0`, and `2*a + 2*b + 8` when `b > 0`. -/
def cost (a b : Nat) : Nat := 2*a + if b=0 then 6 else 2*b+8

/-- Increment the first field `(a, b) ↦ (a + 1, b)` in exactly `cost a b` steps,
consuming one reserved trailing blank from `none :: r` and returning to the
leading record anchor while preserving `l` and `r`. -/
theorem increments (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a b l (none::r))
      (cost a b) (record done (a+1) b l r) := by
  cases b with
  | zero => simpa [cost] using increments_zero exitRow a l r
  | succ b => simpa [cost,Nat.mul_add,Nat.add_assoc] using increments_succ exitRow a b l r

/-- The standalone `program` halts immediately once it reaches `record done a b l r`. -/
@[simp] theorem halts (a b : Nat) (l r : List Symbol) : step program (record done a b l r)=none := rfl

/-- Bounded evaluation of the standalone `program` with fuel `≥ cost a b`
terminates at `record done (a + 1) b l r` in exactly `cost a b` steps. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : cost a b≤fuel) :
    boundedRun program fuel (record enter a b l (none::r))=
      (record done (a+1) b l r,cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (increments PNP.BinaryCounter.haltRow a b l r)
    (halts _ _ _ _) fuel hf

/-- Exact transition count transferred to Mathlib's `Turing.TM0` model for `program`. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l (none::r)))
      (cost a b) (toConfig (record done (a+1) b l r)) :=
  executes_toTM0 program (increments PNP.BinaryCounter.haltRow a b l r)
/-- Coarse linear upper bound `cost a b ≤ 2*(a + b + 4)` matching `Second.linear_bound`. -/
theorem linear_bound (a b : Nat) : cost a b ≤ 2*(a+b+4) := by
  unfold cost
  split_ifs <;> omega

/-- Natural-number encoding of the standalone first-field incrementer table. -/
def code : Nat := Encodable.encode program
/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]
/-- Count-preserving `Turing.TM0` execution for the machine decoded from `code`. -/
theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (record enter a b l (none::r))) (cost a b)
      (toConfig (record done (a+1) b l r)) := by
  simpa only [decode_code] using actual_moves a b l r
end First
end PNP.BinaryUnaryIncrement
