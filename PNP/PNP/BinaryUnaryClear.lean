import PNP.BinaryUnaryRecord
import Mathlib.Tactic.Ring

/-!
Concrete clearing subroutines for compact adjacent two-field unary records.

A two-field unary record has the layout `B 1^a B 1^b B`, with the head anchored
on the leftmost blank delimiter `B`. This module implements two fixed finite-table
subroutines:
- `Second`: clears the second field (`1^b`) in `2*a + 4*b + 5` steps while
  preserving `1^a`, releasing `b` blank cells immediately after the record.
- `First`: clears the first field (`1^a`) in `cost a b` steps by repeatedly
  erasing the rightmost `1` of the first field and shifting the second field
  one cell left, preserving `1^b` and releasing `a` blank cells after the record.

No exterior tape cells are inspected or overwritten, and no allocation or
uncharged head movement is implicit.
-/
namespace PNP.BinaryUnaryClear
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

/-- Standard three-symbol halting row (opcode `0` on blank, `false`, and `true`). -/
def haltRow : List Instruction := [(0,0),(0,0),(0,0)]

namespace Second
/-- Entry state: head sits on the left anchor blank of `record`. -/
abbrev enter : Nat := 0
/-- Rightward scan across the preserved first unary field (`1^a`). -/
abbrev scanFirst : Nat := 1
/-- Rightward pass across the second field, marking each `true` with `false`. -/
abbrev mark : Nat := 2
/-- Unconditional right step after writing a `false` marker in the second field. -/
abbrev advance : Nat := 3
/-- Leftward pass across marked second-field cells, erasing each `false` to blank. -/
abbrev clear : Nat := 4
/-- Unconditional left step after erasing a marker to blank. -/
abbrev back : Nat := 5
/-- Leftward return across the preserved first field back to the anchor blank. -/
abbrev returnFirst : Nat := 6
/-- Caller-owned exit state reached with the head restored to the left anchor. -/
abbrev done : Nat := 7

/-- Eight-row finite table clearing the second unary field of a two-field record.
Each row is ordered by `(none, some false, some true)`; `exitRow` is installed at
state `done` and is not executed by `clears`. -/
def programWithExit (exitRow : List Instruction) : Program :=
  [[(scanFirst,2),(enter,0),(enter,0)],
   [(mark,2),(enter,0),(scanFirst,2)],
   [(clear,1),(enter,0),(advance,4)],
   [(mark,2),(mark,2),(mark,2)],
   [(returnFirst,1),(back,3),(enter,0)],
   [(clear,1),(clear,1),(clear,1)],
   [(done,3),(enter,0),(returnFirst,1)],
   exitRow]

/-- Standalone second-field clearing program with `haltRow` at state `done`. -/
def program : Program := programWithExit haltRow
variable (exitRow : List Instruction)

private theorem mark_scan (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (cursor mark l (List.replicate n (some true)++none::r)) (2*n)
      (mark,List.replicate n (some false)++l,none,r) := by
  induction n generalizing l with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hw : step (programWithExit exitRow)
        (cursor mark l (some true::(List.replicate n (some true)++none::r))) =
        some (cursor advance l (some false::(List.replicate n (some true)++none::r))) := rfl
    have hm : step (programWithExit exitRow)
        (cursor advance l (some false::(List.replicate n (some true)++none::r))) =
        some (cursor mark (some false::l) (List.replicate n (some true)++none::r)) := by
      cases n <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (some false::l)))
    have he : List.replicate n (some false)++(some false::l)=
        List.replicate (n+1) (some false)++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1
    simp only [List.replicate_succ,List.cons_append]

private theorem erase_scan (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (leftAt clear l (List.replicate n false) r) (2*n)
      (clear,l,none,List.replicate n none++r) := by
  induction n generalizing r with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hw : step (programWithExit exitRow)
        (leftAt clear l (List.replicate (n+1) false) r)=
        some (back,List.replicate n (some false)++none::l,none,r) := by
      simp only [List.replicate_succ,leftAt,List.map_replicate]
      rfl
    have hm : step (programWithExit exitRow)
        (back,List.replicate n (some false)++none::l,none,r)=
        some (leftAt clear l (List.replicate n false) (none::r)) := by
      cases n <;> simp only [List.replicate_succ,leftAt,List.map_replicate] <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (none::r)))
    have he : List.replicate n none++(none::r)=List.replicate (n+1) none++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

/-- Clear the second field (`b` ones) in exactly `2*a + 4*b + 5` steps,
preserving the first field (`a` ones) and exterior frames `l`, `r`, returning
to the left anchor, and releasing `b` blank cells after the compact record. -/
theorem clears (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a b l r) (2*a+4*b+5)
      (record done a 0 l (List.replicate b none++r)) := by
  let left := List.replicate a (some true)++none::l
  let tail := List.replicate b none++none::r
  have hcrossBack : step (programWithExit exitRow) (clear,left,none,tail)=
      some (leftAt returnFirst l (List.replicate a true) (none::tail)) := by
    cases a <;> simp only [left,List.replicate_succ,leftAt,List.map_replicate] <;> rfl
  -- The return scan includes the preserved separator immediately to its right.
  have hreturn' := left_scan (programWithExit exitRow) returnFirst (List.replicate a true) l (none::tail)
    (by norm_num [programWithExit]) (by
      intro x hx
      have h := (List.mem_replicate.mp hx).2
      subst x
      rfl)
  have hexit' : step (programWithExit exitRow)
      (returnFirst,l,none,(List.replicate a true).reverse.map some++none::tail)=
      some (done,l,none,(List.replicate a true).reverse.map some++none::tail) := rfl
  have hr := Executes.next hcrossBack (executes_trans hreturn' (Executes.next hexit' (Executes.refl _)))
  have hblank : step (programWithExit exitRow)
      (mark,List.replicate b (some false)++none::left,none,r)=
      some (leftAt clear left (List.replicate b false) (none::r)) := by
    cases b <;> simp only [List.replicate_succ,leftAt,List.map_replicate] <;> rfl
  have hs := executes_trans (mark_scan exitRow b (none::left) r)
    (Executes.next hblank (executes_trans (erase_scan exitRow b left (none::r)) hr))
  have hc : step (programWithExit exitRow)
      (cursor scanFirst left (none::(List.replicate b (some true)++none::r)))=
      some (cursor mark (none::left) (List.replicate b (some true)++none::r)) := by
    cases b <;> rfl
  have hfirst := right_replicate (programWithExit exitRow) scanFirst (some true) a (none::l)
    (none::(List.replicate b (some true)++none::r)) (by norm_num [programWithExit]) rfl
  have he : step (programWithExit exitRow) (record enter a b l r)=
      some (cursor scanFirst (none::l) (List.replicate a (some true)++none::(List.replicate b (some true)++none::r))) := by
    cases a <;> rfl
  have h := Executes.next he (executes_trans hfirst (Executes.next hc hs))
  convert h using 1
  · simp only [List.length_replicate]
    omega
  · have he : ∀ n, none::(List.replicate n (none : Symbol)++r)=List.replicate n none++none::r := by
      intro n
      induction n with
      | zero => rfl
      | succ b ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (none::·) ih
    simp [record,tail,he]

/-- The standalone second-field clearer halts upon reaching state `done`. -/
@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (record done a 0 l (List.replicate b none++r))=none := rfl

/-- Exact `boundedRun` configuration and transition count `2*a + 4*b + 5` for
the standalone second-field clearer whenever sufficient `fuel` is supplied. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : 2*a+4*b+5≤fuel) :
    boundedRun program fuel (record enter a b l r)=
      (record done a 0 l (List.replicate b none++r),2*a+4*b+5) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (clears haltRow a b l r) (final_halts a b l r) fuel hf

/-- Count-preserving transport of `Second.clears` to Mathlib's `TM0` step relation. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l r))
      (2*a+4*b+5) (toConfig (record done a 0 l (List.replicate b none++r))) :=
  executes_toTM0 program (clears haltRow a b l r)

/-- Linear upper bound on the exact physical transition count `2*a + 4*b + 5`. -/
theorem linear_bound (a b : Nat) : 2*a+4*b+5 ≤ 4*(a+b+2) := by omega

/-- Natural-number code of `Second.program` in the `BinaryMachine` enumeration. -/
def code : Nat := Encodable.encode program

/-- Decoding `Second.code` recovers `Second.program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Exact Mathlib `TM0` execution theorem for the decoded program `decodeProgram code`. -/
theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (record enter a b l r))
      (2*a+4*b+5) (toConfig (record done a 0 l (List.replicate b none++r))) := by
  simpa using actual_moves a b l r

end Second

namespace First
/-- Entry state: head sits on the left anchor blank of `record`. -/
abbrev enter : Nat := 0
/-- Inspect the first cell of the first field to branch between empty exit and decrement. -/
abbrev look : Nat := 1
/-- Scan rightward to the right end of the nonempty first field. -/
abbrev scanFirst : Nat := 2
/-- Erase the rightmost `true` of the first field to blank. -/
abbrev eraseFirst : Nat := 3
/-- Step rightward from the newly erased cell onto the old middle separator. -/
abbrev toSeparator : Nat := 4
/-- Step rightward past the old middle separator onto the first cell of the second field. -/
abbrev toSecond : Nat := 5
/-- Test whether the second field is empty (`none`) or nonempty (`some true`). -/
abbrev checkSecond : Nat := 6
/-- Step left from an empty second field back onto the old separator. -/
abbrev emptyBack : Nat := 7
/-- Step left onto the newly created separator position when the second field is empty. -/
abbrev newSeparator : Nat := 8
/-- Write `true` into the old middle separator to extend the shifted second field leftward. -/
abbrev fill : Nat := 9
/-- Step rightward onto the original second field after filling the old separator. -/
abbrev advanceSecond : Nat := 10
/-- Scan rightward to the end of the second field so its rightmost `true` can be erased. -/
abbrev scanSecond : Nat := 11
/-- Erase the rightmost `true` of the second field, completing the 1-cell left shift. -/
abbrev eraseLast : Nat := 12
/-- Scan leftward across the remaining first field back to the anchor blank. -/
abbrev returnFirst : Nat := 13
/-- Blank-preserving transfer to `done` once the first field is empty. -/
abbrev finish : Nat := 14
/-- Step leftward from the erased tail of the second field to begin returning across it. -/
abbrev toReturnSecond : Nat := 15
/-- Scan leftward across the shifted second field back to the middle separator. -/
abbrev returnSecond : Nat := 16
/-- Caller-owned exit state reached once the first field is empty. -/
abbrev done : Nat := 17

/-- Eighteen-row finite table clearing the first unary field of a two-field record.
Each positive iteration erases the rightmost `true` of the first field and shifts
the second unary field one cell left. No exterior cell is inspected or overwritten. -/
def programWithExit (exitRow : List Instruction) : Program :=
  [[(look,2),(enter,0),(enter,0)],
   [(finish,1),(enter,0),(scanFirst,2)],
   [(eraseFirst,1),(enter,0),(scanFirst,2)],
   [(enter,0),(enter,0),(toSeparator,3)],
   [(toSecond,2),(toSecond,2),(toSecond,2)],
   [(checkSecond,2),(checkSecond,2),(checkSecond,2)],
   [(emptyBack,1),(enter,0),(fill,1)],
   [(newSeparator,1),(enter,0),(enter,0)],
   [(returnFirst,1),(enter,0),(enter,0)],
   [(advanceSecond,5),(enter,0),(enter,0)],
   [(scanSecond,2),(scanSecond,2),(scanSecond,2)],
   [(eraseLast,1),(enter,0),(scanSecond,2)],
   [(enter,0),(enter,0),(toReturnSecond,3)],
   [(enter,3),(enter,0),(returnFirst,1)],
   [(done,3),(enter,0),(enter,0)],
   [(returnSecond,1),(returnSecond,1),(returnSecond,1)],
   [(returnFirst,1),(enter,0),(returnSecond,1)],
   exitRow]

/-- Standalone first-field clearing program with `haltRow` at state `done`. -/
def program : Program := programWithExit haltRow
variable (exitRow : List Instruction)

private theorem return_scan (a : Nat) (l tail : List Symbol) :
    Executes (step (programWithExit exitRow))
      (leftAt returnFirst l (List.replicate a true) tail) (a+1)
      (enter,l,none,List.replicate a (some true)++tail) := by
  have h := left_scan (programWithExit exitRow) returnFirst (List.replicate a true) l tail
    (by norm_num [programWithExit]) (by
      intro x hx
      have h := (List.mem_replicate.mp hx).2
      subst x
      rfl)
  have he : step (programWithExit exitRow)
      (returnFirst,l,none,(List.replicate a true).reverse.map some++tail)=
      some (enter,l,none,(List.replicate a true).reverse.map some++tail) := rfl
  simpa using executes_trans h (Executes.next he (Executes.refl _))

private theorem empty_shift (a : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (toSeparator,List.replicate a (some true)++none::l,none,none::none::r) (a+6)
      (record enter a 0 l (none::r)) := by
  let left := List.replicate a (some true)++none::l
  have h₁ : step (programWithExit exitRow) (toSeparator,left,none,none::none::r)=
      some (toSecond,none::left,none,none::r) := rfl
  have h₂ : step (programWithExit exitRow) (toSecond,none::left,none,none::r)=
      some (checkSecond,none::none::left,none,r) := rfl
  have h₃ : step (programWithExit exitRow) (checkSecond,none::none::left,none,r)=
      some (emptyBack,none::left,none,none::r) := rfl
  have h₄ : step (programWithExit exitRow) (emptyBack,none::left,none,none::r)=
      some (newSeparator,left,none,none::none::r) := rfl
  have h₅ : step (programWithExit exitRow) (newSeparator,left,none,none::none::r)=
      some (leftAt returnFirst l (List.replicate a true) (none::none::none::r)) := by
    cases a <;> simp only [left,List.replicate_succ,leftAt,List.map_replicate] <;> rfl
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.next h₄
    (Executes.next h₅ (return_scan exitRow a l (none::none::none::r))))))
  simpa [record] using h

private theorem positive_shift (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (toSeparator,List.replicate a (some true)++none::l,none,
        none::(List.replicate (b+1) (some true)++none::r)) (a+2*(b+1)+10)
      (record enter a (b+1) l (none::r)) := by
  let left := List.replicate a (some true)++none::l
  let tail := none::(List.replicate (b+1) (some true)++none::none::r)
  have hreturn := return_scan exitRow a l tail
  have hcross : step (programWithExit exitRow)
      (returnSecond,left,none,List.replicate (b+1) (some true)++none::none::r)=
      some (leftAt returnFirst l (List.replicate a true) tail) := by
    cases a <;> simp only [left,List.replicate_succ,leftAt,List.map_replicate,tail] <;> rfl
  have hsback := left_scan (programWithExit exitRow) returnSecond (List.replicate (b+1) true)
    left (none::none::r) (by norm_num [programWithExit]) (by
      intro x hx
      have h := (List.mem_replicate.mp hx).2
      subst x
      rfl)
  simp only [List.reverse_replicate,List.map_replicate] at hsback
  have hback := executes_trans hsback (Executes.next hcross hreturn)
  have hlastBack : step (programWithExit exitRow)
      (toReturnSecond,List.replicate (b+1) (some true)++none::left,none,none::r)=
      some (leftAt returnSecond left (List.replicate (b+1) true) (none::none::r)) := by
    simp only [List.replicate_succ,leftAt,List.map_replicate]
    rfl
  have herase : step (programWithExit exitRow)
      (eraseLast,List.replicate (b+1) (some true)++none::left,some true,none::r)=
      some (toReturnSecond,List.replicate (b+1) (some true)++none::left,none,none::r) := rfl
  have hturn : step (programWithExit exitRow)
      (scanSecond,List.replicate (b+1) (some true)++some true::none::left,none,r)=
      some (eraseLast,List.replicate (b+1) (some true)++none::left,some true,none::r) := by
    have he : List.replicate (b+1) (some true)++some true::none::left=
        some true::(List.replicate (b+1) (some true)++none::left) := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
        congrArg (·++(none::left))
          ((List.replicate_succ' (n:=b+1) (a:=some true)).symm.trans List.replicate_succ)
    rw [he]
    rfl
  have hscan := right_replicate (programWithExit exitRow) scanSecond (some true) (b+1)
    (some true::none::left) (none::r) (by norm_num [programWithExit]) rfl
  have hend := executes_trans hscan (Executes.next hturn (Executes.next herase (Executes.next hlastBack hback)))
  have h₁ : step (programWithExit exitRow)
      (toSeparator,left,none,none::(List.replicate (b+1) (some true)++none::r))=
      some (toSecond,none::left,none,List.replicate (b+1) (some true)++none::r) := rfl
  have h₂ : step (programWithExit exitRow)
      (toSecond,none::left,none,List.replicate (b+1) (some true)++none::r)=
      some (checkSecond,none::none::left,some true,List.replicate b (some true)++none::r) := rfl
  have h₃ : step (programWithExit exitRow)
      (checkSecond,none::none::left,some true,List.replicate b (some true)++none::r)=
      some (fill,none::left,none,List.replicate (b+1) (some true)++none::r) := rfl
  have h₄ : step (programWithExit exitRow)
      (fill,none::left,none,List.replicate (b+1) (some true)++none::r)=
      some (advanceSecond,none::left,some true,List.replicate (b+1) (some true)++none::r) := rfl
  have h₅ : step (programWithExit exitRow)
      (advanceSecond,none::left,some true,List.replicate (b+1) (some true)++none::r)=
      some (cursor scanSecond (some true::none::left) (List.replicate (b+1) (some true)++none::r)) := rfl
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.next h₄ (Executes.next h₅ hend))))
  convert h using 1
  · simp only [List.length_replicate]
    omega
  · rfl

/-- One full positive iteration decrements the first field from `a + 1` to `a`,
shifts the second field (`b` ones) and its delimiters one cell left, restores the
head to `enter`, and releases one blank cell onto the right frame. -/
theorem decrement (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter (a+1) b l r)
      (2*a+if b=0 then 10 else 2*b+14)
      (record enter a b l (none::r)) := by
  let tail := none::(List.replicate b (some true)++none::r)
  have herase : step (programWithExit exitRow)
      (eraseFirst,List.replicate a (some true)++none::l,some true,tail)=
      some (toSeparator,List.replicate a (some true)++none::l,none,tail) := rfl
  have hturn : step (programWithExit exitRow)
      (cursor scanFirst (List.replicate a (some true)++some true::none::l) tail)=
      some (eraseFirst,List.replicate a (some true)++none::l,some true,tail) := by
    have he : List.replicate a (some true)++some true::none::l=
        some true::(List.replicate a (some true)++none::l) := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using congrArg (·++(none::l))
        ((List.replicate_succ' (n:=a) (a:=some true)).symm.trans List.replicate_succ)
    rw [he]
    rfl
  have hscan := right_replicate (programWithExit exitRow) scanFirst (some true) a
    (some true::none::l) tail (by norm_num [programWithExit]) rfl
  have hlook : step (programWithExit exitRow)
      (look,none::l,some true,List.replicate a (some true)++tail)=
      some (cursor scanFirst (some true::none::l) (List.replicate a (some true)++tail)) := by
    cases a <;> rfl
  have henter : step (programWithExit exitRow) (record enter (a+1) b l r)=
      some (look,none::l,some true,List.replicate a (some true)++tail) := rfl
  cases b with
  | zero =>
    have h := Executes.next henter (Executes.next hlook (executes_trans hscan
      (Executes.next hturn (Executes.next herase (empty_shift exitRow a l r)))))
    convert h using 1
    simp only [reduceIte]
    omega
  | succ b =>
    have h := Executes.next henter (Executes.next hlook (executes_trans hscan
      (Executes.next hturn (Executes.next herase (positive_shift exitRow a b l r)))))
    convert h using 1
    simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,reduceIte]
    omega

/-- Exact physical transition count for `First.clears`: the sum of all `a`
positive decrement-and-shift iterations plus the 3-step empty-field exit. -/
def cost (a b : Nat) : Nat := a*(a+1)+a*(if b=0 then 8 else 2*b+12)+3

/-- Clear the first field (`a` ones) in exactly `cost a b` steps, preserving the
second field (`b` ones) and exterior frames `l`, `r`, and releasing `a` blank
cells immediately after the compact record. -/
theorem clears (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record enter a b l r) (cost a b)
      (record done 0 b l (List.replicate a none++r)) := by
  induction a generalizing r with
  | zero =>
    have h₁ : step (programWithExit exitRow) (record enter 0 b l r)=
        some (look,none::l,none,List.replicate b (some true)++none::r) := rfl
    have h₂ : step (programWithExit exitRow)
        (look,none::l,none,List.replicate b (some true)++none::r)=
        some (finish,l,none,none::(List.replicate b (some true)++none::r)) := rfl
    have h₃ : step (programWithExit exitRow)
        (finish,l,none,none::(List.replicate b (some true)++none::r))=
        some (record done 0 b l r) := rfl
    simpa [cost] using Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.refl _)))
  | succ a ih =>
    have h := executes_trans (decrement exitRow a b l r) (ih (none::r))
    have he : List.replicate a (none : Symbol)++none::r=List.replicate (a+1) none++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1
    dsimp [cost]
    split_ifs <;> ring

/-- The standalone first-field clearer halts upon reaching state `done`. -/
@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (record done 0 b l (List.replicate a none++r))=none := rfl

/-- Exact `boundedRun` configuration and transition count `cost a b` for the
standalone first-field clearer whenever `cost a b ≤ fuel`. -/
theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : cost a b≤fuel) :
    boundedRun program fuel (record enter a b l r)=
      (record done 0 b l (List.replicate a none++r),cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (clears haltRow a b l r) (final_halts a b l r) fuel hf

/-- Count-preserving transport of `First.clears` to Mathlib's `TM0` step relation. -/
theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l r))
      (cost a b) (toConfig (record done 0 b l (List.replicate a none++r))) :=
  executes_toTM0 program (clears haltRow a b l r)

/-- Uniform quadratic upper bound on `First.cost a b`. -/
theorem quadratic_bound (a b : Nat) : cost a b ≤ 4*(a+b+3)^2 := by
  have hh : (if b=0 then 8 else 2*b+12) ≤ 2*b+12 := by split_ifs <;> omega
  calc
    cost a b ≤ a*(a+1)+a*(2*b+12)+3 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left a hh) _) _
    _ ≤ a*(a+1)+a*(2*b+12)+3+(3*a*a+6*a*b+4*b*b+11*a+24*b+33) := Nat.le_add_right _ _
    _ = 4*(a+b+3)^2 := by ring

/-- Natural-number code of `First.program` in the `BinaryMachine` enumeration. -/
def code : Nat := Encodable.encode program

/-- Decoding `First.code` recovers `First.program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- Exact Mathlib `TM0` execution theorem for the decoded program `decodeProgram code`. -/
theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (record enter a b l r))
      (cost a b) (toConfig (record done 0 b l (List.replicate a none++r))) := by
  simpa using actual_moves a b l r

end First
end PNP.BinaryUnaryClear
