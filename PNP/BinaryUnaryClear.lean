import PNP.BinaryUnaryRecord
import Mathlib.Tactic.Ring

/-! Concrete clearing routines for compact adjacent unary fields. Released
cells are recorded as blank capacity in the right frame; no allocation or
uncharged head movement is implicit. -/
namespace PNP.BinaryUnaryClear
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

def haltRow : List Instruction := [(0,0),(0,0),(0,0)]

namespace Second
abbrev enter : Nat := 0
abbrev scanFirst : Nat := 1
abbrev mark : Nat := 2
abbrev advance : Nat := 3
abbrev clear : Nat := 4
abbrev back : Nat := 5
abbrev returnFirst : Nat := 6
abbrev done : Nat := 7

def programWithExit (exitRow : List Instruction) : Program :=
  [[(scanFirst,2),(enter,0),(enter,0)],
   [(mark,2),(enter,0),(scanFirst,2)],
   [(clear,1),(enter,0),(advance,4)],
   [(mark,2),(mark,2),(mark,2)],
   [(returnFirst,1),(back,3),(enter,0)],
   [(clear,1),(clear,1),(clear,1)],
   [(done,3),(enter,0),(returnFirst,1)],
   exitRow]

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

/-- Clear the second field, preserving the first, returning to the anchor,
and releasing exactly b cells after the compact record. -/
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

@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (record done a 0 l (List.replicate b none++r))=none := rfl

theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : 2*a+4*b+5≤fuel) :
    boundedRun program fuel (record enter a b l r)=
      (record done a 0 l (List.replicate b none++r),2*a+4*b+5) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (clears haltRow a b l r) (final_halts a b l r) fuel hf

theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l r))
      (2*a+4*b+5) (toConfig (record done a 0 l (List.replicate b none++r))) :=
  executes_toTM0 program (clears haltRow a b l r)

/-- A linear bound on the exact proved physical transition count. -/
theorem linear_bound (a b : Nat) : 2*a+4*b+5 ≤ 4*(a+b+2) := by omega

def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (record enter a b l r))
      (2*a+4*b+5) (toConfig (record done a 0 l (List.replicate b none++r))) := by
  simpa using actual_moves a b l r

end Second

namespace First
abbrev enter : Nat := 0
abbrev look : Nat := 1
abbrev scanFirst : Nat := 2
abbrev eraseFirst : Nat := 3
abbrev toSeparator : Nat := 4
abbrev toSecond : Nat := 5
abbrev checkSecond : Nat := 6
abbrev emptyBack : Nat := 7
abbrev newSeparator : Nat := 8
abbrev fill : Nat := 9
abbrev advanceSecond : Nat := 10
abbrev scanSecond : Nat := 11
abbrev eraseLast : Nat := 12
abbrev returnFirst : Nat := 13
abbrev finish : Nat := 14
abbrev toReturnSecond : Nat := 15
abbrev returnSecond : Nat := 16
abbrev done : Nat := 17

/-- Each positive iteration removes the last first-field one and shifts the
second unary field one cell left. No exterior cell is inspected or overwritten. -/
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

/-- One full positive iteration is a physical first-field decrement. The
second field is preserved, its delimiters move left, and one blank is released. -/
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

/-- Exact sum of all positive physical iterations plus the empty-field exit. -/
def cost (a b : Nat) : Nat := a*(a+1)+a*(if b=0 then 8 else 2*b+12)+3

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

@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (record done 0 b l (List.replicate a none++r))=none := rfl

theorem exact_runtime (a b fuel : Nat) (l r : List Symbol) (hf : cost a b≤fuel) :
    boundedRun program fuel (record enter a b l r)=
      (record done 0 b l (List.replicate a none++r),cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (clears haltRow a b l r) (final_halts a b l r) fuel hf

theorem actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program)) (toConfig (record enter a b l r))
      (cost a b) (toConfig (record done 0 b l (List.replicate a none++r))) :=
  executes_toTM0 program (clears haltRow a b l r)

/-- A uniform quadratic bound follows from the exact physical loop count. -/
theorem quadratic_bound (a b : Nat) : cost a b ≤ 4*(a+b+3)^2 := by
  have hh : (if b=0 then 8 else 2*b+12) ≤ 2*b+12 := by split_ifs <;> omega
  calc
    cost a b ≤ a*(a+1)+a*(2*b+12)+3 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left a hh) _) _
    _ ≤ a*(a+1)+a*(2*b+12)+3+(3*a*a+6*a*b+4*b*b+11*a+24*b+33) := Nat.le_add_right _ _
    _ = 4*(a+b+3)^2 := by ring

def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (a b : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (decodeProgram code))) (toConfig (record enter a b l r))
      (cost a b) (toConfig (record done 0 b l (List.replicate a none++r))) := by
  simpa using actual_moves a b l r

end First
end PNP.BinaryUnaryClear
