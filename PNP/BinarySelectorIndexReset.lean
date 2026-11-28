import PNP.BinaryUnaryClear
import PNP.BinaryUnaryIncrement
import PNP.BinaryTableAssembly
import Mathlib.Tactic.Linarith

/-! Physical reset of the selector's unary index to a symbol tag below three.
Each target tag selects one concrete 39-row table. Clearing and up to two
increments execute as ordinary tape subroutines with charged continuations.
The selected row is preserved; its capacity parameter is adjusted explicitly. -/
namespace PNP.BinarySelectorIndexReset
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (relocate shiftConfig)
open PNP.BinaryTableAssembly (source assemble executes_assembled)
set_option maxHeartbeats 4000000

abbrev enter : Nat := 0
abbrev done : Nat := 38

def transfer (q : Nat) : List BinaryMachine.Instruction := [(q,3)]
def clearCore : Program := (PNP.BinaryUnaryClear.First.programWithExit []).take 17
def incCore : Program := (PNP.BinaryUnaryIncrement.First.programWithExit []).take 9

def clearBlock (a : Nat) : Program := relocate 0 clearCore++[transfer (if a=0 then done else 18)]
def incBlock (a : Nat) : Program := relocate 18 incCore++[transfer (if a=1 then done else 28)]
def incAgain : Program := relocate 28 incCore++[transfer done]

def programWithExit (a : Nat) (exitRow : List BinaryMachine.Instruction) : Program :=
  clearBlock a++incBlock a++incAgain++[exitRow]

def program (a : Nat) : Program := programWithExit a PNP.BinaryCounter.haltRow

@[simp] theorem program_length (a : Nat) (exitRow : List BinaryMachine.Instruction) :
    (programWithExit a exitRow).length=39 := rfl

private theorem clear_source : source clearCore 1=PNP.BinaryUnaryClear.First.programWithExit [] := rfl
private theorem inc_source : source incCore 1=PNP.BinaryUnaryIncrement.First.programWithExit [] := rfl

private theorem jump (a : Nat) (exitRow : List BinaryMachine.Instruction) (q target x y : Nat)
    (l r : List Symbol) (hl : lookup (programWithExit a exitRow) q none=some (target,3))
    (ht : target<39) :
    step (programWithExit a exitRow) (record q x y l r)=some (record target x y l r) := by
  simp [step,record,hl,ht,action,write]

private theorem clear_runs (a : Nat) (exitRow : List BinaryMachine.Instruction) (I r : Nat)
    (l R : List Symbol) :
    Executes (step (programWithExit a exitRow)) (record 0 I r l R)
      (PNP.BinaryUnaryClear.First.cost I r+1)
      (record (if a=0 then done else 18) 0 r l (List.replicate I none++R)) := by
  have h := executes_assembled [] clearCore [transfer (if a=0 then done else 18)]
    (incBlock a++incAgain++[exitRow])
    (by simpa only [show [transfer (if a=0 then done else 18)].length=1 from rfl,clear_source]
      using PNP.BinaryUnaryClear.First.clears [] I r l R)
  have hp : assemble [] clearCore [transfer (if a=0 then done else 18)]
      (incBlock a++incAgain++[exitRow])=programWithExit a exitRow := rfl
  rw [hp] at h
  have ht := jump a exitRow 17 (if a=0 then done else 18) 0 r l (List.replicate I none++R)
    (by rfl) (by split_ifs <;> decide)
  have h' := executes_trans h (Executes.next ht (Executes.refl _))
  simpa only [shiftConfig,List.length_nil,Nat.zero_add,record,PNP.BinaryUnaryClear.First.enter,
    PNP.BinaryUnaryClear.First.done] using h'

private theorem inc_runs (a : Nat) (exitRow : List BinaryMachine.Instruction) (i r : Nat)
    (l R : List Symbol) :
    Executes (step (programWithExit a exitRow)) (record 18 i r l (none::R))
      (PNP.BinaryUnaryIncrement.First.cost i r+1)
      (record (if a=1 then done else 28) (i+1) r l R) := by
  have h := executes_assembled (clearBlock a) incCore [transfer (if a=1 then done else 28)]
    (incAgain++[exitRow])
    (by simpa only [show [transfer (if a=1 then done else 28)].length=1 from rfl,inc_source]
      using PNP.BinaryUnaryIncrement.First.increments [] i r l R)
  have hp : assemble (clearBlock a) incCore [transfer (if a=1 then done else 28)]
      (incAgain++[exitRow])=programWithExit a exitRow := rfl
  rw [hp] at h
  have ht := jump a exitRow 27 (if a=1 then done else 28) (i+1) r l R
    (by rfl) (by split_ifs <;> decide)
  have h' := executes_trans h (Executes.next ht (Executes.refl _))
  simpa only [show (clearBlock a).length=18 from rfl,shiftConfig,record,
    PNP.BinaryUnaryIncrement.First.enter,PNP.BinaryUnaryIncrement.First.done,Nat.reduceAdd] using h'

private theorem inc_again_runs (a : Nat) (exitRow : List BinaryMachine.Instruction) (i r : Nat)
    (l R : List Symbol) :
    Executes (step (programWithExit a exitRow)) (record 28 i r l (none::R))
      (PNP.BinaryUnaryIncrement.First.cost i r+1) (record done (i+1) r l R) := by
  have h := executes_assembled (clearBlock a++incBlock a) incCore [transfer done] [exitRow]
    (by simpa only [show [transfer done].length=1 from rfl,inc_source]
      using PNP.BinaryUnaryIncrement.First.increments [] i r l R)
  have hp : assemble (clearBlock a++incBlock a) incCore [transfer done] [exitRow]=
      programWithExit a exitRow := rfl
  rw [hp] at h
  have ht := jump a exitRow 37 done (i+1) r l R (by rfl) (by decide)
  have h' := executes_trans h (Executes.next ht (Executes.refl _))
  simpa only [show (clearBlock a++incBlock a).length=28 from rfl,shiftConfig,record,
    PNP.BinaryUnaryIncrement.First.enter,PNP.BinaryUnaryIncrement.First.done,Nat.reduceAdd] using h'

/-- Every continuation write is included in this exact physical count. -/
def cost (a I r : Nat) : Nat := PNP.BinaryUnaryClear.First.cost I r+1+
  if a=0 then 0 else PNP.BinaryUnaryIncrement.First.cost 0 r+1+
    if a=1 then 0 else PNP.BinaryUnaryIncrement.First.cost 1 r+1

/-- Minimal reserve contract: released index cells may supply the increments.
No new cell is allocated; the selected second field remains unchanged. -/
theorem resets_record (a I r M : Nat) (exitRow : List BinaryMachine.Instruction)
    (l R : List Symbol) (ha : a≤2) (hcap : a≤M+I) :
    Executes (step (programWithExit a exitRow)) (record enter I r l (List.replicate M none++R))
      (cost a I r) (record done a r l (List.replicate (M+I-a) none++R)) := by
  have hc := clear_runs a exitRow I r l (List.replicate M none++R)
  have hcombine : List.replicate I (none : Symbol)++(List.replicate M none++R)=
      List.replicate (M+I) none++R := by
    rw [←List.append_assoc,←List.replicate_add,Nat.add_comm I M]
  rw [hcombine] at hc
  rcases a with _|a
  · simpa [cost] using hc
  rcases a with _|a
  · have hs : List.replicate (M+I) (none : Symbol)++R=
        none::(List.replicate (M+I-1) none++R) := by
      rw [show M+I=(M+I-1)+1 by omega,List.replicate_succ,List.cons_append]
      simp only [Nat.add_sub_cancel]
    rw [hs] at hc
    have hi := inc_runs 1 exitRow 0 r l (List.replicate (M+I-1) none++R)
    have h := executes_trans hc hi
    simpa [cost,Nat.add_assoc] using h
  · have he : a=0 := by omega
    subst a
    have hs : List.replicate (M+I) (none : Symbol)++R=
        none::none::(List.replicate (M+I-2) none++R) := by
      rw [show M+I=(M+I-2)+2 by omega]
      simp [List.replicate_succ]
    rw [hs] at hc
    have hi := inc_runs 2 exitRow 0 r l (none::(List.replicate (M+I-2) none++R))
    have hj := inc_again_runs 2 exitRow 1 r l (List.replicate (M+I-2) none++R)
    have h := executes_trans hc (executes_trans hi hj)
    simpa [cost,Nat.add_assoc] using h

/-- Prepared selector region, retaining its two additional scratch delimiters. -/
def prepared (q I r C : Nat) (l R : List Symbol) : Config :=
  record q I r l (none::none::(List.replicate (C-r) none++R))

/-- Reset the index in a selector result. Capacity changes with its physical
width: the next selector must use C+I-a, not the previous capacity C. -/
theorem resets_prepared (a I r C : Nat) (exitRow : List BinaryMachine.Instruction)
    (l R : List Symbol) (ha : a≤2) (hr : r≤C) (hcap : r+a≤C+I) :
    Executes (step (programWithExit a exitRow)) (prepared enter I r C l R)
      (cost a I r) (prepared done a r (C+I-a) l R) := by
  have h := resets_record a I r (C-r+2) exitRow l R ha (by omega)
  have hi : List.replicate (C-r+2) (none : Symbol)++R=
      none::none::(List.replicate (C-r) none++R) := by simp [List.replicate_succ]
  have ho : List.replicate (C-r+2+I-a) (none : Symbol)++R=
      none::none::(List.replicate (C+I-a-r) none++R) := by
    rw [show C-r+2+I-a=(C+I-a-r)+2 by omega]
    simp [List.replicate_succ]
  simpa only [hi,ho,prepared] using h

/-- Actual successful outer selection supplies sufficient capacity for every
symbol tag, even when the old index is empty and the new tag is two. -/
theorem adjusted_capacity (e C I r a : Nat) (hC : 2*e≤C) (hr : r<e) (ha : a≤2) :
    2*r≤C+I-a ∧ r+a≤C+I ∧ r≤C := by omega

theorem resets_after_selection (e C I r a : Nat) (exitRow : List BinaryMachine.Instruction)
    (l R : List Symbol) (hC : 2*e≤C) (hr : r<e) (ha : a≤2) :
    Executes (step (programWithExit a exitRow)) (prepared enter I r C l R)
      (cost a I r) (prepared done a r (C+I-a) l R) ∧ 2*r≤C+I-a := by
  obtain ⟨hnew,hspace,hrC⟩ := adjusted_capacity e C I r a hC hr ha
  exact ⟨resets_prepared a I r C exitRow l R ha hrC hspace,hnew⟩

/-- Coarse physical bound, uniform over all three symbol tags. -/
theorem quadratic_bound (a I r : Nat) (_ha : a≤2) : cost a I r≤8*(I+r+4)^2 := by
  have hc := PNP.BinaryUnaryClear.First.quadratic_bound I r
  have hi : PNP.BinaryUnaryIncrement.First.cost 0 r≤2*r+8 := by
    unfold PNP.BinaryUnaryIncrement.First.cost
    split_ifs <;> omega
  have hj : PNP.BinaryUnaryIncrement.First.cost 1 r≤2*r+10 := by
    unfold PNP.BinaryUnaryIncrement.First.cost
    split_ifs <;> omega
  have h : cost a I r≤PNP.BinaryUnaryClear.First.cost I r+2*r+2*r+21 := by
    unfold cost
    split_ifs <;> omega
  nlinarith [Nat.zero_le (I*I),Nat.zero_le (I*r),Nat.zero_le (r*r)]

@[simp] theorem halts (a r : Nat) (l R : List Symbol) :
    step (program a) (record done a r l R)=none := rfl

theorem exact_runtime (a I r M fuel : Nat) (l R : List Symbol)
    (ha : a≤2) (hcap : a≤M+I) (hf : cost a I r≤fuel) :
    boundedRun (program a) fuel (record enter I r l (List.replicate M none++R))=
      (record done a r l (List.replicate (M+I-a) none++R),cost a I r) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _
    (resets_record a I r M PNP.BinaryCounter.haltRow l R ha hcap) (halts a r l _) fuel hf

theorem actual_moves (a I r M : Nat) (exitRow : List BinaryMachine.Instruction)
    (l R : List Symbol) (ha : a≤2) (hcap : a≤M+I) :
    Executes (Turing.TM0.step (machine (programWithExit a exitRow)))
      (toConfig (record enter I r l (List.replicate M none++R))) (cost a I r)
      (toConfig (record done a r l (List.replicate (M+I-a) none++R))) :=
  executes_toTM0 _ (resets_record a I r M exitRow l R ha hcap)

end PNP.BinarySelectorIndexReset
