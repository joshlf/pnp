import PNP.BinaryUnaryCompare
import PNP.BinaryUnaryIncrement
import PNP.BinaryUnaryClear
import PNP.BinaryTableAssembly
import PNP.SquareShell

/-!
A single square-shell successor (`PNP.SquareShell.nextPair`) implemented by one
fixed 92-row three-symbol finite table.

The table assembles six relocated unary subroutines (`compareA`, `incFirst`,
`compareB`, `clearSecond`, `clearFirst`, `incSecond`) connected by explicit
1-step blank-preserving transfer rows (`transfer q`):
- If `a < b`: increment `a`, then re-compare `a + 1` with `b`; if `a + 1 = b`,
  clear the second field (`(a + 1, 0)`), otherwise finish at `(a + 1, b)`.
- If `a = b`: clear the first field and increment the second (`(0, b + 1)`).
- If `a > b`: increment the second field (`(a, b + 1)`).

Every comparison, field update, and inter-block transfer is counted in `cost a b`
(`≤ 20*(a+b+3)^2`). The compact two-field record preserves its anchor and exterior
frames, conserving a fixed total blank-plus-payload footprint `N > a + b`.
-/
namespace PNP.BinarySquareShell
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (relocate shiftConfig)
open PNP.BinaryTableAssembly (source assemble executes_assembled)

set_option maxHeartbeats 4000000

/-- Global entry state of the square-shell successor table. -/
abbrev enter : Nat := 0

/-- Caller-owned exit state at row `91` of `programWithExit`. -/
abbrev done : Nat := 91

/-- Single-cell exit row performing a blank-preserving write (`opcode 3`) to
transfer control to global state `q` in one step. -/
def transfer (q : Nat) : List BinaryMachine.Instruction := [(q,3)]

/-- Working 21-row core of `BinaryUnaryCompare` (without its 3 exit rows). -/
def compareCore : Program := (PNP.BinaryUnaryCompare.programWithExits [] [] []).take 21

/-- Working 9-row core of `BinaryUnaryIncrement.First` (without its exit row). -/
def incFirstCore : Program := (PNP.BinaryUnaryIncrement.First.programWithExit []).take 9

/-- Working 6-row core of `BinaryUnaryIncrement.Second` (without its exit row). -/
def incSecondCore : Program := (PNP.BinaryUnaryIncrement.Second.programWithExit []).take 6

/-- Working 17-row core of `BinaryUnaryClear.First` (without its exit row). -/
def clearFirstCore : Program := (PNP.BinaryUnaryClear.First.programWithExit []).take 17

/-- Working 7-row core of `BinaryUnaryClear.Second` (without its exit row). -/
def clearSecondCore : Program := (PNP.BinaryUnaryClear.Second.programWithExit []).take 7

/-- Block 0 (rows `0..23`): initial comparison of `(a, b)`, dispatching `<` to
`incFirst` (`24`), `=` to `clearFirst` (`66`), and `>` to `incSecond` (`84`). -/
def compareA : Program := relocate 0 compareCore ++ [transfer 24, transfer 66, transfer 84]

/-- Block 1 (rows `24..33`): increment `a` to `a + 1`, then transfer to `compareB` (`34`). -/
def incFirst : Program := relocate 24 incFirstCore ++ [transfer 34]

/-- Block 2 (rows `34..57`): compare `a + 1` with `b`, dispatching `=` to
`clearSecond` (`58`) and `<`/`>` directly to `done` (`91`). -/
def compareB : Program := relocate 34 compareCore ++ [transfer done, transfer 58, transfer done]

/-- Block 3 (rows `58..65`): clear the second field to `0`, then transfer to `done` (`91`). -/
def clearSecond : Program := relocate 58 clearSecondCore ++ [transfer done]

/-- Block 4 (rows `66..83`): clear the first field to `0`, then transfer to `incSecond` (`84`). -/
def clearFirst : Program := relocate 66 clearFirstCore ++ [transfer 84]

/-- Block 5 (rows `84..90`): increment the second field, then transfer to `done` (`91`). -/
def incSecond : Program := relocate 84 incSecondCore ++ [transfer done]

/-- Full 92-row square-shell successor table with caller-owned exit row at
state `done` (`91`). Body execution stops on arrival at row `91`. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : Program :=
  compareA ++ incFirst ++ compareB ++ clearSecond ++ clearFirst ++ incSecond ++ [exitRow]

/-- Standalone square-shell successor program with `haltRow` at state `done`. -/
def program : Program := programWithExit PNP.BinaryCounter.haltRow

/-- `programWithExit` always has exactly `92` state rows (`0..91`). -/
@[simp] theorem program_length (exitRow : List BinaryMachine.Instruction) :
    (programWithExit exitRow).length = 92 := rfl

private theorem compare_source : source compareCore 3 =
    PNP.BinaryUnaryCompare.programWithExits [] [] [] := rfl
private theorem incFirst_source : source incFirstCore 1 =
    PNP.BinaryUnaryIncrement.First.programWithExit [] := rfl
private theorem incSecond_source : source incSecondCore 1 =
    PNP.BinaryUnaryIncrement.Second.programWithExit [] := rfl
private theorem clearFirst_source : source clearFirstCore 1 =
    PNP.BinaryUnaryClear.First.programWithExit [] := rfl
private theorem clearSecond_source : source clearSecondCore 1 =
    PNP.BinaryUnaryClear.Second.programWithExit [] := rfl

variable (exitRow : List BinaryMachine.Instruction)

/-- Each internal continuation is an actual blank-preserving write. -/
private theorem jumps (q target a b : Nat) (l r : List Symbol)
    (hl : lookup (programWithExit exitRow) q none = some (target,3))
    (ht : target < 92) :
    step (programWithExit exitRow) (record q a b l r) =
      some (record target a b l r) := by
  simp [step,record,hl,ht,action,write]

private theorem compareA_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 0 a b l r)
      (PNP.BinaryUnaryCompare.cost a b + 1)
      (record (if a<b then 24 else if a=b then 66 else 84) a b l r) := by
  have h := executes_assembled [] compareCore [transfer 24,transfer 66,transfer 84]
    (incFirst ++ compareB ++ clearSecond ++ clearFirst ++ incSecond ++ [exitRow])
    (by simpa only [show [transfer 24,transfer 66,transfer 84].length=3 from rfl,
      compare_source] using PNP.BinaryUnaryCompare.compares [] [] [] a b l r)
  have hp : assemble [] compareCore [transfer 24,transfer 66,transfer 84]
      (incFirst ++ compareB ++ clearSecond ++ clearFirst ++ incSecond ++ [exitRow]) =
      programWithExit exitRow := rfl
  rw [hp] at h
  simp only [shiftConfig,List.length_nil,Nat.zero_add,
    PNP.BinaryUnaryCompare.initial,PNP.BinaryUnaryCompare.final] at h
  by_cases hab : a<b
  · simp only [PNP.BinaryUnaryCompare.exit,hab,↓reduceIte] at h
    have hj := jumps exitRow 21 24 a b l r (by rfl) (by decide)
    have hh := executes_trans h (Executes.next hj (Executes.refl _))
    simpa [PNP.BinaryUnaryCompare.exit,hab,record] using hh
  · by_cases heq : a=b
    · simp only [PNP.BinaryUnaryCompare.exit,ite_eq_right hab,ite_eq_left heq] at h
      have hj := jumps exitRow 22 66 a b l r (by rfl) (by decide)
      have hh := executes_trans h (Executes.next hj (Executes.refl _))
      simpa [PNP.BinaryUnaryCompare.exit,hab,heq,record] using hh
    · simp only [PNP.BinaryUnaryCompare.exit,hab,heq,↓reduceIte] at h
      have hj := jumps exitRow 23 84 a b l r (by rfl) (by decide)
      have hh := executes_trans h (Executes.next hj (Executes.refl _))
      simpa [PNP.BinaryUnaryCompare.exit,hab,heq,record] using hh

private theorem incFirst_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 24 a b l (none::r))
      (PNP.BinaryUnaryIncrement.First.cost a b + 1) (record 34 (a+1) b l r) := by
  have h := executes_assembled compareA incFirstCore [transfer 34]
    (compareB ++ clearSecond ++ clearFirst ++ incSecond ++ [exitRow])
    (by simpa only [show [transfer 34].length=1 from rfl,incFirst_source] using
      PNP.BinaryUnaryIncrement.First.increments [] a b l r)
  have hp : assemble compareA incFirstCore [transfer 34]
      (compareB ++ clearSecond ++ clearFirst ++ incSecond ++ [exitRow]) =
      programWithExit exitRow := rfl
  rw [hp] at h
  have hh := executes_trans h (Executes.next
    (jumps exitRow 33 34 (a+1) b l r (by rfl) (by decide)) (Executes.refl _))
  simpa only [show compareA.length=24 from rfl,shiftConfig,record,
    PNP.BinaryUnaryIncrement.First.enter,PNP.BinaryUnaryIncrement.First.done,Nat.reduceAdd] using hh

private theorem compareB_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 34 a b l r)
      (PNP.BinaryUnaryCompare.cost a b + 1)
      (record (if a=b then 58 else done) a b l r) := by
  have h := executes_assembled (compareA ++ incFirst) compareCore
    [transfer done,transfer 58,transfer done]
    (clearSecond ++ clearFirst ++ incSecond ++ [exitRow])
    (by simpa only [show [transfer done,transfer 58,transfer done].length=3 from rfl,
      compare_source] using PNP.BinaryUnaryCompare.compares [] [] [] a b l r)
  have hp : assemble (compareA ++ incFirst) compareCore
      [transfer done,transfer 58,transfer done]
      (clearSecond ++ clearFirst ++ incSecond ++ [exitRow]) = programWithExit exitRow := rfl
  rw [hp] at h
  simp only [show (compareA ++ incFirst).length=34 from rfl,shiftConfig,
    PNP.BinaryUnaryCompare.initial,PNP.BinaryUnaryCompare.final] at h
  by_cases hab : a<b
  · have heq : a≠b := by omega
    simp only [PNP.BinaryUnaryCompare.exit,hab,↓reduceIte] at h
    have hh := executes_trans h (Executes.next
      (jumps exitRow 55 done a b l r (by rfl) (by decide)) (Executes.refl _))
    simpa [PNP.BinaryUnaryCompare.exit,hab,heq,record] using hh
  · by_cases heq : a=b
    · simp only [PNP.BinaryUnaryCompare.exit,ite_eq_right hab,ite_eq_left heq] at h
      have hh := executes_trans h (Executes.next
        (jumps exitRow 56 58 a b l r (by rfl) (by decide)) (Executes.refl _))
      simpa [PNP.BinaryUnaryCompare.exit,hab,heq,record] using hh
    · simp only [PNP.BinaryUnaryCompare.exit,hab,heq,↓reduceIte] at h
      have hh := executes_trans h (Executes.next
        (jumps exitRow 57 done a b l r (by rfl) (by decide)) (Executes.refl _))
      simpa [PNP.BinaryUnaryCompare.exit,hab,heq,record] using hh

private theorem clearSecond_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 58 a b l r)
      (2*a+4*b+6) (record done a 0 l (List.replicate b none++r)) := by
  have h := executes_assembled (compareA ++ incFirst ++ compareB) clearSecondCore [transfer done]
    (clearFirst ++ incSecond ++ [exitRow])
    (by simpa only [show [transfer done].length=1 from rfl,clearSecond_source] using
      PNP.BinaryUnaryClear.Second.clears [] a b l r)
  have hp : assemble (compareA ++ incFirst ++ compareB) clearSecondCore [transfer done]
      (clearFirst ++ incSecond ++ [exitRow]) = programWithExit exitRow := rfl
  rw [hp] at h
  have hh := executes_trans h (Executes.next
    (jumps exitRow 65 done a 0 l (List.replicate b none++r) (by rfl) (by decide)) (Executes.refl _))
  simpa only [show (compareA ++ incFirst ++ compareB).length=58 from rfl,
    shiftConfig,record,PNP.BinaryUnaryClear.Second.enter,PNP.BinaryUnaryClear.Second.done,
    Nat.reduceAdd,Nat.add_assoc] using hh

private theorem clearFirst_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 66 a b l r)
      (PNP.BinaryUnaryClear.First.cost a b+1)
      (record 84 0 b l (List.replicate a none++r)) := by
  have h := executes_assembled (compareA ++ incFirst ++ compareB ++ clearSecond)
    clearFirstCore [transfer 84] (incSecond ++ [exitRow])
    (by simpa only [show [transfer 84].length=1 from rfl,clearFirst_source] using
      PNP.BinaryUnaryClear.First.clears [] a b l r)
  have hp : assemble (compareA ++ incFirst ++ compareB ++ clearSecond)
      clearFirstCore [transfer 84] (incSecond ++ [exitRow]) = programWithExit exitRow := rfl
  rw [hp] at h
  have hh := executes_trans h (Executes.next
    (jumps exitRow 83 84 0 b l (List.replicate a none++r) (by rfl) (by decide)) (Executes.refl _))
  simpa only [show (compareA ++ incFirst ++ compareB ++ clearSecond).length=66 from rfl,
    shiftConfig,record,PNP.BinaryUnaryClear.First.enter,PNP.BinaryUnaryClear.First.done,
    Nat.reduceAdd] using hh

private theorem incSecond_runs (a b : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (record 84 a b l (none::r))
      (2*a+2*b+7) (record done a (b+1) l r) := by
  have h := executes_assembled (compareA ++ incFirst ++ compareB ++ clearSecond ++ clearFirst)
    incSecondCore [transfer done] [exitRow]
    (by simpa only [show [transfer done].length=1 from rfl,incSecond_source] using
      PNP.BinaryUnaryIncrement.Second.increments [] a b l r)
  have hp : assemble (compareA ++ incFirst ++ compareB ++ clearSecond ++ clearFirst)
      incSecondCore [transfer done] [exitRow] = programWithExit exitRow := rfl
  rw [hp] at h
  have hh := executes_trans h (Executes.next
    (jumps exitRow 90 done a (b+1) l r (by rfl) (by decide)) (Executes.refl _))
  simpa only [show (compareA ++ incFirst ++ compareB ++ clearSecond ++ clearFirst).length=84 from rfl,
    shiftConfig,record,PNP.BinaryUnaryIncrement.Second.enter,PNP.BinaryUnaryIncrement.Second.done,
    Nat.reduceAdd,Nat.add_assoc] using hh

/-- Exact physical transition count of one square-shell successor step on
`(a, b)`, including every inter-block continuation write. -/
def cost (a b : Nat) : Nat :=
  PNP.BinaryUnaryCompare.cost a b + 1 +
  if a<b then
    PNP.BinaryUnaryIncrement.First.cost a b + 1 + PNP.BinaryUnaryCompare.cost (a+1) b + 1 +
      if a+1<b then 0 else 2*(a+1)+4*b+6
  else if a=b then PNP.BinaryUnaryClear.First.cost a b + 1 + (2*b+7)
  else 2*a+2*b+7

/-- The 91 working rows of `programWithExit` (omitting `done`), suitable for
linking as a subroutine with `BinaryTableAssembly.assemble`. -/
def core : Program := (programWithExit []).take done

/-- `core` has exactly `done` (`91`) working rows. -/
@[simp] theorem core_length : core.length = done := rfl

/-- Definitional identification of `source core 1` with `programWithExit []`. -/
theorem source_core : source core 1 = programWithExit [] := rfl

/-- `SquareShell.nextPair` increases the coordinate sum `a + b` by at most `1`,
so one reserved blank cell suffices to hold the updated record. -/
theorem next_sum_le (a b : Nat) :
    (PNP.SquareShell.nextPair (a,b)).1 + (PNP.SquareShell.nextPair (a,b)).2 ≤ a+b+1 := by
  unfold PNP.SquareShell.nextPair
  split_ifs <;> simp only <;> omega

private theorem reserve_one (n k : Nat) (r : List Symbol) (h : n=k+1) :
    List.replicate n (none : Symbol)++r = none::(List.replicate k none++r) := by
  rw [h,List.replicate_succ,List.cons_append]

/-- End-to-end execution of `programWithExit`: advances `(a, b)` to
`PNP.SquareShell.nextPair (a, b)` in `cost a b` steps. The capacity hypothesis
`hcap : a + b < N` ensures at least one reserved blank cell after the third
delimiter; clearing returns unused cells to the same total budget `N`, while
both exterior frames `l`, `r` and the anchor are preserved. -/
theorem advances (a b N : Nat) (l r : List Symbol) (hcap : a+b<N) :
    Executes (step (programWithExit exitRow))
      (record enter a b l (List.replicate (N-a-b) none++r)) (cost a b)
      (record done (PNP.SquareShell.nextPair (a,b)).1 (PNP.SquareShell.nextPair (a,b)).2 l
        (List.replicate (N-(PNP.SquareShell.nextPair (a,b)).1-
          (PNP.SquareShell.nextPair (a,b)).2) none++r)) := by
  have ha := compareA_runs exitRow a b l (List.replicate (N-a-b) none++r)
  by_cases hab : a<b
  · simp only [hab,↓reduceIte] at ha
    have hi := incFirst_runs exitRow a b l (List.replicate (N-(a+1)-b) none++r)
    have hs := reserve_one (N-a-b) (N-(a+1)-b) r (by omega)
    rw [←hs] at hi
    have hb := compareB_runs exitRow (a+1) b l (List.replicate (N-(a+1)-b) none++r)
    by_cases hab' : a+1<b
    · have hne : a+1≠b := by omega
      simp only [hne,↓reduceIte] at hb
      have h := executes_trans ha (executes_trans hi hb)
      simpa [cost,hab,hab',PNP.SquareShell.nextPair,Nat.add_assoc] using h
    · have heq : a+1=b := by omega
      simp only [ite_eq_left heq] at hb
      have hc := clearSecond_runs exitRow (a+1) b l (List.replicate (N-(a+1)-b) none++r)
      have hr : List.replicate b (none : Symbol)++(List.replicate (N-(a+1)-b) none++r)=
          List.replicate (N-(a+1)) none++r := by
        rw [←List.append_assoc,←List.replicate_add]
        congr 2
        omega
      rw [hr] at hc
      have h := executes_trans ha (executes_trans hi (executes_trans hb hc))
      simpa [cost,hab,hab',PNP.SquareShell.nextPair,heq,Nat.add_assoc] using h
  · by_cases heq : a=b
    · subst b
      simp only [hab,↓reduceIte] at ha
      have hc := clearFirst_runs exitRow a a l (List.replicate (N-a-a) none++r)
      have hr : List.replicate a (none : Symbol)++(List.replicate (N-a-a) none++r)=
          List.replicate (N-a) none++r := by
        rw [←List.append_assoc,←List.replicate_add]
        congr 2
        omega
      rw [hr] at hc
      have hi := incSecond_runs exitRow 0 a l (List.replicate (N-(a+1)) none++r)
      have hs := reserve_one (N-a) (N-(a+1)) r (by omega)
      rw [←hs] at hi
      have h := executes_trans ha (executes_trans hc hi)
      simpa [cost,PNP.SquareShell.nextPair,Nat.add_assoc] using h
    · have hgt : b<a := by omega
      have hnot : ¬a+1<b := by omega
      simp only [hab,heq,↓reduceIte] at ha
      have hi := incSecond_runs exitRow a b l (List.replicate (N-a-(b+1)) none++r)
      have hs := reserve_one (N-a-b) (N-a-(b+1)) r (by omega)
      rw [←hs] at hi
      have h := executes_trans ha hi
      simpa [cost,hab,heq,PNP.SquareShell.nextPair,hnot,hgt] using h

/-- Uniform quadratic upper bound `cost a b ≤ 20*(a + b + 3)^2` covering all
branches and control transfers. -/
theorem quadratic_bound (a b : Nat) : cost a b ≤ 20*(a+b+3)^2 := by
  have h₀ := PNP.BinaryUnaryCompare.quadratic_bound a b
  have h₁ := PNP.BinaryUnaryCompare.quadratic_bound (a+1) b
  have h₂ := PNP.BinaryUnaryIncrement.First.linear_bound a b
  have h₃ := PNP.BinaryUnaryClear.First.quadratic_bound a b
  unfold cost
  split_ifs <;> nlinarith [Nat.zero_le (a*b),Nat.zero_le (a*a),Nat.zero_le (b*b)]

/-- The standalone square-shell successor halts upon reaching state `done`. -/
@[simp] theorem final_halts (a b : Nat) (l r : List Symbol) :
    step program (record done a b l r) = none := rfl

/-- Because the head rests on the leading blank at `done`, `haltOutput` is `none`. -/
@[simp] theorem final_output (a b : Nat) (l r : List Symbol) :
    haltOutput program (record done a b l r) = none := rfl

/-- Exact `boundedRun` configuration and transition count `cost a b` for the
standalone successor whenever `a + b < N` and `cost a b ≤ fuel`. -/
theorem exact_runtime (a b N fuel : Nat) (l r : List Symbol) (hcap : a+b<N)
    (hf : cost a b≤fuel) :
    boundedRun program fuel (record enter a b l (List.replicate (N-a-b) none++r)) =
      (record done (PNP.SquareShell.nextPair (a,b)).1 (PNP.SquareShell.nextPair (a,b)).2 l
        (List.replicate (N-(PNP.SquareShell.nextPair (a,b)).1-
          (PNP.SquareShell.nextPair (a,b)).2) none++r), cost a b) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _
    (advances PNP.BinaryCounter.haltRow a b N l r hcap) (final_halts _ _ _ _) fuel hf

/-- Count-preserving bridge to Mathlib's `TM0` step relation for arbitrary
caller-owned `exitRow`. -/
theorem actual_moves_with_exit (a b N : Nat) (l r : List Symbol) (hcap : a+b<N) :
    Executes (Turing.TM0.step (machine (programWithExit exitRow)))
      (toConfig (record enter a b l (List.replicate (N-a-b) none++r))) (cost a b)
      (toConfig (record done (PNP.SquareShell.nextPair (a,b)).1 (PNP.SquareShell.nextPair (a,b)).2 l
        (List.replicate (N-(PNP.SquareShell.nextPair (a,b)).1-
          (PNP.SquareShell.nextPair (a,b)).2) none++r))) :=
  executes_toTM0 _ (advances exitRow a b N l r hcap)

/-- Natural-number code of `program` in the `BinaryMachine` enumeration. -/
def code : Nat := Encodable.encode program

/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code = program := by simp [code]

/-- Exact Mathlib `TM0` execution theorem for the decoded program `decodeProgram code`. -/
theorem code_actual_moves (a b N : Nat) (l r : List Symbol) (hcap : a+b<N) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (record enter a b l (List.replicate (N-a-b) none++r))) (cost a b)
      (toConfig (record done (PNP.SquareShell.nextPair (a,b)).1 (PNP.SquareShell.nextPair (a,b)).2 l
        (List.replicate (N-(PNP.SquareShell.nextPair (a,b)).1-
          (PNP.SquareShell.nextPair (a,b)).2) none++r))) := by
  simpa [program] using actual_moves_with_exit PNP.BinaryCounter.haltRow a b N l r hcap

end PNP.BinarySquareShell
