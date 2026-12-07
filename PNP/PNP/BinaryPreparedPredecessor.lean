import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord

/-!
# Binary Prepared-Source Unary Predecessor

Verifies the six-state prepared-source predecessor subroutine
(`PNP.PromotionSelectorCandidate.preparedPred`). Given a strictly positive
blank-delimited unary field `1^c` (`0 < c`), it erases the rightmost `some true`
cell, returns to the left blank delimiter in `2 * c + 4` physical transitions,
and exits through a caller-owned port while preserving the trailing suffix in
place with one extra blank before it.

## Scope and modeling boundaries
- Requires `0 < c`; zero-checking is performed by callers before entering this
  subroutine.
- Performs a single decrement and arrives at `done` without looping.
-/
namespace PNP.BinaryPreparedPredecessor
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)

/-- Entry state anchored on the left blank delimiter of the positive unary
field. -/
abbrev enter : Nat := 0
/-- Rightward scan state crossing all `some true` cells to the right blank
delimiter. -/
abbrev scan : Nat := 1
/-- State positioned on the rightmost `some true` cell to erase it to blank. -/
abbrev erase : Nat := 2
/-- State stepping left off the newly erased blank cell to begin returning. -/
abbrev turn : Nat := 3
/-- Leftward read-only scan state returning across the remaining `c - 1` ones
to the left blank delimiter. -/
abbrev returning : Nat := 4
/-- Caller-owned completion port reached on the left blank delimiter. -/
abbrev done : Nat := 5

/-- Six-state predecessor transition table parameterized by the row installed at
`done` (`PNP.PromotionSelectorCandidate.preparedPred`). -/
abbrev programWithExit := PNP.PromotionSelectorCandidate.preparedPred
/-- Exact physical step count `2 * c + 4` for decrementing a positive unary
field of length `c` (`PNP.PromotionSelectorCandidate.predCost`). -/
abbrev cost := PNP.PromotionSelectorCandidate.predCost

/-- Standalone six-state predecessor that halts upon reaching `done`. -/
def program : Program := programWithExit PNP.PromotionSelectorCandidate.haltRow

/-- Single blank-delimited unary field `1^c` anchored on its left blank
delimiter, with arbitrary exterior contexts `l` and `r`. -/
def field (q c : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate c (some true)++none::r)

variable (exitRow : List Instruction)

/-- Exact decrement of `c + 1` to `c` in `2 * (c + 1) + 4` steps, leaving the
erased cell as an additional blank before `r` and stopping at `done`. -/
theorem decrements_succ (c : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow)) (field enter (c+1) l r) (2*(c+1)+4)
      (field done c l (none::r)) := by
  have hreturn := left_scan (programWithExit exitRow) returning (List.replicate c true) l
    (none::none::r) (by norm_num [programWithExit,PNP.PromotionSelectorCandidate.preparedPred])
    (by
      intro b hb
      have h := (List.mem_replicate.mp hb).2
      subst b
      rfl)
  have hexit : step (programWithExit exitRow)
      (returning,l,none,(List.replicate c true).reverse.map some++none::none::r)=
      some (done,l,none,(List.replicate c true).reverse.map some++none::none::r) := rfl
  have hback : step (programWithExit exitRow)
      (turn,List.replicate c (some true)++none::l,none,none::r)=
      some (leftAt returning l (List.replicate c true) (none::none::r)) := by
    cases c <;> simp only [List.replicate_succ,leftAt,List.map_replicate] <;> rfl
  have herase : step (programWithExit exitRow)
      (erase,List.replicate c (some true)++none::l,some true,none::r)=
      some (turn,List.replicate c (some true)++none::l,none,none::r) := rfl
  have hturn : step (programWithExit exitRow)
      (cursor scan (List.replicate (c+1) (some true)++none::l) (none::r))=
      some (erase,List.replicate c (some true)++none::l,some true,none::r) := rfl
  have hscan := right_replicate (programWithExit exitRow) scan (some true) (c+1)
    (none::l) (none::r) (by norm_num [programWithExit,PNP.PromotionSelectorCandidate.preparedPred]) rfl
  have henter : step (programWithExit exitRow) (field enter (c+1) l r)=
      some (cursor scan (none::l) (List.replicate (c+1) (some true)++none::r)) := rfl
  have h := Executes.next henter (executes_trans hscan (Executes.next hturn
    (Executes.next herase (Executes.next hback (executes_trans hreturn (Executes.next hexit (Executes.refl _)))))))
  convert h using 1
  · simp only [List.length_replicate]
    omega
  · simp [field]

/-- Exact decrement of any positive unary field (`0 < c`) in `cost c = 2 * c + 4`
physical transitions. -/
theorem decrements (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (step (programWithExit exitRow)) (field enter c l r) (cost c)
      (field done (c-1) l (none::r)) := by
  cases c with
  | zero => omega
  | succ c => simpa [cost,PNP.PromotionSelectorCandidate.predCost] using decrements_succ exitRow c l r

/-- The standalone predecessor `program` halts upon reaching `done`. -/
@[simp] theorem final_halts (c : Nat) (l r : List Symbol) :
    step program (field done c l r)=none := rfl

/-- Because the exit head sits on a blank delimiter, `program` yields no
standalone Boolean `haltOutput`; the output is the decremented unary field. -/
@[simp] theorem final_output (c : Nat) (l r : List Symbol) :
    haltOutput program (field done c l r)=none := rfl

/-- Any `boundedRun` of `program` on a positive unary field with fuel at least
`cost c` halts at `done` with `c - 1` ones and exact step count `cost c`. -/
theorem exact_runtime (c fuel : Nat) (l r : List Symbol) (hc : 0<c) (hf : cost c≤fuel) :
    boundedRun program fuel (field enter c l r)=
      (field done (c-1) l (none::r),cost c) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (decrements PNP.PromotionSelectorCandidate.haltRow c l r hc)
    (final_halts _ _ _) fuel hf

/-- The same `cost c` step count holds in Mathlib's ordinary three-symbol
`Turing.TM0` semantics for arbitrary caller exit rows `exitRow`. -/
theorem actual_moves_with_exit (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (Turing.TM0.step (machine (programWithExit exitRow)))
      (toConfig (field enter c l r)) (cost c) (toConfig (field done (c-1) l (none::r))) :=
  executes_toTM0 _ (decrements exitRow c l r hc)

/-- Natural-number program code of the standalone predecessor under the
standard `Encodable` enumeration. -/
def code : Nat := Encodable.encode program
/-- Decoding `code` recovers `program` identically. -/
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

/-- The decoded predecessor executes in `cost c` Mathlib `Turing.TM0`
transitions under the unchanged numerical program enumeration. -/
theorem code_actual_moves (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (field enter c l r)) (cost c) (toConfig (field done (c-1) l (none::r))) := by
  simpa [program] using actual_moves_with_exit PNP.PromotionSelectorCandidate.haltRow c l r hc

end PNP.BinaryPreparedPredecessor
