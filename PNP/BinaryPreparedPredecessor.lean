import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord

/-! The exact six-state prepared-source predecessor proposed in the selector
response. It requires a positive unary source and returns through a caller-owned
port. The following suffix is preserved in place; one erased cell becomes an
additional blank before it. -/
namespace PNP.BinaryPreparedPredecessor
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)

abbrev enter : Nat := 0
abbrev scan : Nat := 1
abbrev erase : Nat := 2
abbrev turn : Nat := 3
abbrev returning : Nat := 4
abbrev done : Nat := 5

abbrev programWithExit := PNP.PromotionSelectorCandidate.preparedPred
abbrev cost := PNP.PromotionSelectorCandidate.predCost

def program : Program := programWithExit PNP.PromotionSelectorCandidate.haltRow

/-- A single blank-delimited unary source, with arbitrary exterior frames. -/
def field (q c : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate c (some true)++none::r)

variable (exitRow : List Instruction)

/-- Exact decrement of a positive source. This routine arrives at its return
port rather than restarting another decrement iteration. -/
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

/-- The exact candidate count 2*c+4, with its required positive-source premise. -/
theorem decrements (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (step (programWithExit exitRow)) (field enter c l r) (cost c)
      (field done (c-1) l (none::r)) := by
  cases c with
  | zero => omega
  | succ c => simpa [cost,PNP.PromotionSelectorCandidate.predCost] using decrements_succ exitRow c l r

@[simp] theorem final_halts (c : Nat) (l r : List Symbol) :
    step program (field done c l r)=none := rfl

/-- The exit head is blank; the result is a unary field and a control return,
not a successful Boolean machine output. -/
@[simp] theorem final_output (c : Nat) (l r : List Symbol) :
    haltOutput program (field done c l r)=none := rfl

theorem exact_runtime (c fuel : Nat) (l r : List Symbol) (hc : 0<c) (hf : cost c≤fuel) :
    boundedRun program fuel (field enter c l r)=
      (field done (c-1) l (none::r),cost c) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (decrements PNP.PromotionSelectorCandidate.haltRow c l r hc)
    (final_halts _ _ _) fuel hf

theorem actual_moves_with_exit (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (Turing.TM0.step (machine (programWithExit exitRow)))
      (toConfig (field enter c l r)) (cost c) (toConfig (field done (c-1) l (none::r))) :=
  executes_toTM0 _ (decrements exitRow c l r hc)

def code : Nat := Encodable.encode program
@[simp] theorem decode_code : decodeProgram code=program := by simp [code]

theorem code_actual_moves (c : Nat) (l r : List Symbol) (hc : 0<c) :
    Executes (Turing.TM0.step (machine (decodeProgram code)))
      (toConfig (field enter c l r)) (cost c) (toConfig (field done (c-1) l (none::r))) := by
  simpa [program] using actual_moves_with_exit PNP.PromotionSelectorCandidate.haltRow c l r hc

end PNP.BinaryPreparedPredecessor
