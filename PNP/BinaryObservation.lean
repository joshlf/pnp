import PNP.BinaryMachine

/-! Exact observation boundaries for the existing three-symbol machine.
These are operational contracts for its actual step relation. They do not
construct an interpreter or claim a simulation overhead bound. -/
namespace PNP.BinaryObservation
open PNP.BinaryMachine PNP.ClockedSearch

/-- A present opcode-zero instruction succeeds precisely on a Boolean head.
Its stored successor is deliberately unrestricted. -/
theorem haltOutput_some_iff (p : Program) (c : Config) (b : Bool) :
    haltOutput p c=some b ↔
      ∃ q, lookup p c.1 c.2.2.1=some (q,0) ∧ c.2.2.1=some b := by
  unfold haltOutput
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp
  | some ins =>
    obtain ⟨q,op⟩ := ins
    by_cases ho : op=0
    · subst op; simp
    · simp [ho]

/-- The ordinary step requires a present row/cell, a valid successor, and
exactly one valid move/write; there is no global table-validity premise. -/
theorem step_some_iff (p : Program) (c d : Config) :
    step p c=some d ↔ ∃ q op t,
      lookup p c.1 c.2.2.1=some (q,op) ∧ q<p.length ∧
      action op c.2=some t ∧ d=(q,t) := by
  unfold step
  cases hl : lookup p c.1 c.2.2.1 with
  | none => simp
  | some ins =>
    obtain ⟨q,op⟩ := ins
    by_cases hq : q<p.length
    · simp [hq,eq_comm]
    · simp [hq]

/-- Opcodes one through five are exactly the active move/write cases. -/
theorem action_success_iff (op : Nat) (t : TapeData) :
    (action op t).isSome=true ↔ 1≤op ∧ op≤5 := by
  unfold action
  split_ifs <;> simp_all
  omega

/-- A terminal observation remains available at fuel zero and every larger
budget. Looking at fuel before opcode zero would violate this theorem. -/
theorem explicit_halt_all_budgets (p : Program) (c : Config) (q : Nat) (b : Bool)
    (hl : lookup p c.1 c.2.2.1=some (q,0)) (hb : c.2.2.1=some b) (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=some b := by
  have ho : haltOutput p c=some b := (haltOutput_some_iff p c b).mpr ⟨q,hl,hb⟩
  have hs := haltOutput_halts p c ho
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; exact ho⟩

/-- A halt reached on the very last allowed transition succeeds immediately;
no additional transition is charged to observing the final instruction. -/
theorem explicit_halt_at_exact_budget (p : Program) (xs : Word) (fuel : Nat)
    (c : Config) (q : Nat) (b : Bool)
    (he : Executes (step p) (initial xs) fuel c)
    (hl : lookup p c.1 c.2.2.1=some (q,0)) (hb : c.2.2.1=some b) :
    evaluate p xs fuel=some b := by
  exact (evaluate_spec p xs fuel b).mpr
    ⟨fuel,le_refl _,c,he,(haltOutput_some_iff p c b).mpr ⟨q,hl,hb⟩⟩

/-- Missing instructions and present zero-valued instructions are distinct.
A missing row or cell freezes unsuccessfully at every supplied budget. -/
theorem missing_all_budgets (p : Program) (c : Config)
    (hl : lookup p c.1 c.2.2.1=none) (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=none := by
  have hs : step p c=none := by simp [step,hl]
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; simp [haltOutput,hl]⟩

/-- Successor range validation belongs only to active execution: an invalid
successor on a nonzero opcode freezes unsuccessfully. -/
theorem invalid_successor_all_budgets (p : Program) (c : Config) (q op : Nat)
    (hl : lookup p c.1 c.2.2.1=some (q,op)) (hop : op≠0) (hq : p.length≤q)
    (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=none := by
  have hs : step p c=none := by simp [step,hl,Nat.not_lt.mpr hq]
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; simp [haltOutput,hl,hop]⟩

/-- Invalid active opcodes likewise fail even with positive fuel. -/
theorem invalid_opcode_all_budgets (p : Program) (c : Config) (q op : Nat)
    (hl : lookup p c.1 c.2.2.1=some (q,op)) (hop : 5<op) (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=none := by
  have ha : action op c.2=none := by
    unfold action
    split_ifs <;> first | omega | rfl
  have hs : step p c=none := by simp [step,hl,ha]
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; simp [haltOutput,hl,show op≠0 by omega]⟩

/-- A concrete regression: the ignored halt successor and an unused invalid
row do not prevent success at budget zero in the original enumeration. -/
def haltWithUnusedInvalidRow : Program :=
  [[(999,0),(999,0),(999,0)],[(999,999)]]

theorem halt_with_unused_invalid_row (b : Bool) (fuel : Nat) :
    evalCode (Encodable.encode haltWithUnusedInvalidRow) [b] fuel=some b := by
  rw [evalCode_encode,evaluate]
  exact (explicit_halt_all_budgets haltWithUnusedInvalidRow (initial [b]) 999 b
    (by cases b <;> rfl) rfl fuel).2

end PNP.BinaryObservation
