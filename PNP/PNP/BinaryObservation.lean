import PNP.BinaryMachine

/-!
# Binary Machine Observation Boundaries

Characterizes the exact operational halting, stepping, and output-observation
boundaries of `PNP.BinaryMachine` across all fuel budgets.

## Scope and modeling boundaries
- Every theorem in this file states an operational contract directly for
  `BinaryMachine.step`, `haltOutput`, and `boundedRun`; this module does not
  build an interpreter or establish a simulation overhead bound.
- Explicit halting (opcode `0` on a Boolean head cell) is observable even at
  zero remaining fuel and ignores both its stored successor state and any
  unreachable malformed rows elsewhere in the program table
  (`halt_with_unused_invalid_row`).
-/
namespace PNP.BinaryObservation
open PNP.BinaryMachine PNP.ClockedSearch

/-- A present opcode-zero instruction produces `haltOutput p c = some b`
precisely when the head cell holds `some b`; its stored successor state `q` is
deliberately unrestricted. -/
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

/-- An active transition `step p c = some d` occurs if and only if the current
row/cell lookup succeeds with an in-bounds successor `q < p.length` and a valid
move/write action; no global table-validity premise is required. -/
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

/-- Opcodes `1` through `5` are precisely the active move/write instructions for
which `action op t` succeeds. -/
theorem action_success_iff (op : Nat) (t : TapeData) :
    (action op t).isSome=true ↔ 1≤op ∧ op≤5 := by
  unfold action
  split_ifs <;> simp_all
  omega

/-- An explicit opcode-zero halt on a Boolean head cell consumes zero steps and
produces `some b` at every budget, including `fuel = 0`. Checking fuel before
checking opcode zero would violate this contract. -/
theorem explicit_halt_all_budgets (p : Program) (c : Config) (q : Nat) (b : Bool)
    (hl : lookup p c.1 c.2.2.1=some (q,0)) (hb : c.2.2.1=some b) (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=some b := by
  have ho : haltOutput p c=some b := (haltOutput_some_iff p c b).mpr ⟨q,hl,hb⟩
  have hs := haltOutput_halts p c ho
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; exact ho⟩

/-- Reaching an explicit opcode-zero halt on the final allowed transition
produces `evaluate p xs fuel = some b` with no extra step charged to observing
the terminal instruction. -/
theorem explicit_halt_at_exact_budget (p : Program) (xs : Word) (fuel : Nat)
    (c : Config) (q : Nat) (b : Bool)
    (he : Executes (step p) (initial xs) fuel c)
    (hl : lookup p c.1 c.2.2.1=some (q,0)) (hb : c.2.2.1=some b) :
    evaluate p xs fuel=some b := by
  exact (evaluate_spec p xs fuel b).mpr
    ⟨fuel,le_refl _,c,he,(haltOutput_some_iff p c b).mpr ⟨q,hl,hb⟩⟩

/-- Missing instructions and present opcode-zero instructions behave differently:
a missing row or cell freezes with zero steps and `haltOutput = none` at every
budget. -/
theorem missing_all_budgets (p : Program) (c : Config)
    (hl : lookup p c.1 c.2.2.1=none) (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=none := by
  have hs : step p c=none := by simp [step,hl]
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; simp [haltOutput,hl]⟩

/-- Successor-state bounds apply only to active execution: a nonzero opcode
whose successor `q ≥ p.length` is out of range freezes with `haltOutput = none`
at every budget. -/
theorem invalid_successor_all_budgets (p : Program) (c : Config) (q op : Nat)
    (hl : lookup p c.1 c.2.2.1=some (q,op)) (hop : op≠0) (hq : p.length≤q)
    (fuel : Nat) :
    boundedRun p fuel c=(c,0) ∧ haltOutput p (boundedRun p fuel c).1=none := by
  have hs : step p c=none := by simp [step,hl,Nat.not_lt.mpr hq]
  have hr : boundedRun p fuel c=(c,0) := by
    rw [boundedRun_eq]
    exact run_of_executes_to_halt _ (Executes.refl c) hs fuel (Nat.zero_le _)
  exact ⟨hr,by rw [hr]; simp [haltOutput,hl,hop]⟩

/-- Any opcode strictly greater than `5` fails `action` and freezes with
`haltOutput = none` at every budget, even with positive fuel. -/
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

/-- Concrete regression program whose entry row halts with an out-of-range
successor (`999`) alongside an unreachable malformed second row `[(999, 999)]`. -/
def haltWithUnusedInvalidRow : Program :=
  [[(999,0),(999,0),(999,0)],[(999,999)]]

/-- Witnessing the regression on `haltWithUnusedInvalidRow`: both the ignored
halt successor and the unused invalid row allow `evalCode` to return `some b`
at every fuel budget, including `0`. -/
theorem halt_with_unused_invalid_row (b : Bool) (fuel : Nat) :
    evalCode (Encodable.encode haltWithUnusedInvalidRow) [b] fuel=some b := by
  rw [evalCode_encode,evaluate]
  exact (explicit_halt_all_budgets haltWithUnusedInvalidRow (initial [b]) 999 b
    (by cases b <;> rfl) rfl fuel).2

end PNP.BinaryObservation
