import PNP.FiniteSearch

/-!
# Operational bounded simulation and the clocked slowdown

`Executes` counts actual transitions of a specified deterministic transition
system. A concrete finite-control register machine is supplied below.

The later delay and polynomial lemmas do not equate a numerical expression with
the running time of an ordinary encoded Turing machine. `countdown` is a concrete
operational machine, while arithmetic initialization and the implementation of
a PA proof-search machine remain explicit obligations.
-/

namespace PNP.ClockedSearch

open PNP.FiniteSearch

variable {C : Type}

/-- `none` indicates that the current configuration is halting. -/
abbrev Step (C : Type) := C → Option C

inductive Executes (step : Step C) : C → Nat → C → Prop where
  | refl (c : C) : Executes step c 0 c
  | next {c c' final : C} {t : Nat} :
      step c = some c' → Executes step c' t final → Executes step c (t + 1) final

def HaltsIn (step : Step C) (start : C) (t : Nat) : Prop :=
  ∃ final, Executes step start t final ∧ step final = none

/-- Execute at most `fuel` transitions, returning the configuration and the
number of transitions actually taken. No transition after halting is counted. -/
def run (step : Step C) : Nat → C → C × Nat
  | 0, c => (c, 0)
  | fuel + 1, c =>
      match step c with
      | none => (c, 0)
      | some c' => let r := run step fuel c'; (r.1, r.2 + 1)

theorem run_count_le (step : Step C) (fuel : Nat) (start : C) :
    (run step fuel start).2 ≤ fuel := by
  induction fuel generalizing start with
  | zero => simp [run]
  | succ fuel ih =>
      cases hs : step start with
      | none => simp [run, hs]
      | some c => simpa [run, hs] using Nat.succ_le_succ (ih c)

theorem run_executes (step : Step C) (fuel : Nat) (start : C) :
    Executes step start (run step fuel start).2 (run step fuel start).1 := by
  induction fuel generalizing start with
  | zero => exact Executes.refl start
  | succ fuel ih =>
      cases hs : step start with
      | none => simpa [run, hs] using Executes.refl (step := step) start
      | some c => simpa [run, hs] using Executes.next hs (ih c)

theorem run_of_halted (step : Step C) (start : C) (fuel : Nat)
    (h : step start = none) : run step fuel start = (start, 0) := by
  cases fuel <;> simp [run, h]

theorem run_of_executes_to_halt (step : Step C) {start final : C} {t : Nat}
    (h : Executes step start t final) (hf : step final = none)
    (fuel : Nat) (ht : t ≤ fuel) : run step fuel start = (final, t) := by
  induction h generalizing fuel with
  | refl c => exact run_of_halted step c fuel hf
  | @next c c' final t hs h ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hr := ih hf fuel (by omega)
          simp [run, hs, hr]

theorem haltsIn_unique (step : Step C) (start : C) {t u : Nat}
    (ht : HaltsIn step start t) (hu : HaltsIn step start u) : t = u := by
  obtain ⟨a, ha, hhaltA⟩ := ht
  obtain ⟨b, hb, hhaltB⟩ := hu
  have hra := run_of_executes_to_halt step ha hhaltA (t + u) (by omega)
  have hrb := run_of_executes_to_halt step hb hhaltB (t + u) (by omega)
  have heq := hra.symm.trans hrb
  exact congrArg Prod.snd heq

def haltingTest (step : Step C) (start : C) (fuel : Nat) : Bool :=
  (step (run step fuel start).1).isNone

theorem haltingTest_iff (step : Step C) (start : C) (fuel : Nat) :
    haltingTest step start fuel = true ↔ ∃ t ≤ fuel, HaltsIn step start t := by
  constructor
  · intro h
    refine ⟨(run step fuel start).2, run_count_le step fuel start,
      (run step fuel start).1, run_executes step fuel start, ?_⟩
    simpa [haltingTest] using h
  · rintro ⟨t, ht, final, he, hf⟩
    have hr := run_of_executes_to_halt step he hf fuel ht
    simp [haltingTest, hr, hf]

theorem haltingTest_mono (step : Step C) (start : C) {m n : Nat}
    (hmn : m ≤ n) (hm : haltingTest step start m = true) :
    haltingTest step start n = true := by
  obtain ⟨t, htm, ht⟩ := (haltingTest_iff step start m).mp hm
  exact (haltingTest_iff step start n).mpr ⟨t, by omega, ht⟩

theorem haltingTest_before (step : Step C) (start : C) {r n : Nat}
    (hr : HaltsIn step start r) (hn : n < r) : haltingTest step start n = false := by
  cases ht : haltingTest step start n with
  | false => rfl
  | true =>
      obtain ⟨t, htn, hh⟩ := (haltingTest_iff step start n).mp ht
      have := haltsIn_unique step start hr hh
      omega

/-- First halting stage at or before the inclusive clock limit. -/
def firstHaltingStage (step : Step C) (start : C) (limit : Nat) : Option Nat :=
  firstCode (haltingTest step start) (limit + 1)

theorem firstHaltingStage_of_haltsIn (step : Step C) (start : C)
    (limit r : Nat) (hr : HaltsIn step start r) (hlt : r ≤ limit) :
    firstHaltingStage step start limit = some r := by
  apply (firstCode_eq_some_iff _ _ _).mpr
  refine ⟨by omega, (haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩, ?_⟩
  exact fun q hq => haltingTest_before step start hr hq

theorem firstHaltingStage_iff (step : Step C) (start : C) (limit r : Nat) :
    firstHaltingStage step start limit = some r ↔
      r ≤ limit ∧ HaltsIn step start r := by
  constructor
  · intro h
    obtain ⟨hlt, htest, hmin⟩ := (firstCode_eq_some_iff _ _ _).mp h
    obtain ⟨t, htr, ht⟩ := (haltingTest_iff step start r).mp htest
    have heq : t = r := by
      by_cases heq : t = r
      · exact heq
      · have hfalse := hmin t (by omega)
        have htrue := (haltingTest_iff step start t).mpr ⟨t, by omega, ht⟩
        rw [htrue] at hfalse
        contradiction
    exact ⟨by omega, heq ▸ ht⟩
  · rintro ⟨hlt, hr⟩
    exact firstHaltingStage_of_haltsIn step start limit r hr hlt

/-- The previous numerical slowdown is now fed with bounded machine execution
tests, rather than unclocked runs of a possibly expensive proof checker. -/
def clockedDelay (step : Step C) (start : C) (n : Nat) : Nat :=
  slowTime (haltingTest step start) n

theorem clockedDelay_eq_after_halt (step : Step C) (start : C)
    (r n : Nat) (hr : HaltsIn step start r) (hn : r ≤ n) :
    clockedDelay step start n = (n + 2) ^ (r + 1) := by
  have hf := firstHaltingStage_of_haltsIn step start n r hr hn
  simp only [clockedDelay, slowTime, firstHaltingStage] at *
  rw [hf]

theorem clockedDelay_eq_before_halt (step : Step C) (start : C)
    (r n : Nat) (hr : HaltsIn step start r) (hn : n < r) :
    clockedDelay step start n = 1 := by
  apply slowTime_before_hit (haltingTest step start) r n
  · exact ⟨(haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩,
      fun q hq => haltingTest_before step start hr hq⟩
  · exact hn

theorem clockedDelay_polynomial (step : Step C) (start : C) :
    ∃ c k, ∀ n, clockedDelay step start n ≤ c * (n + 1) ^ k :=
  slowTime_has_polynomial (haltingTest step start)

/-- A specific bound forces a halting search to halt at a bounded early stage.
There is no assumption about the cost of proof-code checking here. -/
theorem clocked_bound_forces_early_halt (step : Step C) (start : C)
    (c k r : Nat)
    (hbound : ∀ n, clockedDelay step start n ≤ c * (n + 1) ^ k)
    (hr : HaltsIn step start r) : r < k := by
  apply polynomial_bound_forces_small_hit (haltingTest step start) c k r hbound
  exact ⟨(haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩,
    fun q hq => haltingTest_before step start hr hq⟩

theorem clocked_bound_and_finite_checks_exclude_halting
    (step : Step C) (start : C) (c k : Nat)
    (hbound : ∀ n, clockedDelay step start n ≤ c * (n + 1) ^ k)
    (hchecks : ∀ r < k, haltingTest step start r = false) :
    ¬ ∃ r, HaltsIn step start r := by
  rintro ⟨r, hr⟩
  have hlt := clocked_bound_forces_early_halt step start c k r hbound hr
  have hfalse := hchecks r hlt
  have htrue := (haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩
  rw [htrue] at hfalse
  contradiction

/-! ## A concrete finite-control register-machine language -/

inductive Instruction (labels registers : Nat) where
  | halt
  | inc (reg : Fin registers) (next : Fin labels)
  | decJump (reg : Fin registers) (ifZero ifPositive : Fin labels)
  deriving DecidableEq, Repr

structure RegisterConfig (labels registers : Nat) where
  pc : Fin labels
  values : Fin registers → Nat

abbrev Program (labels registers : Nat) := Fin labels → Instruction labels registers

def registerStep {labels registers : Nat} (p : Program labels registers)
    (c : RegisterConfig labels registers) : Option (RegisterConfig labels registers) :=
  match p c.pc with
  | .halt => none
  | .inc r next => some ⟨next, fun i => if i = r then c.values i + 1 else c.values i⟩
  | .decJump r ifZero ifPositive =>
      if c.values r = 0 then some ⟨ifZero, c.values⟩
      else some ⟨ifPositive, fun i => if i = r then c.values i - 1 else c.values i⟩

/-- A concrete two-instruction program: decrement register zero until zero,
then jump to the halt instruction. The zero test/jump costs one transition. -/
def countdownProgram : Program 2 1 :=
  fun pc => if pc = 0 then .decJump 0 1 0 else .halt

def countdownStart (n : Nat) : RegisterConfig 2 1 := ⟨0, fun _ => n⟩
def countdownHalt : RegisterConfig 2 1 := ⟨1, fun _ => 0⟩

theorem countdown_step_succ (n : Nat) :
    registerStep countdownProgram (countdownStart (n + 1)) = some (countdownStart n) := by
  simp [registerStep, countdownProgram, countdownStart]
  congr 2
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  simp [hi]

theorem countdown_step_zero :
    registerStep countdownProgram (countdownStart 0) = some countdownHalt := by
  rfl

theorem countdown_halted : registerStep countdownProgram countdownHalt = none := by rfl

/-- An actual operational runtime theorem for the specified counter machine.
This does not include the separate work of computing the initial counter. -/
theorem countdown_executes (n : Nat) :
    Executes (registerStep countdownProgram) (countdownStart n) (n + 1) countdownHalt := by
  induction n with
  | zero => exact Executes.next countdown_step_zero (Executes.refl _)
  | succ n ih => exact Executes.next (countdown_step_succ n) ih

theorem countdown_haltsIn (n : Nat) :
    HaltsIn (registerStep countdownProgram) (countdownStart n) (n + 1) :=
  ⟨countdownHalt, countdown_executes n, countdown_halted⟩

theorem countdown_runtime_unique (n t : Nat)
    (h : HaltsIn (registerStep countdownProgram) (countdownStart n) t) : t = n + 1 :=
  haltsIn_unique _ _ h (countdown_haltsIn n)

/-- A finite clock really simulates at most that many register transitions. -/
theorem register_clock_transitions_le {labels registers : Nat}
    (p : Program labels registers) (start : RegisterConfig labels registers) (clock : Nat) :
    (run (registerStep p) clock start).2 ≤ clock := run_count_le _ _ _

example : haltingTest (registerStep countdownProgram) (countdownStart 3) 3 = false := by decide
example : haltingTest (registerStep countdownProgram) (countdownStart 3) 4 = true := by decide
example : firstHaltingStage (registerStep countdownProgram) (countdownStart 3) 8 = some 4 := by decide

end PNP.ClockedSearch
