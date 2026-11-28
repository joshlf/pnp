import PNP.FiniteSearch

/-!
# Operational bounded simulation and the clocked slowdown

This module defines a generic deterministic transition semantics (`Step`,
`Executes`, `HaltsIn`, and bounded `run`) that counts actual transitions of any
specified transition function, connects bounded halting tests (`haltingTest`,
`firstHaltingStage`) to the polynomial-slowdown analysis in `PNP.FiniteSearch`
(`clockedDelay`), and provides a concrete finite-control register machine
language (`Instruction`, `RegisterConfig`, `registerStep`, `countdownProgram`)
with exact transition counts.

Scope note: the `clockedDelay` and polynomial-bound lemmas operate on the
numerical slowdown function driven by `haltingTest`; they do not equate a
numerical expression with the running time of an encoded Turing machine.
`countdownProgram` is a concrete operational machine, while computing its
initial register value or implementing a PA proof-search machine remain
separate obligations.
-/

namespace PNP.ClockedSearch

open PNP.FiniteSearch

variable {C : Type}

/-- Deterministic single-step transition relation on configurations `C`;
returning `none` marks a halting configuration. -/
abbrev Step (C : Type) := C → Option C

/-- Exact multi-step transition judgment: `Executes step c t final` holds iff
starting from `c` and applying `step` exactly `t` times (without halting early)
reaches `final`. -/
inductive Executes (step : Step C) : C → Nat → C → Prop where
  -- Zero transitions leave any configuration unchanged.
  | refl (c : C) : Executes step c 0 c
  -- One non-halting transition `step c = some c'` followed by `t` transitions
  -- from `c'` to `final` yields a `(t + 1)`-step trace.
  | next {c c' final : C} {t : Nat} :
      step c = some c' → Executes step c' t final → Executes step c (t + 1) final

/-- `HaltsIn step start t` means `start` reaches a halting configuration
(`step final = none`) in exactly `t` transitions. -/
def HaltsIn (step : Step C) (start : C) (t : Nat) : Prop :=
  ∃ final, Executes step start t final ∧ step final = none

/-- Execute at most `fuel` transitions from `c`, returning the reached
configuration together with the exact number of transitions taken. Once a
halting configuration (`step c = none`) is reached, no further steps are counted. -/
def run (step : Step C) : Nat → C → C × Nat
  | 0, c => (c, 0)
  | fuel + 1, c =>
      match step c with
      | none => (c, 0)
      | some c' => let r := run step fuel c'; (r.1, r.2 + 1)

/-- Bounded execution never charges more transitions than the supplied `fuel`. -/
theorem run_count_le (step : Step C) (fuel : Nat) (start : C) :
    (run step fuel start).2 ≤ fuel := by
  induction fuel generalizing start with
  | zero => simp [run]
  | succ fuel ih =>
      cases hs : step start with
      | none => simp [run, hs]
      | some c => simpa [run, hs] using Nat.succ_le_succ (ih c)

/-- The configuration and step count returned by `run step fuel start` always
form a valid `Executes` derivation. -/
theorem run_executes (step : Step C) (fuel : Nat) (start : C) :
    Executes step start (run step fuel start).2 (run step fuel start).1 := by
  induction fuel generalizing start with
  | zero => exact Executes.refl start
  | succ fuel ih =>
      cases hs : step start with
      | none => simpa [run, hs] using Executes.refl (step := step) start
      | some c => simpa [run, hs] using Executes.next hs (ih c)

/-- Running from an already-halted configuration takes `0` transitions for any
fuel budget. -/
theorem run_of_halted (step : Step C) (start : C) (fuel : Nat)
    (h : step start = none) : run step fuel start = (start, 0) := by
  cases fuel <;> simp [run, h]

/-- If `start` reaches a halting configuration `final` in `t` steps, then `run`
with any fuel `≥ t` returns `(final, t)` exactly. -/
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

/-- Deterministic transition systems have a unique halting time: if `start`
halts in both `t` and `u` steps, then `t = u`. -/
theorem haltsIn_unique (step : Step C) (start : C) {t u : Nat}
    (ht : HaltsIn step start t) (hu : HaltsIn step start u) : t = u := by
  obtain ⟨a, ha, hhaltA⟩ := ht
  obtain ⟨b, hb, hhaltB⟩ := hu
  have hra := run_of_executes_to_halt step ha hhaltA (t + u) (by omega)
  have hrb := run_of_executes_to_halt step hb hhaltB (t + u) (by omega)
  have heq := hra.symm.trans hrb
  exact congrArg Prod.snd heq

/-- Boolean bounded halting predicate: `true` iff `start` reaches a halting
configuration within at most `fuel` transitions. -/
def haltingTest (step : Step C) (start : C) (fuel : Nat) : Bool :=
  (step (run step fuel start).1).isNone

/-- Exact specification of `haltingTest`: `haltingTest step start fuel = true`
iff `start` halts in some `t ≤ fuel` transitions. -/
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

/-- Monotonicity of `haltingTest` in the fuel budget: halting by step `m`
implies halting by any larger budget `n ≥ m`. -/
theorem haltingTest_mono (step : Step C) (start : C) {m n : Nat}
    (hmn : m ≤ n) (hm : haltingTest step start m = true) :
    haltingTest step start n = true := by
  obtain ⟨t, htm, ht⟩ := (haltingTest_iff step start m).mp hm
  exact (haltingTest_iff step start n).mpr ⟨t, by omega, ht⟩

/-- Before the unique halting time `r` (`n < r`), `haltingTest` returns `false`. -/
theorem haltingTest_before (step : Step C) (start : C) {r n : Nat}
    (hr : HaltsIn step start r) (hn : n < r) : haltingTest step start n = false := by
  cases ht : haltingTest step start n with
  | false => rfl
  | true =>
      obtain ⟨t, htn, hh⟩ := (haltingTest_iff step start n).mp ht
      have := haltsIn_unique step start hr hh
      omega

/-- Searches `0, 1, ..., limit` for the smallest step count at which `start`
has halted, via `PNP.FiniteSearch.firstCode`. -/
def firstHaltingStage (step : Step C) (start : C) (limit : Nat) : Option Nat :=
  firstCode (haltingTest step start) (limit + 1)

/-- If `start` halts in `r ≤ limit` steps, `firstHaltingStage` returns `some r`. -/
theorem firstHaltingStage_of_haltsIn (step : Step C) (start : C)
    (limit r : Nat) (hr : HaltsIn step start r) (hlt : r ≤ limit) :
    firstHaltingStage step start limit = some r := by
  apply (firstCode_eq_some_iff _ _ _).mpr
  refine ⟨by omega, (haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩, ?_⟩
  exact fun q hq => haltingTest_before step start hr hq

/-- Characterization of `firstHaltingStage`: it returns `some r` iff `r ≤ limit`
and `start` halts in exactly `r` transitions. -/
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

/-- Numerical slowdown `PNP.FiniteSearch.slowTime` driven by bounded transition
halting tests `haltingTest step start`, rather than unclocked proof checking. -/
def clockedDelay (step : Step C) (start : C) (n : Nat) : Nat :=
  slowTime (haltingTest step start) n

/-- Once `n` reaches or exceeds the halting time `r`, `clockedDelay` equals
`(n + 2) ^ (r + 1)`. -/
theorem clockedDelay_eq_after_halt (step : Step C) (start : C)
    (r n : Nat) (hr : HaltsIn step start r) (hn : r ≤ n) :
    clockedDelay step start n = (n + 2) ^ (r + 1) := by
  have hf := firstHaltingStage_of_haltsIn step start n r hr hn
  simp only [clockedDelay, slowTime, firstHaltingStage] at *
  rw [hf]

/-- For every `n < r` prior to the halting time `r`, `clockedDelay` stays `1`. -/
theorem clockedDelay_eq_before_halt (step : Step C) (start : C)
    (r n : Nat) (hr : HaltsIn step start r) (hn : n < r) :
    clockedDelay step start n = 1 := by
  apply slowTime_before_hit (haltingTest step start) r n
  · exact ⟨(haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩,
      fun q hq => haltingTest_before step start hr hq⟩
  · exact hn

/-- Classically, `clockedDelay step start` is always polynomially bounded
(constant `1` if `start` never halts, or degree `r + 1` if it halts at `r`). -/
theorem clockedDelay_polynomial (step : Step C) (start : C) :
    ∃ c k, ∀ n, clockedDelay step start n ≤ c * (n + 1) ^ k :=
  slowTime_has_polynomial (haltingTest step start)

/-- Any explicit degree-`k` polynomial upper bound `c * (n + 1)^k` on
`clockedDelay` forces a halting computation to halt strictly before stage `k`
(`r < k`), with no assumptions about the cost of proof-code checking. -/
theorem clocked_bound_forces_early_halt (step : Step C) (start : C)
    (c k r : Nat)
    (hbound : ∀ n, clockedDelay step start n ≤ c * (n + 1) ^ k)
    (hr : HaltsIn step start r) : r < k := by
  apply polynomial_bound_forces_small_hit (haltingTest step start) c k r hbound
  exact ⟨(haltingTest_iff step start r).mpr ⟨r, by omega, hr⟩,
    fun q hq => haltingTest_before step start hr hq⟩

/-- Combining a degree-`k` polynomial bound on `clockedDelay` with finite
negative checks `haltingTest step start r = false` for all `r < k` rules out
halting at any step count. -/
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

/-- Instruction set for a finite-control counter/register machine with
`labels` program locations and `registers` natural-number registers. -/
inductive Instruction (labels registers : Nat) where
  -- Terminate execution.
  | halt
  -- Increment `reg` by `1` and jump to `next`.
  | inc (reg : Fin registers) (next : Fin labels)
  -- If `reg = 0`, jump to `ifZero`; otherwise decrement `reg` by `1` and jump
  -- to `ifPositive`.
  | decJump (reg : Fin registers) (ifZero ifPositive : Fin labels)
  deriving DecidableEq, Repr

/-- Instantaneous configuration of a register machine: program counter `pc`
and register assignment `values`. -/
structure RegisterConfig (labels registers : Nat) where
  -- Current instruction pointer.
  pc : Fin labels
  -- Current natural-number contents of each register.
  values : Fin registers → Nat

/-- A register-machine program maps each label to an `Instruction`. -/
abbrev Program (labels registers : Nat) := Fin labels → Instruction labels registers

/-- Single-step transition semantics for register-machine program `p`. -/
def registerStep {labels registers : Nat} (p : Program labels registers)
    (c : RegisterConfig labels registers) : Option (RegisterConfig labels registers) :=
  match p c.pc with
  | .halt => none
  | .inc r next => some ⟨next, fun i => if i = r then c.values i + 1 else c.values i⟩
  | .decJump r ifZero ifPositive =>
      if c.values r = 0 then some ⟨ifZero, c.values⟩
      else some ⟨ifPositive, fun i => if i = r then c.values i - 1 else c.values i⟩

/-- Concrete two-instruction countdown program: label `0` decrements register
`0` until it hits zero and then jumps to label `1` (`halt`). The final zero
test and jump costs one transition. -/
def countdownProgram : Program 2 1 :=
  fun pc => if pc = 0 then .decJump 0 1 0 else .halt

/-- Initial configuration of `countdownProgram` with register `0` set to `n`. -/
def countdownStart (n : Nat) : RegisterConfig 2 1 := ⟨0, fun _ => n⟩
/-- Terminal configuration of `countdownProgram` at label `1` with register `0`
equal to `0`. -/
def countdownHalt : RegisterConfig 2 1 := ⟨1, fun _ => 0⟩

/-- On a positive counter `n + 1`, one transition of `countdownProgram`
decrements register `0` to `n` and loops at label `0`. -/
theorem countdown_step_succ (n : Nat) :
    registerStep countdownProgram (countdownStart (n + 1)) = some (countdownStart n) := by
  simp [registerStep, countdownProgram, countdownStart]
  congr 2
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  simp [hi]

/-- On counter `0`, one transition jumps to `countdownHalt`. -/
theorem countdown_step_zero :
    registerStep countdownProgram (countdownStart 0) = some countdownHalt := by
  rfl

/-- `countdownHalt` is a halting configuration of `countdownProgram`. -/
theorem countdown_halted : registerStep countdownProgram countdownHalt = none := by rfl

/-- Operational trace theorem: starting with register `0` holding `n`,
`countdownProgram` reaches `countdownHalt` in exactly `n + 1` register steps.
This counts only the countdown loop, not any separate work to compute `n`. -/
theorem countdown_executes (n : Nat) :
    Executes (registerStep countdownProgram) (countdownStart n) (n + 1) countdownHalt := by
  induction n with
  | zero => exact Executes.next countdown_step_zero (Executes.refl _)
  | succ n ih => exact Executes.next (countdown_step_succ n) ih

/-- `countdownProgram` halts from `countdownStart n` in `n + 1` steps. -/
theorem countdown_haltsIn (n : Nat) :
    HaltsIn (registerStep countdownProgram) (countdownStart n) (n + 1) :=
  ⟨countdownHalt, countdown_executes n, countdown_halted⟩

/-- Uniqueness of `countdownProgram`'s runtime: any halting time `t` from
`countdownStart n` equals `n + 1`. -/
theorem countdown_runtime_unique (n t : Nat)
    (h : HaltsIn (registerStep countdownProgram) (countdownStart n) t) : t = n + 1 :=
  haltsIn_unique _ _ h (countdown_haltsIn n)

/-- Running any register-machine program with step budget `clock` executes at
most `clock` transitions. -/
theorem register_clock_transitions_le {labels registers : Nat}
    (p : Program labels registers) (start : RegisterConfig labels registers) (clock : Nat) :
    (run (registerStep p) clock start).2 ≤ clock := run_count_le _ _ _

example : haltingTest (registerStep countdownProgram) (countdownStart 3) 3 = false := by decide
example : haltingTest (registerStep countdownProgram) (countdownStart 3) 4 = true := by decide
example : firstHaltingStage (registerStep countdownProgram) (countdownStart 3) 8 = some 4 := by decide

end PNP.ClockedSearch
