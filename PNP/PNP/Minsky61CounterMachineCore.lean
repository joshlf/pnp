/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun

/-!
# Minsky (1961) Counter Machines and the `k`-Counter to `2`-Counter Simulation

This module formalizes concrete `k`-counter Minsky register machines (`MinskyMachine k`),
their deterministic single-step and multi-step execution semantics, the explicit `2`-counter
specialization (`Minsky2CM`), and Marvin Minsky's constructive Gödel-prime encoding theorem
reducing arbitrary `k`-counter machines to `2`-counter machines (Marvin L. Minsky,
*Recursive Unsolvability of Post's Problem of "Tag" and other Topics in Theory of Turing
Machines*, The Annals of Mathematics 74(3):437–455, 1961, `doi:10.2307/1970290`, Section 2).

## Main Components

1. **Generic Deterministic Lockstep Simulation (`detStepN`, `DetHaltsIn`, `det_lockstep_halts_iff`,
   `det_lockstep_halts_exact`):** A reusable determinism and strong-induction meta-framework for
   proving bidirectional halting and final-state equivalence between deterministic transition
   systems whenever one source step compiles to a positive finite number of target steps.
2. **Concrete `k`-Counter Machines (`MinskyInstr`, `MinskyMachine`, `MinskyConfig`, `minskyStep`,
   `Minsky2CM`):** Programs are finite lists of `inc r next`, `decJump r nextZero nextSucc`, and
   `halt` instructions acting on `k` natural-number registers `Fin k → ℕ`.
3. **Computable Prime Enumeration and Gödel Encoding (`nthPrime`, `godelEncode`, `godelDecode`):**
   Computable enumeration of distinct primes `p_0 = 2, p_1 = 3, p_2 = 5, ...` encoding register
   states `(c_0, ..., c_{k-1})` as `∏ i, (nthPrime i.val) ^ (regs i)` in a single counter.
4. **Verified `2`-Counter Arithmetic Macros (`mulMacro`, `divTestMacro`):** Compositional
   `2`-counter instruction blocks performing exact multiplication by `p ≥ 1` and exact
   divisibility testing / division with non-destructive remainder restoration for `p ≥ 2`.
5. **Constructive `k`-Counter to `2`-Counter Compiler (`compileKTo2`, `minsky_k_to_2_simulation`):**
   Compiles any `MinskyMachine k` to a `Minsky2CM` with unconditional bidirectional halting
   equivalence and exact decoded register correspondence at halting.
-/

namespace PNP.Minsky61

/-! ## Section 1: Generic Deterministic Transition & Lockstep Simulation Framework -/

/-- Execute a deterministic partial transition function `f` for exactly `t` steps,
returning `none` if `f` halts (`none`) before `t` steps have elapsed. -/
def detStepN {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, a => some a
  | t + 1, a => (f a).bind (detStepN f t)

/-- Zero steps of `detStepN` returns `some a`. -/
@[simp] theorem detStepN_zero {α : Type*} (f : α → Option α) (a : α) :
    detStepN f 0 a = some a := rfl

/-- One step of `detStepN` agrees with `f`. -/
@[simp] theorem detStepN_one {α : Type*} (f : α → Option α) (a : α) :
    detStepN f 1 a = f a := by
  simp only [detStepN]
  cases f a <;> rfl

/-- Unfolding `detStepN` at `t + 1`. -/
theorem detStepN_succ {α : Type*} (f : α → Option α) (t : ℕ) (a : α) :
    detStepN f (t + 1) a = (f a).bind (detStepN f t) := rfl

/-- Multi-step execution composes additively: `t₁ + t₂` steps equal `t₁` steps followed by
`t₂` steps. -/
theorem detStepN_add {α : Type*} (f : α → Option α) (t₁ t₂ : ℕ) (a : α) :
    detStepN f (t₁ + t₂) a = (detStepN f t₁ a).bind (detStepN f t₂) := by
  induction t₁ generalizing a with
  | zero => simp [detStepN]
  | succ t₁ ih =>
    rw [Nat.succ_add, detStepN_succ, detStepN_succ]
    cases hfa : f a with
    | none => rfl
    | some a' => exact ih a'

/-- If `detStepN f t₁ a = some a₁` and `detStepN f t₂ a₁ = some a₂`, then
`detStepN f (t₁ + t₂) a = some a₂`. -/
theorem detStepN_trans {α : Type*} {f : α → Option α} {t₁ t₂ : ℕ} {a a₁ a₂ : α}
    (h₁ : detStepN f t₁ a = some a₁) (h₂ : detStepN f t₂ a₁ = some a₂) :
    detStepN f (t₁ + t₂) a = some a₂ := by
  rw [detStepN_add, h₁]
  exact h₂

/-- Exact halting predicate: `f` reaches `a_end` in `t` steps from `a`, and `a_end` is halted. -/
def DetHaltsIn {α : Type*} (f : α → Option α) (t : ℕ) (a a_end : α) : Prop :=
  detStepN f t a = some a_end ∧ f a_end = none

/-- Existential halting predicate: `f` halts in finitely many steps from `a`. -/
def DetHaltsFrom {α : Type*} (f : α → Option α) (a : α) : Prop :=
  ∃ t a_end, DetHaltsIn f t a a_end

/-- If `f` halts at time `t`, then `detStepN f t' a = none` for every strictly larger time `t' > t`. -/
theorem detStepN_none_of_haltsIn_lt {α : Type*} {f : α → Option α} {t t' : ℕ} {a a_end : α}
    (hHalt : DetHaltsIn f t a a_end) (hlt : t < t') : detStepN f t' a = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show t + d + 1 = t + (d + 1) by omega, detStepN_add, hHalt.1]
  simp only [Option.bind_some, detStepN_succ, hHalt.2, Option.bind_none]

/-- If `f` can take `t₁` steps from `a` and halts at time `t`, then `t₁ ≤ t`. -/
theorem le_of_detStepN_some_of_haltsIn {α : Type*} {f : α → Option α} {t₁ t : ℕ}
    {a a₁ a_end : α} (hStep : detStepN f t₁ a = some a₁) (hHalt : DetHaltsIn f t a a_end) :
    t₁ ≤ t := by
  by_contra hgt
  have hlt : t < t₁ := Nat.lt_of_not_ge hgt
  have hnone := detStepN_none_of_haltsIn_lt hHalt hlt
  rw [hStep] at hnone
  cases hnone

/-- Deterministic uniqueness of halting time and terminal configuration. -/
theorem detHaltsIn_unique {α : Type*} {f : α → Option α} {t₁ t₂ : ℕ} {a a₁ a₂ : α}
    (h₁ : DetHaltsIn f t₁ a a₁) (h₂ : DetHaltsIn f t₂ a a₂) : t₁ = t₂ ∧ a₁ = a₂ := by
  have hle₁ : t₁ ≤ t₂ := le_of_detStepN_some_of_haltsIn h₁.1 h₂
  have hle₂ : t₂ ≤ t₁ := le_of_detStepN_some_of_haltsIn h₂.1 h₁
  have ht : t₁ = t₂ := Nat.le_antisymm hle₁ hle₂
  subst ht
  have heq : some a₁ = some a₂ := h₁.1.symm.trans h₂.1
  exact ⟨rfl, Option.some.inj heq⟩

/-- Generic bidirectional lockstep simulation theorem (halting equivalence):
if halted source states map to halting target states and every single source step maps to a
positive finite number of target steps, then halting from `a` is equivalent to halting from
`enc a`. -/
theorem det_lockstep_halts_iff {α β : Type*} (f : α → Option α) (g : β → Option β)
    (enc : α → β)
    (hHalt : ∀ a, f a = none → DetHaltsFrom g (enc a))
    (hStep : ∀ a a', f a = some a' → ∃ t > 0, detStepN g t (enc a) = some (enc a')) :
    ∀ a, DetHaltsFrom f a ↔ DetHaltsFrom g (enc a) := by
  intro a
  constructor
  · rintro ⟨n, a_end, hn, hend⟩
    induction n generalizing a with
    | zero =>
      simp only [detStepN_zero, Option.some.injEq] at hn
      subst hn
      exact hHalt a hend
    | succ n ih =>
      rw [detStepN_succ] at hn
      cases hfa : f a with
      | none => rw [hfa] at hn; cases hn
      | some a' =>
        rw [hfa, Option.bind_some] at hn
        obtain ⟨t₁, _, ht₁⟩ := hStep a a' hfa
        obtain ⟨t₂, b_end, ht₂, hbend⟩ := ih a' hn
        exact ⟨t₁ + t₂, b_end, detStepN_trans ht₁ ht₂, hbend⟩
  · rintro ⟨t, b_end, ht, hbend⟩
    induction t using Nat.strong_induction_on generalizing a with
    | h t ih =>
      cases hfa : f a with
      | none => exact ⟨0, a, rfl, hfa⟩
      | some a' =>
        obtain ⟨t₁, ht₁pos, ht₁⟩ := hStep a a' hfa
        have hle : t₁ ≤ t := le_of_detStepN_some_of_haltsIn ht₁ ⟨ht, hbend⟩
        have hrem : detStepN g (t - t₁) (enc a') = some b_end := by
          have hadd : detStepN g (t₁ + (t - t₁)) (enc a) = some b_end := by
            rwa [Nat.add_sub_of_le hle]
          rw [detStepN_add, ht₁, Option.bind_some] at hadd
          exact hadd
        have hlt : t - t₁ < t := Nat.sub_lt (Nat.lt_of_lt_of_le ht₁pos hle) ht₁pos
        obtain ⟨n, a_end, hn, hend⟩ := ih (t - t₁) hlt a' hrem
        refine ⟨n + 1, a_end, ?_, hend⟩
        rw [detStepN_succ, hfa, Option.bind_some]
        exact hn

/-- Exact terminal-state lockstep simulation theorem: when halted source states map to already
halted target states, target halting produces precisely the encoded terminal source state. -/
theorem det_lockstep_halts_exact {α β : Type*} (f : α → Option α) (g : β → Option β)
    (enc : α → β)
    (hHaltExact : ∀ a, f a = none → g (enc a) = none)
    (hStep : ∀ a a', f a = some a' → ∃ t > 0, detStepN g t (enc a) = some (enc a')) :
    (∀ n a a_end, DetHaltsIn f n a a_end → ∃ t, DetHaltsIn g t (enc a) (enc a_end)) ∧
    (∀ t a b_end, DetHaltsIn g t (enc a) b_end →
      ∃ n a_end, DetHaltsIn f n a a_end ∧ b_end = enc a_end) := by
  constructor
  · intro n a a_end ⟨hn, hend⟩
    induction n generalizing a with
    | zero =>
      simp only [detStepN_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨0, rfl, hHaltExact a hend⟩
    | succ n ih =>
      rw [detStepN_succ] at hn
      cases hfa : f a with
      | none => rw [hfa] at hn; cases hn
      | some a' =>
        rw [hfa, Option.bind_some] at hn
        obtain ⟨t₁, _, ht₁⟩ := hStep a a' hfa
        obtain ⟨t₂, ht₂, hbend⟩ := ih a' hn
        exact ⟨t₁ + t₂, detStepN_trans ht₁ ht₂, hbend⟩
  · intro t a b_end ⟨ht, hbend⟩
    induction t using Nat.strong_induction_on generalizing a with
    | h t ih =>
      cases hfa : f a with
      | none =>
        have h0 : DetHaltsIn g 0 (enc a) (enc a) := ⟨rfl, hHaltExact a hfa⟩
        have ⟨_, heq⟩ := detHaltsIn_unique ⟨ht, hbend⟩ h0
        exact ⟨0, a, ⟨rfl, hfa⟩, heq⟩
      | some a' =>
        obtain ⟨t₁, ht₁pos, ht₁⟩ := hStep a a' hfa
        have hle : t₁ ≤ t := le_of_detStepN_some_of_haltsIn ht₁ ⟨ht, hbend⟩
        have hrem : detStepN g (t - t₁) (enc a') = some b_end := by
          have hadd : detStepN g (t₁ + (t - t₁)) (enc a) = some b_end := by
            rwa [Nat.add_sub_of_le hle]
          rw [detStepN_add, ht₁, Option.bind_some] at hadd
          exact hadd
        have hlt : t - t₁ < t := Nat.sub_lt (Nat.lt_of_lt_of_le ht₁pos hle) ht₁pos
        obtain ⟨n, a_end, ⟨hn, hend⟩, heq⟩ := ih (t - t₁) hlt a' hrem
        refine ⟨n + 1, a_end, ⟨?_, hend⟩, heq⟩
        rw [detStepN_succ, hfa, Option.bind_some]
        exact hn

/-! ## Section 2: Concrete `k`-Counter Minsky Register Machines -/

/-- Instruction set of a `k`-counter Minsky register machine. -/
inductive MinskyInstr (k : ℕ) : Type
  | inc (r : Fin k) (next : ℕ)
  | decJump (r : Fin k) (nextZero nextSucc : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- A concrete `k`-counter Minsky machine specified by a finite list of instructions. -/
structure MinskyMachine (k : ℕ) : Type where
  prog : List (MinskyInstr k)
  deriving DecidableEq, Repr

/-- Instantaneous configuration of a `k`-counter Minsky machine: program counter and
`k` natural-number register values. -/
structure MinskyConfig (k : ℕ) : Type where
  pc : ℕ
  regs : Fin k → ℕ

/-- Extensionality principle for `MinskyConfig`. -/
@[ext] theorem MinskyConfig.ext {k : ℕ} {c₁ c₂ : MinskyConfig k}
    (hpc : c₁.pc = c₂.pc) (hregs : ∀ r, c₁.regs r = c₂.regs r) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only at hpc hregs
  subst hpc
  exact congrArg _ (funext hregs)

/-- All-zero starting configuration at `pc = 0`. -/
def zeroConfig (k : ℕ) : MinskyConfig k :=
  ⟨0, fun _ => 0⟩

/-- Standard single-input initial configuration placing `input` in register `0` (when `k > 0`)
and `0` in all other registers, with `pc = 0`. -/
def initConfig (k : ℕ) (input : ℕ) : MinskyConfig k :=
  ⟨0, fun r => if r.val = 0 then input else 0⟩

/-- Deterministic single-step transition of a `k`-counter Minsky machine. Out-of-bounds
program counters and `.halt` instructions return `none`. -/
def minskyStep {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k) : Option (MinskyConfig k) :=
  match M.prog[c.pc]? with
  | none => none
  | some .halt => none
  | some (.inc r next) =>
    some ⟨next, Function.update c.regs r (c.regs r + 1)⟩
  | some (.decJump r nextZero nextSucc) =>
    if c.regs r = 0 then
      some ⟨nextZero, c.regs⟩
    else
      some ⟨nextSucc, Function.update c.regs r (c.regs r - 1)⟩

/-- Multi-step execution of a `k`-counter Minsky machine for exactly `t` steps. -/
def minskyStepN {k : ℕ} (M : MinskyMachine k) (t : ℕ) (c : MinskyConfig k) :
    Option (MinskyConfig k) :=
  detStepN (minskyStep M) t c

/-- `M` halts in exactly `t` steps from `c` at terminal configuration `c_end`. -/
def MinskyHaltsIn {k : ℕ} (M : MinskyMachine k) (t : ℕ) (c c_end : MinskyConfig k) : Prop :=
  DetHaltsIn (minskyStep M) t c c_end

/-- `M` halts in finitely many steps from `c`. -/
def MinskyHaltsFrom {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k) : Prop :=
  DetHaltsFrom (minskyStep M) c

/-- `M` halts from `c` with output value `v` in register `r_out`. -/
def MinskyHaltsWithOutput {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k)
    (r_out : Fin k) (v : ℕ) : Prop :=
  ∃ t c_end, MinskyHaltsIn M t c c_end ∧ c_end.regs r_out = v

/-- Language acceptance (semi-decidability): `M` accepts `n : ℕ` iff it halts from
`initConfig k n`. -/
def MinskyAccepts {k : ℕ} (M : MinskyMachine k) (n : ℕ) : Prop :=
  MinskyHaltsFrom M (initConfig k n)

/-- Uniqueness of halting time and final configuration for Minsky machines. -/
theorem minskyHaltsIn_unique {k : ℕ} {M : MinskyMachine k} {t₁ t₂ : ℕ}
    {c c₁ c₂ : MinskyConfig k}
    (h₁ : MinskyHaltsIn M t₁ c c₁) (h₂ : MinskyHaltsIn M t₂ c c₂) :
    t₁ = t₂ ∧ c₁ = c₂ :=
  detHaltsIn_unique h₁ h₂

/-- Uniqueness of halting output value for Minsky machines. -/
theorem minskyHaltsWithOutput_unique {k : ℕ} {M : MinskyMachine k} {c : MinskyConfig k}
    {r_out : Fin k} {v₁ v₂ : ℕ}
    (h₁ : MinskyHaltsWithOutput M c r_out v₁) (h₂ : MinskyHaltsWithOutput M c r_out v₂) :
    v₁ = v₂ := by
  obtain ⟨t₁, c₁, ht₁, hv₁⟩ := h₁
  obtain ⟨t₂, c₂, ht₂, hv₂⟩ := h₂
  obtain ⟨_, rfl⟩ := minskyHaltsIn_unique ht₁ ht₂
  exact hv₁.symm.trans hv₂

/-- Explicit `2`-counter Minsky machine abbreviation. -/
abbrev Minsky2CM := MinskyMachine 2

/-- Explicit `2`-counter Minsky configuration abbreviation. -/
abbrev Minsky2Config := MinskyConfig 2

/-- Construct a `2`-counter configuration from `(pc, c0, c1)`. -/
def mkCfg2 (pc c0 c1 : ℕ) : Minsky2Config :=
  ⟨pc, fun r => if r.val = 0 then c0 else c1⟩

/-- Register `0` of `mkCfg2 pc c0 c1` is `c0`. -/
@[simp] theorem mkCfg2_regs_zero (pc c0 c1 : ℕ) : (mkCfg2 pc c0 c1).regs 0 = c0 := rfl

/-- Register `1` of `mkCfg2 pc c0 c1` is `c1`. -/
@[simp] theorem mkCfg2_regs_one (pc c0 c1 : ℕ) : (mkCfg2 pc c0 c1).regs 1 = c1 := rfl

/-- Every `Minsky2Config` equals `mkCfg2 c.pc (c.regs 0) (c.regs 1)`. -/
theorem minsky2Config_eq_mkCfg2 (c : Minsky2Config) :
    c = mkCfg2 c.pc (c.regs 0) (c.regs 1) := by
  ext r
  · rfl
  · fin_cases r <;> rfl

/-- Convenience `2`-counter instruction: increment counter `0` and jump to `next`. -/
def inc0 (next : ℕ) : MinskyInstr 2 := .inc 0 next

/-- Convenience `2`-counter instruction: increment counter `1` and jump to `next`. -/
def inc1 (next : ℕ) : MinskyInstr 2 := .inc 1 next

/-- Convenience `2`-counter instruction: decrement counter `0` or branch on zero. -/
def dec0 (nextZero nextSucc : ℕ) : MinskyInstr 2 := .decJump 0 nextZero nextSucc

/-- Convenience `2`-counter instruction: decrement counter `1` or branch on zero. -/
def dec1 (nextZero nextSucc : ℕ) : MinskyInstr 2 := .decJump 1 nextZero nextSucc

/-- Convenience `2`-counter halt instruction. -/
def halt2 : MinskyInstr 2 := .halt

/-- Updating register `0` of `mkCfg2 pc c0 c1` gives `mkCfg2 pc c0' c1`. -/
theorem update_mkCfg2_zero (pc c0 c1 c0' : ℕ) :
    Function.update (mkCfg2 pc c0 c1).regs 0 c0' = (mkCfg2 pc c0' c1).regs := by
  funext r
  fin_cases r <;> rfl

/-- Updating register `1` of `mkCfg2 pc c0 c1` gives `mkCfg2 pc c0 c1'`. -/
theorem update_mkCfg2_one (pc c0 c1 c1' : ℕ) :
    Function.update (mkCfg2 pc c0 c1).regs 1 c1' = (mkCfg2 pc c0 c1').regs := by
  funext r
  fin_cases r <;> rfl

/-- Generic single-step reduction for `.inc`. -/
theorem minskyStep_inc {k : ℕ} {M : MinskyMachine k} {c : MinskyConfig k}
    {r : Fin k} {next : ℕ} (h : M.prog[c.pc]? = some (.inc r next)) :
    minskyStep M c = some ⟨next, Function.update c.regs r (c.regs r + 1)⟩ := by
  unfold minskyStep; rw [h]

/-- Generic single-step reduction for `.decJump` when register `r` is `0`. -/
theorem minskyStep_decJump_zero {k : ℕ} {M : MinskyMachine k} {c : MinskyConfig k}
    {r : Fin k} {nz ns : ℕ} (h : M.prog[c.pc]? = some (.decJump r nz ns)) (hz : c.regs r = 0) :
    minskyStep M c = some ⟨nz, c.regs⟩ := by
  unfold minskyStep; rw [h]; simp [hz]

/-- Generic single-step reduction for `.decJump` when register `r` is nonzero. -/
theorem minskyStep_decJump_succ {k : ℕ} {M : MinskyMachine k} {c : MinskyConfig k}
    {r : Fin k} {nz ns : ℕ} (h : M.prog[c.pc]? = some (.decJump r nz ns)) (hne : c.regs r ≠ 0) :
    minskyStep M c = some ⟨ns, Function.update c.regs r (c.regs r - 1)⟩ := by
  unfold minskyStep; rw [h]; simp [hne]

/-- Single-step reduction for `inc0`. -/
theorem minskyStep_inc0 {M : Minsky2CM} {pc next c0 c1 : ℕ}
    (h : M.prog[pc]? = some (inc0 next)) :
    minskyStep M (mkCfg2 pc c0 c1) = some (mkCfg2 next (c0 + 1) c1) := by
  rw [minskyStep_inc (c := mkCfg2 pc c0 c1) h]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 2 => by fin_cases r <;> rfl))

/-- Single-step reduction for `inc1`. -/
theorem minskyStep_inc1 {M : Minsky2CM} {pc next c0 c1 : ℕ}
    (h : M.prog[pc]? = some (inc1 next)) :
    minskyStep M (mkCfg2 pc c0 c1) = some (mkCfg2 next c0 (c1 + 1)) := by
  rw [minskyStep_inc (c := mkCfg2 pc c0 c1) h]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 2 => by fin_cases r <;> rfl))

/-- Single-step reduction for `dec0` when counter `0` is `0`. -/
theorem minskyStep_dec0_zero {M : Minsky2CM} {pc nz ns c1 : ℕ}
    (h : M.prog[pc]? = some (dec0 nz ns)) :
    minskyStep M (mkCfg2 pc 0 c1) = some (mkCfg2 nz 0 c1) :=
  minskyStep_decJump_zero (c := mkCfg2 pc 0 c1) h rfl

/-- Single-step reduction for `dec0` when counter `0` is `c0 + 1`. -/
theorem minskyStep_dec0_succ {M : Minsky2CM} {pc nz ns c0 c1 : ℕ}
    (h : M.prog[pc]? = some (dec0 nz ns)) :
    minskyStep M (mkCfg2 pc (c0 + 1) c1) = some (mkCfg2 ns c0 c1) := by
  rw [minskyStep_decJump_succ (c := mkCfg2 pc (c0 + 1) c1) h (Nat.succ_ne_zero c0)]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 2 => by fin_cases r <;> simp [mkCfg2]))

/-- Single-step reduction for `dec1` when counter `1` is `0`. -/
theorem minskyStep_dec1_zero {M : Minsky2CM} {pc nz ns c0 : ℕ}
    (h : M.prog[pc]? = some (dec1 nz ns)) :
    minskyStep M (mkCfg2 pc c0 0) = some (mkCfg2 nz c0 0) :=
  minskyStep_decJump_zero (c := mkCfg2 pc c0 0) h rfl

/-- Single-step reduction for `dec1` when counter `1` is `c1 + 1`. -/
theorem minskyStep_dec1_succ {M : Minsky2CM} {pc nz ns c0 c1 : ℕ}
    (h : M.prog[pc]? = some (dec1 nz ns)) :
    minskyStep M (mkCfg2 pc c0 (c1 + 1)) = some (mkCfg2 ns c0 c1) := by
  rw [minskyStep_decJump_succ (c := mkCfg2 pc c0 (c1 + 1)) h (Nat.succ_ne_zero c1)]
  exact congrArg some (MinskyConfig.ext rfl (fun r : Fin 2 => by fin_cases r <;> simp [mkCfg2]))

/-! ## Section 3: Program Slicing & Compositional Block Containment -/

/-- `BlockContains M base blk` holds when `blk` appears verbatim in `M.prog` starting at `base`. -/
def BlockContains {k : ℕ} (M : MinskyMachine k) (base : ℕ) (blk : List (MinskyInstr k)) : Prop :=
  ∀ j (hj : j < blk.length), M.prog[base + j]? = some blk[j]

/-- Left sub-block extraction from a concatenated block. -/
theorem blockContains_append_left {k : ℕ} {M : MinskyMachine k} {base : ℕ}
    {blk₁ blk₂ : List (MinskyInstr k)} (h : BlockContains M base (blk₁ ++ blk₂)) :
    BlockContains M base blk₁ := by
  intro j hj
  have hlt : j < (blk₁ ++ blk₂).length := by
    rw [List.length_append]; omega
  have hget := h j hlt
  rw [List.getElem_append_left hj] at hget
  exact hget

/-- Right sub-block extraction from a concatenated block. -/
theorem blockContains_append_right {k : ℕ} {M : MinskyMachine k} {base : ℕ}
    {blk₁ blk₂ : List (MinskyInstr k)} (h : BlockContains M base (blk₁ ++ blk₂)) :
    BlockContains M (base + blk₁.length) blk₂ := by
  intro j hj
  have hlt : blk₁.length + j < (blk₁ ++ blk₂).length := by
    rw [List.length_append]; omega
  have hget := h (blk₁.length + j) hlt
  rw [← Nat.add_assoc] at hget
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at hget
  simpa [Nat.add_sub_cancel_left] using hget

/-- Prefix-sum offset of the `i`-th block in a list of blocks. -/
def blockOffset {α : Type*} : List (List α) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | b :: bs, i + 1 => b.length + blockOffset bs i

/-- For `i ≥ blocks.length`, `blockOffset blocks i` equals the total flattened length. -/
theorem blockOffset_eq_flatten_length {α : Type*} (blocks : List (List α)) {i : ℕ}
    (hi : blocks.length ≤ i) :
    blockOffset blocks i = blocks.flatten.length := by
  induction blocks generalizing i with
  | nil => simp [blockOffset]
  | cons b bs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [blockOffset, List.flatten_cons, List.length_append]
      rw [ih (Nat.le_of_succ_le_succ hi)]

/-- Every block `blocks[i]` appears verbatim in `blocks.flatten` at offset `blockOffset blocks i`. -/
theorem blockContains_flatten {k : ℕ} (blocks : List (List (MinskyInstr k)))
    (i : ℕ) (hi : i < blocks.length) :
    BlockContains ⟨blocks.flatten⟩ (blockOffset blocks i) blocks[i] := by
  induction blocks generalizing i with
  | nil => cases hi
  | cons b bs ih =>
    cases i with
    | zero =>
      intro j hj
      simp only [blockOffset, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero] at hj ⊢
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    | succ i =>
      intro j hj
      have hi' : i < bs.length := Nat.lt_of_succ_lt_succ hi
      simp only [blockOffset, List.flatten_cons, List.getElem_cons_succ]
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih i hi' j hj

/-! ## Section 4: Computable Prime Enumeration & Gödel-Prime Register Encoding -/

/-- Bounded computable search for the first prime starting at `k`, given `fuel` steps. -/
def nextPrimeFrom : ℕ → ℕ → ℕ
  | _, 0 => 2
  | k, fuel + 1 => if Nat.Prime k then k else nextPrimeFrom (k + 1) fuel

/-- `nextPrimeFrom k fuel` always returns a prime number. -/
theorem nextPrimeFrom_prime (k fuel : ℕ) : Nat.Prime (nextPrimeFrom k fuel) := by
  induction fuel generalizing k with
  | zero => exact Nat.prime_two
  | succ fuel ih =>
    unfold nextPrimeFrom
    split_ifs with h
    · exact h
    · exact ih (k + 1)

/-- If there is a prime `p` in `[k, k + fuel - 1]`, then `k ≤ nextPrimeFrom k fuel`. -/
theorem le_nextPrimeFrom (k fuel : ℕ) (hex : ∃ p, k ≤ p ∧ p < k + fuel ∧ Nat.Prime p) :
    k ≤ nextPrimeFrom k fuel := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨p, hkp, hlt, _⟩ := hex
    omega
  | succ fuel ih =>
    unfold nextPrimeFrom
    split_ifs with hk
    · exact le_rfl
    · have hex' : ∃ p, k + 1 ≤ p ∧ p < k + 1 + fuel ∧ Nat.Prime p := by
        obtain ⟨p, hkp, hlt, hp⟩ := hex
        have hne : p ≠ k := fun h => hk (h ▸ hp)
        exact ⟨p, by omega, by omega, hp⟩
      exact Nat.le_trans (Nat.le_succ k) (ih (k + 1) hex')

/-- Computable next prime strictly greater than `m`, bounded via Euclid's factorial witness. -/
def nextPrime (m : ℕ) : ℕ :=
  nextPrimeFrom (m + 1) ((m + 1).factorial + 2)

/-- `nextPrime m` is prime. -/
theorem nextPrime_prime (m : ℕ) : Nat.Prime (nextPrime m) :=
  nextPrimeFrom_prime _ _

/-- `nextPrime m` is strictly greater than `m`. -/
theorem lt_nextPrime (m : ℕ) : m < nextPrime m := by
  have hge : m + 1 ≤ nextPrime m := by
    apply le_nextPrimeFrom
    let p := Nat.minFac ((m + 1).factorial + 1)
    have hne1 : (m + 1).factorial + 1 ≠ 1 := by
      have hpos : 0 < (m + 1).factorial := Nat.factorial_pos (m + 1)
      omega
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hge_p : m + 1 ≤ p := by
      by_contra hlt
      have hle : p ≤ m + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hlt)
      have hdvd1 : p ∣ (m + 1).factorial := hp.dvd_factorial.mpr hle
      have hdvd2 : p ∣ (m + 1).factorial + 1 := Nat.minFac_dvd _
      have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd1).mp hdvd2
      exact hp.not_dvd_one hdvd_one
    have hle_p : p ≤ (m + 1).factorial + 1 :=
      Nat.minFac_le (Nat.succ_pos _)
    exact ⟨p, hge_p, by omega, hp⟩
  omega

/-- Computable enumeration of distinct primes: `nthPrime 0 = 2`, `nthPrime 1 = 3`,
`nthPrime 2 = 5`, `nthPrime 3 = 7`, ... -/
def nthPrime : ℕ → ℕ
  | 0 => 2
  | i + 1 => nextPrime (nthPrime i)

/-- Every `nthPrime i` is prime. -/
theorem nthPrime_prime (i : ℕ) : Nat.Prime (nthPrime i) := by
  cases i with
  | zero => exact Nat.prime_two
  | succ i => exact nextPrime_prime (nthPrime i)

/-- Every `nthPrime i` is at least `2`. -/
theorem nthPrime_ge_two (i : ℕ) : 2 ≤ nthPrime i :=
  (nthPrime_prime i).two_le

/-- `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  strictMono_nat_of_lt_succ fun i => lt_nextPrime (nthPrime i)

/-- Distinct indices yield distinct primes. -/
theorem nthPrime_ne {i j : ℕ} (h : i ≠ j) : nthPrime i ≠ nthPrime j :=
  fun heq => h (nthPrime_strictMono.injective heq)

/-- Distinct indices yield coprime primes. -/
theorem nthPrime_coprime {i j : ℕ} (h : i ≠ j) : Nat.Coprime (nthPrime i) (nthPrime j) :=
  (Nat.coprime_primes (nthPrime_prime i) (nthPrime_prime j)).mpr (nthPrime_ne h)

/-- Gödel-prime encoding of a `k`-register tuple: `∏ i : Fin k, (nthPrime i.val) ^ (regs i)`. -/
def godelEncode (k : ℕ) (regs : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, (nthPrime i.val) ^ (regs i)

/-- Gödel-prime decoding of register `r` as the `p_r`-adic valuation (`Nat.factorization`). -/
def godelDecode {k : ℕ} (r : Fin k) (n : ℕ) : ℕ :=
  n.factorization (nthPrime r.val)

/-- Every Gödel-encoded register tuple is strictly positive. -/
theorem godelEncode_pos (k : ℕ) (regs : Fin k → ℕ) : 0 < godelEncode k regs := by
  unfold godelEncode
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (nthPrime_prime i.val).ne_zero)

/-- Encoding the all-zero register tuple yields `1`. -/
@[simp] theorem godelEncode_zero (k : ℕ) : godelEncode k (fun _ => 0) = 1 := by
  simp [godelEncode]

/-- Factor out register `r` from `godelEncode k regs`. -/
theorem godelEncode_split {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) :
    godelEncode k regs =
      (nthPrime r.val) ^ (regs r) *
        ∏ j ∈ Finset.univ.erase r, (nthPrime j.val) ^ (regs j) := by
  unfold godelEncode
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]

/-- The product of the remaining prime powers (`j ≠ r`) is coprime to `nthPrime r.val`. -/
theorem coprime_godelEncode_erase {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) :
    Nat.Coprime (nthPrime r.val)
      (∏ j ∈ Finset.univ.erase r, (nthPrime j.val) ^ (regs j)) := by
  apply Nat.Coprime.prod_right
  intro j hj
  have hne : r.val ≠ j.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq.symm)
  exact (nthPrime_coprime hne).pow_right (regs j)

/-- Updating register `r` to `v` changes only the `r`-th prime factor in `godelEncode`. -/
theorem godelEncode_update_split {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) (v : ℕ) :
    godelEncode k (Function.update regs r v) =
      (nthPrime r.val) ^ v *
        ∏ j ∈ Finset.univ.erase r, (nthPrime j.val) ^ (regs j) := by
  rw [godelEncode_split (Function.update regs r v) r, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Incrementing register `r` multiplies `godelEncode k regs` by `nthPrime r.val`. -/
theorem godelEncode_update_succ {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) :
    godelEncode k (Function.update regs r (regs r + 1)) =
      nthPrime r.val * godelEncode k regs := by
  rw [godelEncode_update_split, godelEncode_split regs r, pow_succ', mul_assoc]

/-- Encoding a single register `r` set to `v` (with all others `0`) yields `(nthPrime r.val) ^ v`. -/
theorem godelEncode_single {k : ℕ} (r : Fin k) (v : ℕ) :
    godelEncode k (Function.update (fun _ => 0) r v) = (nthPrime r.val) ^ v := by
  rw [godelEncode_update_split]
  simp

/-- Encoding `initConfig k input` (for `k > 0`) yields `2 ^ input`. -/
theorem godelEncode_initConfig {k : ℕ} (hk : 0 < k) (input : ℕ) :
    godelEncode k (initConfig k input).regs = 2 ^ input := by
  let r0 : Fin k := ⟨0, hk⟩
  have heq : (initConfig k input).regs = Function.update (fun _ => 0) r0 input := by
    funext i
    by_cases hi : i = r0
    · subst hi; simp [initConfig, r0]
    · have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      simp [initConfig, Function.update_of_ne hi, hne]
  rw [heq, godelEncode_single]
  rfl

/-- `nthPrime r.val` divides `godelEncode k regs` if and only if `regs r > 0`. -/
theorem godelEncode_dvd_iff {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) :
    nthPrime r.val ∣ godelEncode k regs ↔ 0 < regs r := by
  rw [godelEncode_split regs r]
  constructor
  · intro hdvd
    by_contra h0
    have hzero : regs r = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, pow_zero, one_mul] at hdvd
    have hcop := coprime_godelEncode_erase regs r
    have h1 : nthPrime r.val ∣ 1 := Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hcop.gcd_eq_one])
    exact (nthPrime_prime r.val).not_dvd_one h1
  · intro hpos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm, pow_succ', mul_assoc]
    exact dvd_mul_right _ _

/-- When `regs r > 0`, dividing `godelEncode k regs` by `nthPrime r.val` gives the encoding
with register `r` decremented by `1`. -/
theorem godelEncode_div_of_pos {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) (hpos : 0 < regs r) :
    godelEncode k regs / nthPrime r.val =
      godelEncode k (Function.update regs r (regs r - 1)) := by
  have hmul :
      godelEncode k regs =
        nthPrime r.val * godelEncode k (Function.update regs r (regs r - 1)) := by
    rw [godelEncode_split regs r, godelEncode_update_split]
    have hpow : (nthPrime r.val) ^ (regs r) =
        nthPrime r.val * (nthPrime r.val) ^ (regs r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hpow, mul_assoc]
  rw [hmul, Nat.mul_div_right _ (nthPrime_prime r.val).pos]

/-- Exact left-inverse property: `godelDecode r (godelEncode k regs) = regs r`. -/
theorem godelDecode_godelEncode {k : ℕ} (regs : Fin k → ℕ) (r : Fin k) :
    godelDecode r (godelEncode k regs) = regs r := by
  unfold godelDecode
  rw [godelEncode_split regs r]
  have hp := nthPrime_prime r.val
  have hpos1 : (nthPrime r.val) ^ (regs r) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hpos2 : (∏ j ∈ Finset.univ.erase r, (nthPrime j.val) ^ (regs j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact pow_ne_zero _ (nthPrime_prime j.val).ne_zero
  rw [Nat.factorization_mul hpos1 hpos2, Finsupp.add_apply, hp.factorization_pow,
    Finsupp.single_eq_same]
  have h0 : (∏ j ∈ Finset.univ.erase r, (nthPrime j.val) ^ (regs j)).factorization
      (nthPrime r.val) = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hcop := coprime_godelEncode_erase regs r
    have h1 : nthPrime r.val ∣ 1 := Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hcop.gcd_eq_one])
    exact hp.not_dvd_one h1
  rw [h0, add_zero]

/-! ## Section 5: Verified `2`-Counter Arithmetic Macros (`mulMacro`, `divTestMacro`) -/

/-- `2`-counter copy-back block: moves `c1` into `c0` (`(a, b) ↦ (a + b, 0)`) and jumps to
`target`. Length `2`. -/
def copyBackBlock (base target : ℕ) : List (MinskyInstr 2) :=
  [dec1 target (base + 1), inc0 base]

/-- Length of `copyBackBlock` is `2`. -/
@[simp] theorem copyBackBlock_length (base target : ℕ) :
    (copyBackBlock base target).length = 2 := rfl

/-- Exact specification of `copyBackBlock`: from `(base, a, b)` reaches `(target, a + b, 0)`
in `2 * b + 1` steps. -/
theorem copyBackBlock_spec {M : Minsky2CM} {base target : ℕ}
    (hblk : BlockContains M base (copyBackBlock base target)) (a b : ℕ) :
    minskyStepN M (2 * b + 1) (mkCfg2 base a b) = some (mkCfg2 target (a + b) 0) := by
  have h0 : M.prog[base]? = some (dec1 target (base + 1)) := by
    simpa [copyBackBlock] using hblk 0 (by simp [copyBackBlock])
  have h1 : M.prog[base + 1]? = some (inc0 base) := by
    simpa [copyBackBlock] using hblk 1 (by simp [copyBackBlock])
  induction b generalizing a with
  | zero =>
    simpa [minskyStepN] using minskyStep_dec1_zero h0
  | succ b ih =>
    have hstep1 : minskyStep M (mkCfg2 base a (b + 1)) = some (mkCfg2 (base + 1) a b) :=
      minskyStep_dec1_succ h0
    have hstep2 : minskyStep M (mkCfg2 (base + 1) a b) = some (mkCfg2 base (a + 1) b) :=
      minskyStep_inc0 h1
    have htwo : minskyStepN M 2 (mkCfg2 base a (b + 1)) = some (mkCfg2 base (a + 1) b) := by
      simp only [minskyStepN, detStepN, hstep1, hstep2, Option.bind_some]
    have hrest := ih (a + 1)
    have hcomb := detStepN_trans (f := minskyStep M) htwo hrest
    rw [show 2 + (2 * b + 1) = 2 * (b + 1) + 1 by omega,
      show a + 1 + b = a + (b + 1) by omega] at hcomb
    exact hcomb

/-- Chain of `m` consecutive `inc1` instructions starting at `start`, jumping to `after`
upon finishing the last increment. -/
def inc1Chain (start after : ℕ) (m : ℕ) : List (MinskyInstr 2) :=
  (List.range m).map fun i =>
    inc1 (if i + 1 < m then start + i + 1 else after)

/-- Length of `inc1Chain` is `m`. -/
@[simp] theorem inc1Chain_length (start after m : ℕ) :
    (inc1Chain start after m).length = m := by
  simp [inc1Chain]

/-- Exact specification of `inc1Chain`: starting at `start + k` (with `k < m`), executes
`m - k` increments of counter `1` and lands at `after`. -/
theorem inc1Chain_spec_from {M : Minsky2CM} {start after m : ℕ}
    (hblk : BlockContains M start (inc1Chain start after m)) :
    ∀ k (_ : k < m) (a b : ℕ),
      minskyStepN M (m - k) (mkCfg2 (start + k) a b) = some (mkCfg2 after a (b + (m - k))) := by
  intro k hk
  induction hd : m - k generalizing k with
  | zero => omega
  | succ d ih =>
    intro a b
    have hget : M.prog[start + k]? =
        some (inc1 (if k + 1 < m then start + k + 1 else after)) := by
      have h := hblk k (by simpa using hk)
      simpa [inc1Chain, hk] using h
    by_cases hlt : k + 1 < m
    · simp only [hlt, ↓reduceIte] at hget
      have hstep : minskyStep M (mkCfg2 (start + k) a b) =
          some (mkCfg2 (start + (k + 1)) a (b + 1)) := by
        simpa [Nat.add_assoc] using minskyStep_inc1 hget
      have hd' : m - (k + 1) = d := by omega
      have hrest := ih (k + 1) hlt hd' a (b + 1)
      have hcomb : minskyStepN M (1 + d) (mkCfg2 (start + k) a b) =
          some (mkCfg2 after a (b + 1 + d)) :=
        detStepN_trans (f := minskyStep M) (by simpa [minskyStepN] using hstep) hrest
      rw [show 1 + d = d + 1 by omega, show b + 1 + d = b + (d + 1) by omega] at hcomb
      exact hcomb
    · simp only [hlt, ↓reduceIte] at hget
      have hd0 : d = 0 := by omega
      subst hd0
      simpa [minskyStepN] using minskyStep_inc1 hget

/-- Chain of `m` consecutive `inc0` instructions starting at `start`, jumping to `after`
upon finishing the last increment. -/
def inc0Chain (start after : ℕ) (m : ℕ) : List (MinskyInstr 2) :=
  (List.range m).map fun i =>
    inc0 (if i + 1 < m then start + i + 1 else after)

/-- Length of `inc0Chain` is `m`. -/
@[simp] theorem inc0Chain_length (start after m : ℕ) :
    (inc0Chain start after m).length = m := by
  simp [inc0Chain]

/-- Exact specification of `inc0Chain`: starting at `start + k` (with `k < m`), executes
`m - k` increments of counter `0` and lands at `after`. -/
theorem inc0Chain_spec_from {M : Minsky2CM} {start after m : ℕ}
    (hblk : BlockContains M start (inc0Chain start after m)) :
    ∀ k (_ : k < m) (a b : ℕ),
      minskyStepN M (m - k) (mkCfg2 (start + k) a b) = some (mkCfg2 after (a + (m - k)) b) := by
  intro k hk
  induction hd : m - k generalizing k with
  | zero => omega
  | succ d ih =>
    intro a b
    have hget : M.prog[start + k]? =
        some (inc0 (if k + 1 < m then start + k + 1 else after)) := by
      have h := hblk k (by simpa using hk)
      simpa [inc0Chain, hk] using h
    by_cases hlt : k + 1 < m
    · simp only [hlt, ↓reduceIte] at hget
      have hstep : minskyStep M (mkCfg2 (start + k) a b) =
          some (mkCfg2 (start + (k + 1)) (a + 1) b) := by
        simpa [Nat.add_assoc] using minskyStep_inc0 hget
      have hd' : m - (k + 1) = d := by omega
      have hrest := ih (k + 1) hlt hd' (a + 1) b
      have hcomb : minskyStepN M (1 + d) (mkCfg2 (start + k) a b) =
          some (mkCfg2 after (a + 1 + d) b) :=
        detStepN_trans (f := minskyStep M) (by simpa [minskyStepN] using hstep) hrest
      rw [show 1 + d = d + 1 by omega, show a + 1 + d = a + (d + 1) by omega] at hcomb
      exact hcomb
    · simp only [hlt, ↓reduceIte] at hget
      have hd0 : d = 0 := by omega
      subst hd0
      simpa [minskyStepN] using minskyStep_inc0 hget

/-- Multiply-accumulate loop: transforms `(a, b)` at `base` into `(0, b + p * a)` at
`base + p + 1` (for `p ≥ 1`). Length `p + 1`. -/
def mulLoopBlock (base p : ℕ) : List (MinskyInstr 2) :=
  [dec0 (base + p + 1) (base + 1)] ++ inc1Chain (base + 1) base p

/-- Length of `mulLoopBlock` is `p + 1`. -/
@[simp] theorem mulLoopBlock_length (base p : ℕ) :
    (mulLoopBlock base p).length = p + 1 := by
  simp [mulLoopBlock]

/-- Specification of `mulLoopBlock` for `p ≥ 1`. -/
theorem mulLoopBlock_spec {M : Minsky2CM} {base p : ℕ} (hp : 1 ≤ p)
    (hblk : BlockContains M base (mulLoopBlock base p)) (a b : ℕ) :
    minskyStepN M ((p + 1) * a + 1) (mkCfg2 base a b) =
      some (mkCfg2 (base + p + 1) 0 (b + p * a)) := by
  have hdec : M.prog[base]? = some (dec0 (base + p + 1) (base + 1)) := by
    have h := blockContains_append_left hblk 0 (by simp)
    simpa using h
  have hchain : BlockContains M (base + 1) (inc1Chain (base + 1) base p) := by
    simpa using blockContains_append_right hblk
  induction a generalizing b with
  | zero =>
    simpa [minskyStepN] using minskyStep_dec0_zero hdec
  | succ a ih =>
    have hstep1 : minskyStep M (mkCfg2 base (a + 1) b) = some (mkCfg2 (base + 1) a b) :=
      minskyStep_dec0_succ hdec
    have hstep2 : minskyStepN M p (mkCfg2 (base + 1) a b) = some (mkCfg2 base a (b + p)) := by
      have h := inc1Chain_spec_from hchain 0 (by omega) a b
      simpa using h
    have hiter : minskyStepN M (p + 1) (mkCfg2 base (a + 1) b) = some (mkCfg2 base a (b + p)) := by
      rw [show p + 1 = 1 + p by omega]
      exact detStepN_trans (f := minskyStep M) (by simpa [minskyStepN] using hstep1) hstep2
    have hrest := ih (b + p)
    have hcomb := detStepN_trans (f := minskyStep M) hiter hrest
    rw [show p + 1 + ((p + 1) * a + 1) = (p + 1) * (a + 1) + 1 by ring,
      show b + p + p * a = b + p * (a + 1) by ring] at hcomb
    exact hcomb

/-- Full `2`-counter multiply-by-`p` macro: transforms `(n, 0)` at `base` into `(p * n, 0)` at
`target` (for `p ≥ 1`). Length `p + 3`. -/
def mulMacro (base p target : ℕ) : List (MinskyInstr 2) :=
  mulLoopBlock base p ++ copyBackBlock (base + p + 1) target

/-- Length of `mulMacro` is `p + 3`. -/
@[simp] theorem mulMacro_length (base p target : ℕ) :
    (mulMacro base p target).length = p + 3 := by
  simp [mulMacro]

/-- Exact specification of `mulMacro`: for `p ≥ 1`, starting from `(base, n, 0)` reaches
`(target, p * n, 0)` in strictly positive steps. -/
theorem mulMacro_spec {M : Minsky2CM} {base p target : ℕ} (hp : 1 ≤ p)
    (hblk : BlockContains M base (mulMacro base p target)) (n : ℕ) :
    ∃ t > 0, minskyStepN M t (mkCfg2 base n 0) = some (mkCfg2 target (p * n) 0) := by
  have hloop := blockContains_append_left hblk
  have hcopy : BlockContains M (base + p + 1) (copyBackBlock (base + p + 1) target) := by
    have h := blockContains_append_right hblk
    simpa [mulLoopBlock_length, Nat.add_assoc] using h
  have h1 := mulLoopBlock_spec hp hloop n 0
  have h2 := copyBackBlock_spec hcopy 0 (p * n)
  rw [Nat.zero_add] at h1 h2
  exact ⟨((p + 1) * n + 1) + (2 * (p * n) + 1), by omega,
    detStepN_trans (f := minskyStep M) h1 h2⟩

/-- Restore-multiply loop: transforms `(a, q)` at `base` into `(a + p * q, 0)` at `target`
(for `p ≥ 1`). Length `p + 1`. -/
def restoreMulBlock (base p target : ℕ) : List (MinskyInstr 2) :=
  [dec1 target (base + 1)] ++ inc0Chain (base + 1) base p

/-- Length of `restoreMulBlock` is `p + 1`. -/
@[simp] theorem restoreMulBlock_length (base p target : ℕ) :
    (restoreMulBlock base p target).length = p + 1 := by
  simp [restoreMulBlock]

/-- Specification of `restoreMulBlock` for `p ≥ 1`. -/
theorem restoreMulBlock_spec {M : Minsky2CM} {base p target : ℕ} (hp : 1 ≤ p)
    (hblk : BlockContains M base (restoreMulBlock base p target)) (a q : ℕ) :
    minskyStepN M ((p + 1) * q + 1) (mkCfg2 base a q) =
      some (mkCfg2 target (a + p * q) 0) := by
  have hdec : M.prog[base]? = some (dec1 target (base + 1)) := by
    have h := blockContains_append_left hblk 0 (by simp)
    simpa using h
  have hchain : BlockContains M (base + 1) (inc0Chain (base + 1) base p) := by
    simpa using blockContains_append_right hblk
  induction q generalizing a with
  | zero =>
    simpa [minskyStepN] using minskyStep_dec1_zero hdec
  | succ q ih =>
    have hstep1 : minskyStep M (mkCfg2 base a (q + 1)) = some (mkCfg2 (base + 1) a q) :=
      minskyStep_dec1_succ hdec
    have hstep2 : minskyStepN M p (mkCfg2 (base + 1) a q) = some (mkCfg2 base (a + p) q) := by
      have h := inc0Chain_spec_from hchain 0 (by omega) a q
      simpa using h
    have hiter : minskyStepN M (p + 1) (mkCfg2 base a (q + 1)) =
        some (mkCfg2 base (a + p) q) := by
      rw [show p + 1 = 1 + p by omega]
      exact detStepN_trans (f := minskyStep M) (by simpa [minskyStepN] using hstep1) hstep2
    have hrest := ih (a + p)
    have hcomb := detStepN_trans (f := minskyStep M) hiter hrest
    rw [show p + 1 + ((p + 1) * q + 1) = (p + 1) * (q + 1) + 1 by ring,
      show a + p + p * q = a + p * (q + 1) by ring] at hcomb
    exact hcomb

/-- Division-by-`p` test-and-divide block (for `p ≥ 2`):
- If `p ∣ n`, transforms `(n, 0)` at `base` into `(n / p, 0)` at `targetDiv`.
- If `¬ (p ∣ n)`, restores `(n, 0)` non-destructively at `targetNotDiv`.
Total length: `3 * p + 3`. -/
def divTestMacro (base p targetDiv targetNotDiv : ℕ) : List (MinskyInstr 2) :=
  let copyAddr := base + p + 1
  let restoreAddr := base + p + 3
  let restoreMulAddr := base + 2 * p + 2
  let decChain : List (MinskyInstr 2) :=
    (List.range p).map fun j =>
      if j = 0 then dec0 copyAddr (base + 1)
      else dec0 (restoreAddr + (p - 1 - j)) (base + j + 1)
  decChain ++ [inc1 base] ++
    copyBackBlock copyAddr targetDiv ++
    inc0Chain restoreAddr restoreMulAddr (p - 1) ++
    restoreMulBlock restoreMulAddr p targetNotDiv

/-- Length of `divTestMacro` for `p ≥ 2` is `3 * p + 3`. -/
theorem divTestMacro_length (base p targetDiv targetNotDiv : ℕ) (hp : 2 ≤ p) :
    (divTestMacro base p targetDiv targetNotDiv).length = 3 * p + 3 := by
  unfold divTestMacro
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, copyBackBlock_length, inc0Chain_length, restoreMulBlock_length]
  omega

/-- Auxiliary lemma: executing `k` consecutive successful `dec0` steps inside `divTestMacro`'s
decrement chain from `(base + j, c0 + k, q)` reaches `(base + j + k, c0, q)` when `j + k ≤ p`. -/
private theorem divTest_decChain_steps {M : Minsky2CM} {base p targetDiv targetNotDiv : ℕ}
    (hp : 2 ≤ p)
    (hblk : BlockContains M base (divTestMacro base p targetDiv targetNotDiv)) :
    ∀ k j (_ : j + k ≤ p) (c0 q : ℕ),
      minskyStepN M k (mkCfg2 (base + j) (c0 + k) q) = some (mkCfg2 (base + j + k) c0 q) := by
  intro k
  induction k with
  | zero => intro j _ c0 q; simp [minskyStepN]
  | succ k ih =>
    intro j hjk c0 q
    have hj : j < p := by omega
    have hget : M.prog[base + j]? =
        some (if j = 0 then dec0 (base + p + 1) (base + 1)
              else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)) := by
      have h := hblk j (by rw [divTestMacro_length base p targetDiv targetNotDiv hp]; omega)
      unfold divTestMacro at h
      have hlt1 : j < ((List.range p).map fun j =>
          if j = 0 then dec0 (base + p + 1) (base + 1)
          else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)).length := by
        simpa using hj
      simp only [List.append_assoc] at h
      rw [List.getElem_append_left hlt1] at h
      simpa [hj] using h
    have hstep1 : minskyStep M (mkCfg2 (base + j) (c0 + (k + 1)) q) =
        some (mkCfg2 (base + (j + 1)) (c0 + k) q) := by
      rw [← Nat.add_assoc]
      split_ifs at hget with hj0
      · subst hj0
        have hstep := minskyStep_dec0_succ (c0 := c0 + k) (c1 := q) hget
        simpa [Nat.add_zero] using hstep
      · have hstep := minskyStep_dec0_succ (c0 := c0 + k) (c1 := q) hget
        simpa [Nat.add_assoc] using hstep
    have hrest := ih (j + 1) (by omega) c0 q
    have hcomb := detStepN_trans (f := minskyStep M) (by rwa [detStepN_one]) hrest
    rw [show 1 + k = k + 1 by omega, show base + (j + 1) + k = base + j + (k + 1) by omega] at hcomb
    exact hcomb

/-- Core inductive loop invariant for `divTestMacro`: from `(base, p * q + r, m)` with `r < p`,
lands at `(targetDiv, m + q, 0)` when `r = 0`, and at `(targetNotDiv, p * (m + q) + r, 0)`
when `1 ≤ r < p`. -/
private theorem divTestMacro_loop_spec {M : Minsky2CM} {base p targetDiv targetNotDiv : ℕ}
    (hp : 2 ≤ p)
    (hblk : BlockContains M base (divTestMacro base p targetDiv targetNotDiv))
    (q r m : ℕ) (hr : r < p) :
    (r = 0 → ∃ t > 0, minskyStepN M t (mkCfg2 base (p * q + r) m) =
      some (mkCfg2 targetDiv (m + q) 0)) ∧
    (0 < r → ∃ t > 0, minskyStepN M t (mkCfg2 base (p * q + r) m) =
      some (mkCfg2 targetNotDiv (p * (m + q) + r) 0)) := by
  have hinc1 : M.prog[base + p]? = some (inc1 base) := by
    have h := hblk p (by rw [divTestMacro_length base p targetDiv targetNotDiv hp]; omega)
    unfold divTestMacro at h
    simp only [List.append_assoc] at h
    have hlen : ((List.range p).map fun j =>
        if j = 0 then dec0 (base + p + 1) (base + 1)
        else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)).length = p := by simp
    rw [List.getElem_append_right (by omega)] at h
    rw [List.getElem_append_left (by simp [hlen])] at h
    simpa [hlen] using h
  have hcopy : BlockContains M (base + p + 1) (copyBackBlock (base + p + 1) targetDiv) := by
    intro j hj
    have h := hblk (p + 1 + j) (by
      rw [divTestMacro_length base p targetDiv targetNotDiv hp]
      simp only [copyBackBlock_length] at hj; omega)
    unfold divTestMacro at h
    simp only [List.append_assoc] at h
    have hlen : ((List.range p).map fun j =>
        if j = 0 then dec0 (base + p + 1) (base + 1)
        else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)).length = p := by simp
    rw [List.getElem_append_right (by omega)] at h
    rw [List.getElem_append_right (by simp [hlen]; omega)] at h
    rw [List.getElem_append_left (by simp only [hlen, List.length_singleton,
      copyBackBlock_length] at hj ⊢; omega)] at h
    have hidx : p + 1 + j - p - 1 = j := by omega
    simpa [hlen, hidx, Nat.add_assoc] using h
  have hrestoreChain :
      BlockContains M (base + p + 3) (inc0Chain (base + p + 3) (base + 2 * p + 2) (p - 1)) := by
    intro j hj
    have hj' : j < p - 1 := by simpa using hj
    have h := hblk (p + 3 + j) (by
      rw [divTestMacro_length base p targetDiv targetNotDiv hp]; omega)
    unfold divTestMacro at h
    simp only [List.append_assoc] at h
    have hlen : ((List.range p).map fun j =>
        if j = 0 then dec0 (base + p + 1) (base + 1)
        else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)).length = p := by simp
    rw [List.getElem_append_right (by omega)] at h
    rw [List.getElem_append_right (by simp [hlen]; omega)] at h
    rw [List.getElem_append_right (by simp [hlen, copyBackBlock_length]; omega)] at h
    rw [List.getElem_append_left (by simp [hlen, copyBackBlock_length, inc0Chain_length]; omega)] at h
    have hidx : p + 3 + j - p - 1 - 2 = j := by omega
    simpa [hlen, copyBackBlock_length, hidx, Nat.add_assoc] using h
  have hrestoreMul :
      BlockContains M (base + 2 * p + 2)
        (restoreMulBlock (base + 2 * p + 2) p targetNotDiv) := by
    have h0 : BlockContains M base
        (((List.range p).map fun j =>
          if j = 0 then dec0 (base + p + 1) (base + 1)
          else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)) ++
          [inc1 base] ++
          copyBackBlock (base + p + 1) targetDiv ++
          inc0Chain (base + p + 3) (base + 2 * p + 2) (p - 1) ++
          restoreMulBlock (base + 2 * p + 2) p targetNotDiv) := hblk
    have h1 := blockContains_append_right h0
    have hlen : ((((List.range p).map fun j =>
          if j = 0 then dec0 (base + p + 1) (base + 1)
          else dec0 (base + p + 3 + (p - 1 - j)) (base + j + 1)) ++
          [inc1 base] ++
          copyBackBlock (base + p + 1) targetDiv ++
          inc0Chain (base + p + 3) (base + 2 * p + 2) (p - 1)).length) = 2 * p + 2 := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
        List.length_nil, copyBackBlock_length, inc0Chain_length]
      omega
    rw [hlen, ← Nat.add_assoc] at h1
    exact h1
  induction q generalizing m with
  | zero =>
    constructor
    · intro hr0
      subst hr0
      have hdec0 : M.prog[base]? = some (dec0 (base + p + 1) (base + 1)) := by
        have h := hblk 0 (by rw [divTestMacro_length base p targetDiv targetNotDiv hp]; omega)
        unfold divTestMacro at h
        simp only [List.append_assoc] at h
        rw [List.getElem_append_left (by simp; omega)] at h
        simpa [show 0 < p by omega] using h
      have h1 : minskyStep M (mkCfg2 base 0 m) = some (mkCfg2 (base + p + 1) 0 m) :=
        minskyStep_dec0_zero hdec0
      have h2 := copyBackBlock_spec hcopy 0 m
      rw [Nat.zero_add] at h2
      refine ⟨1 + (2 * m + 1), by omega, ?_⟩
      simpa [minskyStepN, Nat.mul_zero, Nat.add_zero] using
        detStepN_trans (f := minskyStep M) (by rwa [detStepN_one]) h2
    · intro hrpos
      have h1 : minskyStepN M r (mkCfg2 base r m) = some (mkCfg2 (base + r) 0 m) := by
        simpa [Nat.add_zero, Nat.zero_add] using
          divTest_decChain_steps hp hblk r 0 (by omega) 0 m
      have hgetr : M.prog[base + r]? =
          some (dec0 (base + p + 3 + (p - 1 - r)) (base + r + 1)) := by
        have h := hblk r (by rw [divTestMacro_length base p targetDiv targetNotDiv hp]; omega)
        unfold divTestMacro at h
        simp only [List.append_assoc] at h
        rw [List.getElem_append_left (by simp; omega)] at h
        have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
        simpa [hr, hrne] using h
      have h2 : minskyStep M (mkCfg2 (base + r) 0 m) =
          some (mkCfg2 (base + p + 3 + (p - 1 - r)) 0 m) :=
        minskyStep_dec0_zero hgetr
      have h3 : minskyStepN M r (mkCfg2 (base + p + 3 + (p - 1 - r)) 0 m) =
          some (mkCfg2 (base + 2 * p + 2) r m) := by
        have h := inc0Chain_spec_from hrestoreChain (p - 1 - r) (by omega) 0 m
        have hsub : p - 1 - (p - 1 - r) = r := by omega
        simpa [hsub, Nat.zero_add] using h
      have h4 : minskyStepN M ((p + 1) * m + 1) (mkCfg2 (base + 2 * p + 2) r m) =
          some (mkCfg2 targetNotDiv (r + p * m) 0) :=
        restoreMulBlock_spec (by omega) hrestoreMul r m
      have h12 := detStepN_trans (f := minskyStep M) h1 (by rwa [detStepN_one])
      have h123 := detStepN_trans (f := minskyStep M) h12 h3
      have h1234 := detStepN_trans (f := minskyStep M) h123 h4
      refine ⟨r + 1 + r + ((p + 1) * m + 1), by omega, ?_⟩
      simpa [minskyStepN, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_comm] using h1234
  | succ q ih =>
    have h1 : minskyStepN M p (mkCfg2 base (p * (q + 1) + r) m) =
        some (mkCfg2 (base + p) (p * q + r) m) := by
      have h := divTest_decChain_steps hp hblk p 0 (by omega) (p * q + r) m
      simpa [show p * q + r + p = p * (q + 1) + r by ring, Nat.add_zero] using h
    have h2 : minskyStep M (mkCfg2 (base + p) (p * q + r) m) =
        some (mkCfg2 base (p * q + r) (m + 1)) :=
      minskyStep_inc1 hinc1
    have hstep := detStepN_trans (f := minskyStep M) h1 (by rwa [detStepN_one])
    have hrec := ih (m + 1)
    constructor
    · intro hr0
      obtain ⟨t, ht, hrun⟩ := hrec.1 hr0
      refine ⟨p + 1 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep M) hstep hrun
      rwa [show m + 1 + q = m + (q + 1) by omega] at hcomb
    · intro hrpos
      obtain ⟨t, ht, hrun⟩ := hrec.2 hrpos
      refine ⟨p + 1 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep M) hstep hrun
      rwa [show m + 1 + q = m + (q + 1) by omega] at hcomb

/-- Exact specification of `divTestMacro` when `p ∣ n`. -/
theorem divTestMacro_div_spec {M : Minsky2CM} {base p targetDiv targetNotDiv n : ℕ}
    (hp : 2 ≤ p) (hdvd : p ∣ n)
    (hblk : BlockContains M base (divTestMacro base p targetDiv targetNotDiv)) :
    ∃ t > 0, minskyStepN M t (mkCfg2 base n 0) = some (mkCfg2 targetDiv (n / p) 0) := by
  obtain ⟨q, rfl⟩ := hdvd
  have h := (divTestMacro_loop_spec hp hblk q 0 0 (by omega)).1 rfl
  simpa [Nat.mul_div_right _ (by omega : 0 < p)] using h

/-- Exact specification of `divTestMacro` when `¬ (p ∣ n)`. -/
theorem divTestMacro_not_div_spec {M : Minsky2CM} {base p targetDiv targetNotDiv n : ℕ}
    (hp : 2 ≤ p) (hndvd : ¬ p ∣ n)
    (hblk : BlockContains M base (divTestMacro base p targetDiv targetNotDiv)) :
    ∃ t > 0, minskyStepN M t (mkCfg2 base n 0) = some (mkCfg2 targetNotDiv n 0) := by
  have hrpos : 0 < n % p := by
    by_contra h0
    have hmod0 : n % p = 0 := Nat.eq_zero_of_not_pos h0
    exact hndvd (Nat.dvd_of_mod_eq_zero hmod0)
  have h := (divTestMacro_loop_spec hp hblk (n / p) (n % p) 0
    (Nat.mod_lt n (by omega))).2 hrpos
  have heq : p * (n / p) + n % p = n := Nat.div_add_mod n p
  simpa [Nat.zero_add, heq] using h

/-! ## Section 6: Constructive `k`-Counter to `2`-Counter Simulation -/

/-- Compiled `2`-counter block length of a single `k`-counter instruction. -/
def compiledInstrSize {k : ℕ} : MinskyInstr k → ℕ
  | .inc r _ => nthPrime r.val + 3
  | .decJump r _ _ => 3 * nthPrime r.val + 3
  | .halt => 1

/-- Prefix-sum entry address in `compileKTo2 M` corresponding to source PC `i`. -/
def entryAddr {k : ℕ} (M : MinskyMachine k) (i : ℕ) : ℕ :=
  ((M.prog.take i).map compiledInstrSize).sum

/-- Total instruction count of `compileKTo2 M`. -/
def compiledTotalSize {k : ℕ} (M : MinskyMachine k) : ℕ :=
  (M.prog.map compiledInstrSize).sum

/-- For out-of-bounds source PC `i ≥ M.prog.length`, `entryAddr M i = compiledTotalSize M`. -/
theorem entryAddr_of_ge {k : ℕ} (M : MinskyMachine k) {i : ℕ} (hi : M.prog.length ≤ i) :
    entryAddr M i = compiledTotalSize M := by
  simp [entryAddr, compiledTotalSize, List.take_of_length_le hi]

/-- Compile a single `k`-counter instruction at `2`-counter base address `base`. -/
def compileInstr {k : ℕ} (M : MinskyMachine k) (base : ℕ) :
    MinskyInstr k → List (MinskyInstr 2)
  | .inc r next => mulMacro base (nthPrime r.val) (entryAddr M next)
  | .decJump r nextZero nextSucc =>
    divTestMacro base (nthPrime r.val) (entryAddr M nextSucc) (entryAddr M nextZero)
  | .halt => [halt2]

/-- The length of `compileInstr M base ins` equals `compiledInstrSize ins`. -/
theorem compileInstr_length {k : ℕ} (M : MinskyMachine k) (base : ℕ) (ins : MinskyInstr k) :
    (compileInstr M base ins).length = compiledInstrSize ins := by
  cases ins with
  | inc r next => exact mulMacro_length base (nthPrime r.val) (entryAddr M next)
  | decJump r nz ns =>
    exact divTestMacro_length base (nthPrime r.val) (entryAddr M ns) (entryAddr M nz)
      (nthPrime_ge_two r.val)
  | halt => rfl

/-- List of compiled `2`-counter blocks for all instructions in `M.prog`. -/
def compileBlocks {k : ℕ} (M : MinskyMachine k) : List (List (MinskyInstr 2)) :=
  (List.range M.prog.length).map fun i =>
    match M.prog[i]? with
    | some ins => compileInstr M (entryAddr M i) ins
    | none => []

/-- Constructive compiler from any `k`-counter Minsky machine to a `2`-counter Minsky machine. -/
def compileKTo2 {k : ℕ} (M : MinskyMachine k) : Minsky2CM :=
  ⟨(compileBlocks M).flatten⟩

/-- Auxiliary helper: `blockOffset` on `compileBlocks M` matches `entryAddr M`. -/
private theorem blockOffset_compileBlocks {k : ℕ} (M : MinskyMachine k) (i : ℕ)
    (hi : i ≤ M.prog.length) :
    blockOffset (compileBlocks M) i = entryAddr M i := by
  have hgen : ∀ (n : ℕ) (f : ℕ → List (MinskyInstr 2)) (m : ℕ), m ≤ n →
      blockOffset ((List.range n).map f) m = ((List.range m).map (fun j => (f j).length)).sum := by
    intro n f m hmn
    induction m generalizing n f with
    | zero =>
      cases n with
      | zero => simp [blockOffset]
      | succ n => rw [List.range_succ_eq_map]; simp [blockOffset]
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, blockOffset]
        have ih' := ih n (fun j => f (j + 1)) (by omega)
        simp only [Function.comp_def] at ih' ⊢
        rw [ih']
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
        rfl
  rw [compileBlocks, hgen M.prog.length _ i hi]
  have htake : (M.prog.take i).map compiledInstrSize =
      (List.range i).map (fun j =>
        (match M.prog[j]? with
         | some ins => compileInstr M (entryAddr M j) ins
         | none => []).length) := by
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hi]
    · intro j hj1 hj2
      have hji : j < i := by simpa using hj2
      have hjm : j < M.prog.length := Nat.lt_of_lt_of_le hji hi
      simp only [List.getElem_map, List.getElem_take, List.getElem_range,
        List.getElem?_eq_getElem hjm]
      exact (compileInstr_length M (entryAddr M j) M.prog[j]).symm
  unfold entryAddr
  rw [htake]
  rfl

/-- The flattened program length of `compileKTo2 M` equals `compiledTotalSize M`. -/
theorem compileKTo2_length {k : ℕ} (M : MinskyMachine k) :
    (compileKTo2 M).prog.length = compiledTotalSize M := by
  have hlen : (compileBlocks M).length = M.prog.length := by simp [compileBlocks]
  have h1 := blockOffset_eq_flatten_length (compileBlocks M) (i := M.prog.length) (by omega)
  have h2 := blockOffset_compileBlocks M M.prog.length le_rfl
  rw [compileKTo2, ← h1, h2, entryAddr_of_ge M le_rfl]

/-- Every instruction `M.prog[i]` compiles to a block contained in `compileKTo2 M` at
`entryAddr M i`. -/
theorem compileKTo2_blockContains {k : ℕ} (M : MinskyMachine k) {i : ℕ} (hi : i < M.prog.length) :
    BlockContains (compileKTo2 M) (entryAddr M i)
      (compileInstr M (entryAddr M i) M.prog[i]) := by
  have hlen : i < (compileBlocks M).length := by simp [compileBlocks, hi]
  have hblk := blockContains_flatten (compileBlocks M) i hlen
  rw [blockOffset_compileBlocks M i (Nat.le_of_lt hi)] at hblk
  have hget : (compileBlocks M)[i] = compileInstr M (entryAddr M i) M.prog[i] := by
    simp [compileBlocks, List.getElem?_eq_getElem hi]
  rwa [hget] at hblk

/-- Configuration encoding from `MinskyConfig k` into `Minsky2Config`:
maps `pc` to `entryAddr M pc` and registers `regs` to `(godelEncode k regs, 0)`. -/
def encodeKTo2Cfg {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k) : Minsky2Config :=
  mkCfg2 (entryAddr M c.pc) (godelEncode k c.regs) 0

/-- Halted source configurations map to immediately halted `2`-counter configurations. -/
theorem compileKTo2_step_none {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k)
    (hnone : minskyStep M c = none) :
    minskyStep (compileKTo2 M) (encodeKTo2Cfg M c) = none := by
  unfold minskyStep at hnone ⊢
  cases hpc : M.prog[c.pc]? with
  | none =>
    have hge : M.prog.length ≤ c.pc := List.getElem?_eq_none_iff.mp hpc
    have haddr : (encodeKTo2Cfg M c).pc = (compileKTo2 M).prog.length := by
      simp [encodeKTo2Cfg, mkCfg2, entryAddr_of_ge M hge, compileKTo2_length]
    rw [haddr, List.getElem?_eq_none le_rfl]
  | some ins =>
    rw [hpc] at hnone
    cases ins with
    | inc r next => cases hnone
    | decJump r nz ns =>
      dsimp only at hnone
      split_ifs at hnone
    | halt =>
      have hi : c.pc < M.prog.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc
        cases hpc
      have hblk := compileKTo2_blockContains M hi
      have hins : M.prog[c.pc] = .halt := by
        rw [List.getElem?_eq_getElem hi] at hpc
        exact Option.some.inj hpc
      rw [hins] at hblk
      have hget : (compileKTo2 M).prog[entryAddr M c.pc]? = some halt2 := by
        simpa [compileInstr] using hblk 0 (by simp [compileInstr])
      simp only [encodeKTo2Cfg, mkCfg2]
      rw [hget]
      rfl

/-- Active source transitions simulate in a positive finite number of `2`-counter steps. -/
theorem compileKTo2_step_some {k : ℕ} (M : MinskyMachine k) {c c' : MinskyConfig k}
    (hsome : minskyStep M c = some c') :
    ∃ t > 0, minskyStepN (compileKTo2 M) t (encodeKTo2Cfg M c) = some (encodeKTo2Cfg M c') := by
  unfold minskyStep at hsome
  cases hpc : M.prog[c.pc]? with
  | none => rw [hpc] at hsome; cases hsome
  | some ins =>
    rw [hpc] at hsome
    have hi : c.pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc
      cases hpc
    have hins : M.prog[c.pc] = ins := by
      rw [List.getElem?_eq_getElem hi] at hpc
      exact Option.some.inj hpc
    have hblk := compileKTo2_blockContains M hi
    rw [hins] at hblk
    cases ins with
    | halt => cases hsome
    | inc r next =>
      cases hsome
      have hmul := mulMacro_spec (by have := nthPrime_ge_two r.val; omega) hblk
        (godelEncode k c.regs)
      simpa [encodeKTo2Cfg, godelEncode_update_succ] using hmul
    | decJump r nz ns =>
      dsimp only at hsome
      split_ifs at hsome with hzr
      · cases hsome
        have hndvd : ¬ nthPrime r.val ∣ godelEncode k c.regs := by
          rw [godelEncode_dvd_iff, hzr]; omega
        have hdiv := divTestMacro_not_div_spec (nthPrime_ge_two r.val) hndvd hblk
        simpa [encodeKTo2Cfg] using hdiv
      · cases hsome
        have hpos : 0 < c.regs r := Nat.pos_of_ne_zero hzr
        have hdvd : nthPrime r.val ∣ godelEncode k c.regs :=
          (godelEncode_dvd_iff c.regs r).mpr hpos
        have hdiv := divTestMacro_div_spec (nthPrime_ge_two r.val) hdvd hblk
        rw [godelEncode_div_of_pos c.regs r hpos] at hdiv
        simpa [encodeKTo2Cfg] using hdiv

/-- **Minsky (1961) `k`-Counter to `2`-Counter Simulation Theorem:**
Every `k`-counter Minsky machine `M` compiles constructively to a `2`-counter Minsky machine
`compileKTo2 M` with unconditional halting equivalence, exact terminal-state correspondence,
and exact decoded register-output equivalence. -/
theorem minsky_k_to_2_simulation {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k) :
    (MinskyHaltsFrom M c ↔ MinskyHaltsFrom (compileKTo2 M) (encodeKTo2Cfg M c)) ∧
    (∀ n c_end, MinskyHaltsIn M n c c_end →
      ∃ t, MinskyHaltsIn (compileKTo2 M) t (encodeKTo2Cfg M c) (encodeKTo2Cfg M c_end)) ∧
    (∀ t c2_end, MinskyHaltsIn (compileKTo2 M) t (encodeKTo2Cfg M c) c2_end →
      ∃ n c_end, MinskyHaltsIn M n c c_end ∧ c2_end = encodeKTo2Cfg M c_end) ∧
    (∀ (r : Fin k) (v : ℕ),
      MinskyHaltsWithOutput M c r v ↔
        ∃ t c2_end, MinskyHaltsIn (compileKTo2 M) t (encodeKTo2Cfg M c) c2_end ∧
          godelDecode r (c2_end.regs 0) = v ∧ c2_end.regs 1 = 0) := by
  have hexact := det_lockstep_halts_exact (minskyStep M) (minskyStep (compileKTo2 M))
    (encodeKTo2Cfg M) (compileKTo2_step_none M) (fun _ _ h => compileKTo2_step_some M h)
  have hiff : MinskyHaltsFrom M c ↔ MinskyHaltsFrom (compileKTo2 M) (encodeKTo2Cfg M c) := by
    constructor
    · rintro ⟨n, c_end, hn⟩
      obtain ⟨t, ht⟩ := hexact.1 n c c_end hn
      exact ⟨t, encodeKTo2Cfg M c_end, ht⟩
    · rintro ⟨t, c2_end, ht⟩
      obtain ⟨n, c_end, hn, _⟩ := hexact.2 t c c2_end ht
      exact ⟨n, c_end, hn⟩
  refine ⟨hiff, fun n c_end h => hexact.1 n c c_end h,
    fun t c2_end h => hexact.2 t c c2_end h, ?_⟩
  intro r v
  constructor
  · rintro ⟨n, c_end, hn, hv⟩
    obtain ⟨t, ht⟩ := hexact.1 n c c_end hn
    refine ⟨t, encodeKTo2Cfg M c_end, ht, ?_, rfl⟩
    simp only [encodeKTo2Cfg, mkCfg2_regs_zero, godelDecode_godelEncode, hv]
  · rintro ⟨t, c2_end, ht, hdec, _⟩
    obtain ⟨n, c_end, hn, rfl⟩ := hexact.2 t c c2_end ht
    refine ⟨n, c_end, hn, ?_⟩
    simpa [encodeKTo2Cfg, mkCfg2_regs_zero, godelDecode_godelEncode] using hdec


/-! ## Section 7: Structured Compositional `k`-Counter Combinators & Arithmetic Gadgets -/

/-- A `k`-counter program fragment is structured if it contains no `.halt` instructions and
every jump target stays within `0 .. p.length` (making `p.length` the unique exit). -/
def StructuredProg {k : ℕ} (p : List (MinskyInstr k)) : Prop :=
  ∀ ins ∈ p, match ins with
    | .halt => False
    | .inc _ next => next ≤ p.length
    | .decJump _ nz ns => nz ≤ p.length ∧ ns ≤ p.length

/-- Shift all jump targets in an instruction by `off`. -/
def shiftInstr {k : ℕ} (off : ℕ) : MinskyInstr k → MinskyInstr k
  | .inc r next => .inc r (off + next)
  | .decJump r nz ns => .decJump r (off + nz) (off + ns)
  | .halt => .halt

/-- Shift all jump targets in a program fragment by `off`. -/
def shiftProg {k : ℕ} (off : ℕ) (p : List (MinskyInstr k)) : List (MinskyInstr k) :=
  p.map (shiftInstr off)

/-- Length of `shiftProg` equals the original length. -/
@[simp] theorem shiftProg_length {k : ℕ} (off : ℕ) (p : List (MinskyInstr k)) :
    (shiftProg off p).length = p.length := List.length_map _

/-- Redirect jump targets equal to `oldExit` to `newExit` in a single instruction. -/
def redirectInstr {k : ℕ} (oldExit newExit : ℕ) : MinskyInstr k → MinskyInstr k
  | .inc r next => .inc r (if next = oldExit then newExit else next)
  | .decJump r nz ns =>
    .decJump r (if nz = oldExit then newExit else nz) (if ns = oldExit then newExit else ns)
  | .halt => .halt

/-- Redirect jump targets equal to `oldExit` to `newExit` across a program fragment. -/
def redirectProg {k : ℕ} (oldExit newExit : ℕ) (p : List (MinskyInstr k)) :
    List (MinskyInstr k) :=
  p.map (redirectInstr oldExit newExit)

/-- Length of `redirectProg` equals the original length. -/
@[simp] theorem redirectProg_length {k : ℕ} (oldExit newExit : ℕ) (p : List (MinskyInstr k)) :
    (redirectProg oldExit newExit p).length = p.length := List.length_map _

/-- Sequential composition of two structured program fragments. -/
def seqProg {k : ℕ} (p₁ p₂ : List (MinskyInstr k)) : List (MinskyInstr k) :=
  p₁ ++ shiftProg p₁.length p₂

/-- Length of `seqProg p₁ p₂` is `p₁.length + p₂.length`. -/
@[simp] theorem seqProg_length {k : ℕ} (p₁ p₂ : List (MinskyInstr k)) :
    (seqProg p₁ p₂).length = p₁.length + p₂.length := by
  simp [seqProg]

/-- Loop combinator: while `regs r > 0`, decrement `r` and execute `body`. -/
def loopProg {k : ℕ} (r : Fin k) (body : List (MinskyInstr k)) : List (MinskyInstr k) :=
  [.decJump r (body.length + 1) 1] ++ redirectProg (1 + body.length) 0 (shiftProg 1 body)

/-- Length of `loopProg r body` is `body.length + 1`. -/
@[simp] theorem loopProg_length {k : ℕ} (r : Fin k) (body : List (MinskyInstr k)) :
    (loopProg r body).length = body.length + 1 := by
  simp [loopProg, Nat.add_comm]

/-- Non-destructive zero-branch combinator: if `regs r = 0` run `pZ`, otherwise preserve `r`
and run `pP`. -/
def ifZeroProg {k : ℕ} (r : Fin k) (pZ pP : List (MinskyInstr k)) : List (MinskyInstr k) :=
  let nZ := pZ.length
  let nP := pP.length
  [.decJump r 1 (nZ + 1)] ++
    redirectProg (1 + nZ) (nZ + nP + 2) (shiftProg 1 pZ) ++
    [.inc r (nZ + 2)] ++
    shiftProg (nZ + 2) pP

/-- Length of `ifZeroProg r pZ pP` is `pZ.length + pP.length + 2`. -/
@[simp] theorem ifZeroProg_length {k : ℕ} (r : Fin k) (pZ pP : List (MinskyInstr k)) :
    (ifZeroProg r pZ pP).length = pZ.length + pP.length + 2 := by
  simp [ifZeroProg]; omega

/-- Rename registers in an instruction along `e : Fin k₁ → Fin k₂`. -/
def liftInstr {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) : MinskyInstr k₁ → MinskyInstr k₂
  | .inc r next => .inc (e r) next
  | .decJump r nz ns => .decJump (e r) nz ns
  | .halt => .halt

/-- Lift a `k₁`-counter program fragment into a `k₂`-counter program via `e : Fin k₁ → Fin k₂`. -/
def liftProg {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) (p : List (MinskyInstr k₁)) :
    List (MinskyInstr k₂) :=
  p.map (liftInstr e)

/-- Length of `liftProg` equals the original length. -/
@[simp] theorem liftProg_length {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) (p : List (MinskyInstr k₁)) :
    (liftProg e p).length = p.length := List.length_map _

/-- `seqProg` preserves `StructuredProg`. -/
theorem structuredProg_seq {k : ℕ} {p₁ p₂ : List (MinskyInstr k)}
    (h₁ : StructuredProg p₁) (h₂ : StructuredProg p₂) : StructuredProg (seqProg p₁ p₂) := by
  intro ins hins
  simp only [seqProg, List.mem_append, shiftProg, List.mem_map] at hins
  rcases hins with h | ⟨ins', hins', rfl⟩
  · have := h₁ ins h
    cases ins with
    | halt => exact this
    | inc r n => simp only [seqProg_length]; omega
    | decJump r nz ns => simp only [seqProg_length]; omega
  · have := h₂ ins' hins'
    cases ins' with
    | halt => exact this
    | inc r n => simp only [shiftInstr, seqProg_length]; omega
    | decJump r nz ns => simp only [shiftInstr, seqProg_length]; omega

/-- `loopProg` preserves `StructuredProg`. -/
theorem structuredProg_loop {k : ℕ} (r : Fin k) {body : List (MinskyInstr k)}
    (hb : StructuredProg body) : StructuredProg (loopProg r body) := by
  intro ins hins
  simp only [loopProg, List.mem_append, List.mem_singleton, redirectProg, shiftProg,
    List.mem_map] at hins
  rcases hins with rfl | ⟨_, ⟨ins', hins', rfl⟩, rfl⟩
  · simp only [loopProg_length]; omega
  · have := hb ins' hins'
    cases ins' with
    | halt => exact this
    | inc r' n =>
      simp only [shiftInstr, redirectInstr, loopProg_length]
      split_ifs <;> omega
    | decJump r' nz ns =>
      simp only [shiftInstr, redirectInstr, loopProg_length]
      split_ifs <;> omega

/-- `ifZeroProg` preserves `StructuredProg`. -/
theorem structuredProg_ifZero {k : ℕ} (r : Fin k) {pZ pP : List (MinskyInstr k)}
    (hZ : StructuredProg pZ) (hP : StructuredProg pP) :
    StructuredProg (ifZeroProg r pZ pP) := by
  intro ins hins
  simp only [ifZeroProg, List.mem_append, List.mem_singleton, redirectProg, shiftProg,
    List.mem_map] at hins
  rcases hins with ((rfl | ⟨_, ⟨ins', hins', rfl⟩, rfl⟩) | rfl) | ⟨ins', hins', rfl⟩
  · simp only [ifZeroProg_length]; omega
  · have := hZ ins' hins'
    cases ins' with
    | halt => exact this
    | inc r' n => simp only [shiftInstr, redirectInstr, ifZeroProg_length]; split_ifs <;> omega
    | decJump r' nz ns =>
      simp only [shiftInstr, redirectInstr, ifZeroProg_length]; split_ifs <;> omega
  · simp only [ifZeroProg_length]; omega
  · have := hP ins' hins'
    cases ins' with
    | halt => exact this
    | inc r' n => simp only [shiftInstr, ifZeroProg_length]; omega
    | decJump r' nz ns => simp only [shiftInstr, ifZeroProg_length]; omega

/-- `liftProg` preserves `StructuredProg`. -/
theorem structuredProg_lift {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) {p : List (MinskyInstr k₁)}
    (hp : StructuredProg p) : StructuredProg (liftProg e p) := by
  intro ins hins
  simp only [liftProg, List.mem_map] at hins
  rcases hins with ⟨ins', hins', rfl⟩
  have := hp ins' hins'
  cases ins' with
  | halt => exact this
  | inc r n => simpa [liftInstr, liftProg_length] using this
  | decJump r nz ns => simpa [liftInstr, liftProg_length] using this

/-- Every active step of a structured program keeps `pc ≤ p.length`, and no `pc < p.length`
halts. -/
theorem structured_step_bounds {k : ℕ} {p : List (MinskyInstr k)} (hp : StructuredProg p)
    {c : MinskyConfig k} (hlt : c.pc < p.length) :
    ∃ c', minskyStep ⟨p⟩ c = some c' ∧ c'.pc ≤ p.length := by
  have hget : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hlt
  have hmem : p[c.pc] ∈ p := List.getElem_mem hlt
  have hst := hp p[c.pc] hmem
  cases hins : p[c.pc] with
  | halt => rw [hins] at hst; exact False.elim hst
  | inc r next =>
    rw [hins] at hst hget
    exact ⟨_, minskyStep_inc hget, hst⟩
  | decJump r nz ns =>
    rw [hins] at hst hget
    by_cases hz : c.regs r = 0
    · exact ⟨_, minskyStep_decJump_zero hget hz, hst.1⟩
    · exact ⟨_, minskyStep_decJump_succ hget hz, hst.2⟩

/-- A structured program halts from `⟨0, regs⟩` only at `pc = p.length`. -/
theorem structured_halts_at_length {k : ℕ} {p : List (MinskyInstr k)} (hp : StructuredProg p)
    {t : ℕ} {c c_end : MinskyConfig k} (hle : c.pc ≤ p.length)
    (hh : MinskyHaltsIn ⟨p⟩ t c c_end) : c_end.pc = p.length := by
  induction t generalizing c with
  | zero =>
    obtain ⟨h0, hnone⟩ := hh
    simp only [detStepN_zero, Option.some.injEq] at h0
    subst h0
    by_contra hne
    have hlt : c.pc < p.length := Nat.lt_of_le_of_ne hle hne
    obtain ⟨c', hs, _⟩ := structured_step_bounds hp hlt
    rw [hs] at hnone; cases hnone
  | succ t ih =>
    obtain ⟨hs, hnone⟩ := hh
    rw [detStepN_succ] at hs
    cases hstep : minskyStep ⟨p⟩ c with
    | none => rw [hstep] at hs; cases hs
    | some c' =>
      rw [hstep, Option.bind_some] at hs
      have hlt : c.pc < p.length := by
        by_contra hge
        unfold minskyStep at hstep
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hstep
        cases hstep
      obtain ⟨c'', hs', hle'⟩ := structured_step_bounds hp hlt
      have heq : c' = c'' := Option.some.inj (hstep.symm.trans hs')
      subst heq
      exact ih hle' ⟨hs, hnone⟩

/-- Core single-step embedding of a shifted & exit-redirected structured block inside a host
machine `M`. -/
theorem structured_embed_step {k : ℕ} {M : MinskyMachine k} {p : List (MinskyInstr k)}
    {base exitAddr : ℕ} (hp : StructuredProg p)
    (hblk : BlockContains M base (redirectProg (base + p.length) exitAddr (shiftProg base p)))
    {c c' : MinskyConfig k} (hs : minskyStep ⟨p⟩ c = some c') :
    minskyStep M ⟨base + c.pc, c.regs⟩ =
      some ⟨if c'.pc = p.length then exitAddr else base + c'.pc, c'.regs⟩ := by
  have hlt : c.pc < p.length := by
    by_contra hge
    unfold minskyStep at hs
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs; cases hs
  have hget : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hlt
  have hgetM : M.prog[base + c.pc]? =
      some (redirectInstr (base + p.length) exitAddr (shiftInstr base p[c.pc])) := by
    have h := hblk c.pc (by simp [hlt])
    simpa [redirectProg, shiftProg, hlt] using h
  have hst := hp p[c.pc] (List.getElem_mem hlt)
  cases hins : p[c.pc] with
  | halt => rw [hins] at hst; exact False.elim hst
  | inc r next =>
    rw [hins] at hget hgetM
    have hs' := minskyStep_inc hget
    have hc' : c' = ⟨next, Function.update c.regs r (c.regs r + 1)⟩ :=
      Option.some.inj (hs.symm.trans hs')
    subst hc'
    have hstepM := minskyStep_inc (c := ⟨base + c.pc, c.regs⟩) hgetM
    have hiff : (base + next = base + p.length) ↔ (next = p.length) := by omega
    simpa [hiff] using hstepM
  | decJump r nz ns =>
    rw [hins] at hget hgetM
    by_cases hz : c.regs r = 0
    · have hs' := minskyStep_decJump_zero hget hz
      have hc' : c' = ⟨nz, c.regs⟩ := Option.some.inj (hs.symm.trans hs')
      subst hc'
      have hstepM := minskyStep_decJump_zero (c := ⟨base + c.pc, c.regs⟩) hgetM hz
      have hiff : (base + nz = base + p.length) ↔ (nz = p.length) := by omega
      simpa [hiff] using hstepM
    · have hs' := minskyStep_decJump_succ hget hz
      have hc' : c' = ⟨ns, Function.update c.regs r (c.regs r - 1)⟩ :=
        Option.some.inj (hs.symm.trans hs')
      subst hc'
      have hstepM := minskyStep_decJump_succ (c := ⟨base + c.pc, c.regs⟩) hgetM hz
      have hiff : (base + ns = base + p.length) ↔ (ns = p.length) := by omega
      simpa [hiff] using hstepM

/-- Forward multi-step embedding: if a structured program `p` reaches `⟨p.length, regs'⟩` in
`t > 0` steps from `⟨pc, regs⟩`, then inside `M` (where `p` is shifted to `base` and its exit
redirected to `exitAddr`), `M` reaches `⟨exitAddr, regs'⟩` in the exact same `t` steps. -/
theorem structured_embed_fwd {k : ℕ} {M : MinskyMachine k} {p : List (MinskyInstr k)}
    {base exitAddr : ℕ} (hp : StructuredProg p)
    (hblk : BlockContains M base (redirectProg (base + p.length) exitAddr (shiftProg base p)))
    {t : ℕ} {c : MinskyConfig k} {regs' : Fin k → ℕ} (ht : 0 < t)
    (hrun : minskyStepN ⟨p⟩ t c = some ⟨p.length, regs'⟩) :
    minskyStepN M t ⟨base + c.pc, c.regs⟩ = some ⟨exitAddr, regs'⟩ := by
  induction t generalizing c with
  | zero => omega
  | succ t ih =>
    rw [minskyStepN, detStepN_succ] at hrun
    cases hs : minskyStep ⟨p⟩ c with
    | none => rw [hs] at hrun; cases hrun
    | some c₁ =>
      rw [hs, Option.bind_some] at hrun
      have hstepM := structured_embed_step hp hblk hs
      cases t with
      | zero =>
        simp only [detStepN_zero, Option.some.injEq] at hrun
        subst hrun
        simp only [↓reduceIte] at hstepM
        simpa [minskyStepN] using hstepM
      | succ t =>
        have hne : c₁.pc ≠ p.length := by
          intro heq
          rw [detStepN_succ] at hrun
          have hnone : minskyStep ⟨p⟩ c₁ = none := by
            unfold minskyStep; rw [heq, List.getElem?_eq_none le_rfl]
          rw [hnone] at hrun; cases hrun
        simp only [hne, ↓reduceIte] at hstepM
        have hrest := ih (Nat.succ_pos t) hrun
        have hcomb := detStepN_trans (f := minskyStep M) (by rw [detStepN_one]; exact hstepM) hrest
        rw [show 1 + (t + 1) = t + 1 + 1 by omega] at hcomb
        exact hcomb

/-- Backward multi-step embedding: if `M` halts from `⟨base + c.pc, c.regs⟩` (with `c.pc < p.length`)
in `t` steps, then `p` MUST reach its exit `p.length` in some `t₁` steps (`0 < t₁ ≤ t`), after
which `M` halts from `⟨exitAddr, regs'⟩` in `t - t₁` steps. -/
theorem structured_embed_bwd {k : ℕ} {M : MinskyMachine k} {p : List (MinskyInstr k)}
    {base exitAddr : ℕ} (hp : StructuredProg p)
    (hblk : BlockContains M base (redirectProg (base + p.length) exitAddr (shiftProg base p)))
    {t : ℕ} {c c_end : MinskyConfig k} (hlt : c.pc < p.length)
    (hh : MinskyHaltsIn M t ⟨base + c.pc, c.regs⟩ c_end) :
    ∃ t₁ regs', 0 < t₁ ∧ t₁ ≤ t ∧
      minskyStepN ⟨p⟩ t₁ c = some ⟨p.length, regs'⟩ ∧
      MinskyHaltsIn M (t - t₁) ⟨exitAddr, regs'⟩ c_end := by
  induction t generalizing c with
  | zero =>
    obtain ⟨h0, hnone⟩ := hh
    simp only [detStepN_zero, Option.some.injEq] at h0
    subst h0
    obtain ⟨c₁, hs, _⟩ := structured_step_bounds hp hlt
    have hstepM := structured_embed_step hp hblk hs
    rw [hstepM] at hnone; cases hnone
  | succ t ih =>
    obtain ⟨c₁, hs, hle₁⟩ := structured_step_bounds hp hlt
    have hstepM := structured_embed_step hp hblk hs
    obtain ⟨hrunM, hnoneM⟩ := hh
    rw [detStepN_succ, hstepM, Option.bind_some] at hrunM
    by_cases hexit : c₁.pc = p.length
    · simp only [hexit, ↓reduceIte] at hrunM
      refine ⟨1, c₁.regs, by omega, by omega, ?_, ?_, hnoneM⟩
      · rw [minskyStepN, detStepN_one, hs]
        exact congrArg some (MinskyConfig.ext hexit (fun _ => rfl))
      · simpa using hrunM
    · simp only [hexit, ↓reduceIte] at hrunM
      have hlt₁ : c₁.pc < p.length := Nat.lt_of_le_of_ne hle₁ hexit
      obtain ⟨t₁, regs', ht₁pos, ht₁le, hrun1, hrem⟩ := ih hlt₁ ⟨hrunM, hnoneM⟩
      refine ⟨t₁ + 1, regs', by omega, by omega, ?_, ?_⟩
      · rw [minskyStepN, detStepN_succ, hs, Option.bind_some]
        exact hrun1
      · simpa [Nat.succ_sub_succ] using hrem

/-- Partial-function simulation specification for a structured `k`-counter fragment `p`. -/
def KSimulates {k : ℕ} (p : List (MinskyInstr k)) (F : (Fin k → ℕ) →. (Fin k → ℕ)) : Prop :=
  StructuredProg p ∧ 0 < p.length ∧
  ∀ regs,
    (MinskyHaltsFrom ⟨p⟩ ⟨0, regs⟩ ↔ (F regs).Dom) ∧
    (∀ regs' ∈ F regs, ∃ t > 0, minskyStepN ⟨p⟩ t ⟨0, regs⟩ = some ⟨p.length, regs'⟩)

/-- Total-function specialization of `KSimulates`. -/
def KSimulatesTotal {k : ℕ} (p : List (MinskyInstr k)) (f : (Fin k → ℕ) → (Fin k → ℕ)) : Prop :=
  KSimulates p (fun r => Part.some (f r))

/-- Construct `KSimulatesTotal` from `StructuredProg`, positivity, and a positive-step run. -/
theorem kSimulatesTotal_of_run {k : ℕ} {p : List (MinskyInstr k)} {f : (Fin k → ℕ) → (Fin k → ℕ)}
    (hp : StructuredProg p) (hpos : 0 < p.length)
    (hrun : ∀ regs, ∃ t > 0, minskyStepN ⟨p⟩ t ⟨0, regs⟩ = some ⟨p.length, f regs⟩) :
    KSimulatesTotal p f := by
  refine ⟨hp, hpos, fun regs => ⟨?_, ?_⟩⟩
  · constructor
    · intro _; exact trivial
    · intro _
      obtain ⟨t, _, ht⟩ := hrun regs
      refine ⟨t, ⟨p.length, f regs⟩, ht, ?_⟩
      unfold minskyStep; rw [List.getElem?_eq_none le_rfl]
  · intro regs' hmem
    rw [Part.mem_some_iff] at hmem
    subst hmem
    exact hrun regs

/-- Shifting by `0` is the identity on any program fragment. -/
theorem shiftProg_zero {k : ℕ} (p : List (MinskyInstr k)) : shiftProg 0 p = p := by
  induction p with
  | nil => rfl
  | cons ins rest ih =>
    unfold shiftProg at ih ⊢
    cases ins <;> simp [shiftInstr, ih]

/-- Redirecting `e` to `e` is the identity on any program fragment. -/
theorem redirectProg_self {k : ℕ} (e : ℕ) (p : List (MinskyInstr k)) :
    redirectProg e e p = p := by
  induction p with
  | nil => rfl
  | cons ins rest ih =>
    unfold redirectProg at ih ⊢
    cases ins <;> simp [redirectInstr, ih, eq_comm]

/-- Identity redirect: redirecting `base + p.length` to `base + p.length` is a no-op on
`shiftProg base p`. -/
theorem redirectProg_shift_self {k : ℕ} (base : ℕ) (p : List (MinskyInstr k)) :
    redirectProg (base + p.length) (base + p.length) (shiftProg base p) = shiftProg base p :=
  redirectProg_self (base + p.length) (shiftProg base p)

/-- Sequential composition of `KSimulates` programs computes monadic bind `F₁ >=> F₂`. -/
theorem kSimulates_seq {k : ℕ} {p₁ p₂ : List (MinskyInstr k)}
    {F₁ F₂ : (Fin k → ℕ) →. (Fin k → ℕ)}
    (h₁ : KSimulates p₁ F₁) (h₂ : KSimulates p₂ F₂) :
    KSimulates (seqProg p₁ p₂) (fun r => (F₁ r).bind fun x => F₂ x) := by
  obtain ⟨hs₁, hpos₁, hspec₁⟩ := h₁
  obtain ⟨hs₂, hpos₂, hspec₂⟩ := h₂
  have hblk₁ : BlockContains ⟨seqProg p₁ p₂⟩ 0
      (redirectProg (0 + p₁.length) p₁.length (shiftProg 0 p₁)) := by
    rw [Nat.zero_add, shiftProg_zero, redirectProg_self]
    intro j hj
    simp only [seqProg, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hblk₂ : BlockContains ⟨seqProg p₁ p₂⟩ p₁.length
      (redirectProg (p₁.length + p₂.length) (p₁.length + p₂.length) (shiftProg p₁.length p₂)) := by
    rw [redirectProg_shift_self]
    intro j hj
    rw [shiftProg_length] at hj
    simp only [seqProg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hj)]
  refine ⟨structuredProg_seq hs₁ hs₂, by simp; omega, fun regs => ?_⟩
  have hfwd : ∀ regs' ∈ (F₁ regs).bind (fun x => F₂ x),
      ∃ t > 0, minskyStepN ⟨seqProg p₁ p₂⟩ t ⟨0, regs⟩ = some ⟨(seqProg p₁ p₂).length, regs'⟩ := by
    intro regs' hmem
    obtain ⟨mid, hmid, hfin⟩ := Part.mem_bind_iff.mp hmem
    obtain ⟨t₁, ht₁, hrun₁⟩ := (hspec₁ regs).2 mid hmid
    obtain ⟨t₂, ht₂, hrun₂⟩ := (hspec₂ mid).2 regs' hfin
    have e₁ := structured_embed_fwd hs₁ hblk₁ ht₁ hrun₁
    have e₂ := structured_embed_fwd hs₂ hblk₂ ht₂ hrun₂
    simp only [Nat.add_zero] at e₁ e₂
    refine ⟨t₁ + t₂, by omega, ?_⟩
    simpa [minskyStepN, seqProg_length] using detStepN_trans (f := minskyStep ⟨seqProg p₁ p₂⟩) e₁ e₂
  refine ⟨⟨?_, ?_⟩, hfwd⟩
  · rintro ⟨t, c_end, hh⟩
    obtain ⟨t₁, mid, _, _, hrun₁, hrem⟩ :=
      structured_embed_bwd hs₁ hblk₁ (c := ⟨0, regs⟩) hpos₁ hh
    have hdom₁ : (F₁ regs).Dom := (hspec₁ regs).1.mp ⟨t₁, ⟨p₁.length, mid⟩, hrun₁, by
      unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
    have hmid_eq : mid = (F₁ regs).get hdom₁ := by
      obtain ⟨t₁', _, ht₁'⟩ := (hspec₁ regs).2 _ (Part.get_mem hdom₁)
      have hh₁ : MinskyHaltsIn ⟨p₁⟩ t₁ ⟨0, regs⟩ ⟨p₁.length, mid⟩ :=
        ⟨hrun₁, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
      have hh₁' : MinskyHaltsIn ⟨p₁⟩ t₁' ⟨0, regs⟩ ⟨p₁.length, (F₁ regs).get hdom₁⟩ :=
        ⟨ht₁', by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
      have ⟨_, heq⟩ := minskyHaltsIn_unique hh₁ hh₁'
      exact congrArg MinskyConfig.regs heq
    obtain ⟨t₂, fin, _, _, hrun₂, _⟩ :=
      structured_embed_bwd hs₂ hblk₂ (c := ⟨0, mid⟩) hpos₂ hrem
    have hdom₂ : (F₂ mid).Dom := (hspec₂ mid).1.mp ⟨t₂, ⟨p₂.length, fin⟩, hrun₂, by
      unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
    exact Part.bind_dom.mpr ⟨hdom₁, hmid_eq ▸ hdom₂⟩
  · intro hdom
    obtain ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hdom)
    exact ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩

/-- Total sequential composition corollary. -/
theorem kSimulatesTotal_seq {k : ℕ} {p₁ p₂ : List (MinskyInstr k)}
    {f₁ f₂ : (Fin k → ℕ) → (Fin k → ℕ)}
    (h₁ : KSimulatesTotal p₁ f₁) (h₂ : KSimulatesTotal p₂ f₂) :
    KSimulatesTotal (seqProg p₁ p₂) (fun r => f₂ (f₁ r)) := by
  have h := kSimulates_seq h₁ h₂
  simpa [KSimulatesTotal] using h

/-- Conditional zero-branching theorem for `ifZeroProg`. -/
theorem kSimulates_ifZero {k : ℕ} (r : Fin k) {pZ pP : List (MinskyInstr k)}
    {FZ FP : (Fin k → ℕ) →. (Fin k → ℕ)}
    (hZ : KSimulates pZ FZ) (hP : KSimulates pP FP) :
    KSimulates (ifZeroProg r pZ pP) (fun regs => if regs r = 0 then FZ regs else FP regs) := by
  obtain ⟨hsZ, hposZ, hspecZ⟩ := hZ
  obtain ⟨hsP, hposP, hspecP⟩ := hP
  set P := ifZeroProg r pZ pP
  have h0 : P[0]? = some (.decJump r 1 (pZ.length + 1)) := by simp [P, ifZeroProg]
  have hinc : P[pZ.length + 1]? = some (.inc r (pZ.length + 2)) := by
    unfold P ifZeroProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  have hblkZ : BlockContains ⟨P⟩ 1
      (redirectProg (1 + pZ.length) (pZ.length + pP.length + 2) (shiftProg 1 pZ)) := by
    intro j hj
    have hj' : j < pZ.length := by simpa using hj
    unfold P ifZeroProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hj')]
    rw [List.getElem?_eq_getElem (by simpa using hj')]
  have hblkP : BlockContains ⟨P⟩ (pZ.length + 2)
      (redirectProg (pZ.length + 2 + pP.length) (pZ.length + 2 + pP.length)
        (shiftProg (pZ.length + 2) pP)) := by
    rw [redirectProg_shift_self]
    intro j hj
    have hj' : j < pP.length := by simpa using hj
    unfold P ifZeroProg
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega)]
    rw [List.getElem?_append_right (by simp; omega)]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : pZ.length + 2 + j - 1 - pZ.length - 1 = j := by omega
    simp only [List.length_singleton, redirectProg_length, shiftProg_length, hsub]
    rw [List.getElem?_eq_getElem (by simpa using hj')]
  refine ⟨structuredProg_ifZero r hsZ hsP, by simp [P], fun regs => ?_⟩
  by_cases hz : regs r = 0
  · simp only [hz, ↓reduceIte]
    have hstep0 : minskyStep ⟨P⟩ ⟨0, regs⟩ = some ⟨1, regs⟩ :=
      minskyStep_decJump_zero (c := ⟨0, regs⟩) h0 hz
    have hfwd : ∀ regs' ∈ FZ regs, ∃ t > 0, minskyStepN ⟨P⟩ t ⟨0, regs⟩ = some ⟨P.length, regs'⟩ := by
      intro regs' hmem
      obtain ⟨t, ht, hrun⟩ := (hspecZ regs).2 regs' hmem
      have eZ := structured_embed_fwd hsZ hblkZ ht hrun
      simp only [Nat.add_zero] at eZ
      refine ⟨1 + t, by omega, ?_⟩
      simpa [minskyStepN, P, ifZeroProg_length] using detStepN_trans (f := minskyStep ⟨P⟩)
        (by rw [detStepN_one]; exact hstep0) eZ
    refine ⟨⟨?_, fun hd => let ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hd);
      ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, hfwd⟩
    rintro ⟨t, c_end, hrun, hnone⟩
    cases t with
    | zero =>
      simp only [detStepN_zero, Option.some.injEq] at hrun
      subst hrun; rw [hstep0] at hnone; cases hnone
    | succ t =>
      rw [detStepN_succ, hstep0, Option.bind_some] at hrun
      obtain ⟨t₁, mid, _, _, hrun₁, _⟩ :=
        structured_embed_bwd hsZ hblkZ (c := ⟨0, regs⟩) hposZ ⟨hrun, hnone⟩
      exact (hspecZ regs).1.mp ⟨t₁, ⟨pZ.length, mid⟩, hrun₁, by
        unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
  · simp only [hz, ↓reduceIte]
    have hstep0 : minskyStep ⟨P⟩ ⟨0, regs⟩ =
        some ⟨pZ.length + 1, Function.update regs r (regs r - 1)⟩ :=
      minskyStep_decJump_succ (c := ⟨0, regs⟩) h0 hz
    have hstep1 : minskyStep ⟨P⟩ ⟨pZ.length + 1, Function.update regs r (regs r - 1)⟩ =
        some ⟨pZ.length + 2, regs⟩ := by
      rw [minskyStep_inc (M := ⟨P⟩) (c := ⟨pZ.length + 1, Function.update regs r (regs r - 1)⟩) hinc]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : j = r
      · subst j; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
      · simp [Function.update_of_ne hj]
    have h01 : minskyStepN ⟨P⟩ 2 ⟨0, regs⟩ = some ⟨pZ.length + 2, regs⟩ := by
      simp [minskyStepN, detStepN, hstep0, hstep1]
    have hfwd : ∀ regs' ∈ FP regs, ∃ t > 0, minskyStepN ⟨P⟩ t ⟨0, regs⟩ = some ⟨P.length, regs'⟩ := by
      intro regs' hmem
      obtain ⟨t, ht, hrun⟩ := (hspecP regs).2 regs' hmem
      have eP := structured_embed_fwd hsP hblkP ht hrun
      simp only [Nat.add_zero] at eP
      refine ⟨2 + t, by omega, ?_⟩
      have hlen : pZ.length + 2 + pP.length = P.length := by simp [P, ifZeroProg_length]; omega
      simpa [minskyStepN, hlen] using detStepN_trans (f := minskyStep ⟨P⟩) h01 eP
    refine ⟨⟨?_, fun hd => let ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hd);
      ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, hfwd⟩
    rintro ⟨t, c_end, hrun, hnone⟩
    have hle : 2 ≤ t := le_of_detStepN_some_of_haltsIn h01 ⟨hrun, hnone⟩
    have hrem : minskyStepN ⟨P⟩ (t - 2) ⟨pZ.length + 2, regs⟩ = some c_end := by
      have hadd : detStepN (minskyStep ⟨P⟩) (2 + (t - 2)) ⟨0, regs⟩ = some c_end := by
        rwa [Nat.add_sub_of_le hle]
      rw [detStepN_add] at hadd
      change (minskyStepN ⟨P⟩ 2 ⟨0, regs⟩).bind _ = some c_end at hadd
      rw [h01, Option.bind_some] at hadd
      exact hadd
    obtain ⟨t₁, mid, _, _, hrun₁, _⟩ :=
      structured_embed_bwd hsP hblkP (c := ⟨0, regs⟩) hposP ⟨hrem, hnone⟩
    exact (hspecP regs).1.mp ⟨t₁, ⟨pP.length, mid⟩, hrun₁, by
      unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩

/-- Register-lifting lemma: if `e : Fin k₁ → Fin k₂` is injective, lifting `p` along `e`
modifies only the registers in the image of `e` according to `p` and leaves all other registers
unchanged. -/
theorem kSimulates_lift {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) (he : Function.Injective e)
    {p : List (MinskyInstr k₁)} {F : (Fin k₁ → ℕ) →. (Fin k₁ → ℕ)}
    (hp : KSimulates p F) :
    KSimulates (liftProg e p) (fun regs =>
      (F (regs ∘ e)).map fun regs' => fun j =>
        if h : ∃ i, e i = j then regs' h.choose else regs j) := by
  obtain ⟨hs, hpos, hspec⟩ := hp
  have hproj_upd : ∀ (regs : Fin k₂ → ℕ) (r : Fin k₁) (v : ℕ),
      (Function.update regs (e r) v) ∘ e = Function.update (regs ∘ e) r v := by
    intro regs r v; funext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (he.ne hi)]
  have hstep_sim : ∀ (pc : ℕ) (regs : Fin k₂ → ℕ),
      (minskyStep ⟨p⟩ ⟨pc, regs ∘ e⟩ = none → minskyStep ⟨liftProg e p⟩ ⟨pc, regs⟩ = none) ∧
      (∀ pc' regs₁', minskyStep ⟨p⟩ ⟨pc, regs ∘ e⟩ = some ⟨pc', regs₁'⟩ →
        ∃ regs₂', minskyStep ⟨liftProg e p⟩ ⟨pc, regs⟩ = some ⟨pc', regs₂'⟩ ∧
          regs₂' ∘ e = regs₁' ∧ ∀ j, (∀ i, e i ≠ j) → regs₂' j = regs j) := by
    intro pc regs
    cases hget : p[pc]? with
    | none =>
      have hge : p.length ≤ pc := List.getElem?_eq_none_iff.mp hget
      have hnone₂ : minskyStep ⟨liftProg e p⟩ ⟨pc, regs⟩ = none := by
        unfold minskyStep; rw [List.getElem?_eq_none (by simpa using hge)]
      exact ⟨fun _ => hnone₂, fun _ _ hs => by unfold minskyStep at hs; rw [hget] at hs; cases hs⟩
    | some ins =>
      have hlt : pc < p.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hget₂ : (liftProg e p)[pc]? = some (liftInstr e ins) := by
        unfold liftProg; rw [List.getElem?_map, hget]; rfl
      cases ins with
      | halt =>
        have hnone₂ : minskyStep ⟨liftProg e p⟩ ⟨pc, regs⟩ = none := by
          unfold minskyStep; rw [hget₂]; rfl
        exact ⟨fun _ => hnone₂, fun _ _ hs => by unfold minskyStep at hs; rw [hget] at hs; cases hs⟩
      | inc r next =>
        refine ⟨fun hn => (by rw [minskyStep_inc hget] at hn; cases hn), fun pc' regs₁' hst => ?_⟩
        have heq := Option.some.inj (hst.symm.trans (minskyStep_inc hget))
        cases heq
        refine ⟨Function.update regs (e r) (regs (e r) + 1), minskyStep_inc hget₂,
          hproj_upd regs r _, fun j hj => Function.update_of_ne (hj r).symm _ _⟩
      | decJump r nz ns =>
        by_cases hz : regs (e r) = 0
        · refine ⟨fun hn => (by rw [minskyStep_decJump_zero hget hz] at hn; cases hn),
            fun pc' regs₁' hst => ?_⟩
          have heq := Option.some.inj (hst.symm.trans (minskyStep_decJump_zero hget hz))
          cases heq
          exact ⟨regs, minskyStep_decJump_zero hget₂ hz, rfl, fun _ _ => rfl⟩
        · refine ⟨fun hn => (by rw [minskyStep_decJump_succ hget hz] at hn; cases hn),
            fun pc' regs₁' hst => ?_⟩
          have heq := Option.some.inj (hst.symm.trans (minskyStep_decJump_succ hget hz))
          cases heq
          refine ⟨Function.update regs (e r) (regs (e r) - 1), minskyStep_decJump_succ hget₂ hz,
            hproj_upd regs r _, fun j hj => Function.update_of_ne (hj r).symm _ _⟩
  have hstepN_sim : ∀ (t pc : ℕ) (regs : Fin k₂ → ℕ) (pc' : ℕ) (regs₁' : Fin k₁ → ℕ),
      minskyStepN ⟨p⟩ t ⟨pc, regs ∘ e⟩ = some ⟨pc', regs₁'⟩ →
      minskyStepN ⟨liftProg e p⟩ t ⟨pc, regs⟩ =
        some ⟨pc', fun j => if h : ∃ i, e i = j then regs₁' h.choose else regs j⟩ := by
    intro t
    induction t with
    | zero =>
      intro pc regs pc' regs₁' h0
      simp only [minskyStepN, detStepN_zero, Option.some.injEq] at h0
      cases h0
      simp only [minskyStepN, detStepN_zero]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : ∃ i, e i = j
      · simp only [hj, ↓reduceDIte, Function.comp_apply, hj.choose_spec]
      · simp [hj]
    | succ t ih =>
      intro pc regs pc' regs₁' hst
      rw [minskyStepN, detStepN_succ] at hst
      cases h1 : minskyStep ⟨p⟩ ⟨pc, regs ∘ e⟩ with
      | none => rw [h1] at hst; cases hst
      | some c₁ =>
        rw [h1, Option.bind_some] at hst
        obtain ⟨regs₂', hs₂, hcomp, hrest⟩ := (hstep_sim pc regs).2 c₁.pc c₁.regs h1
        have hih := ih c₁.pc regs₂' pc' regs₁' (by rwa [hcomp])
        have hcomb := detStepN_trans (f := minskyStep ⟨liftProg e p⟩)
          (by rw [detStepN_one]; exact hs₂) hih
        rw [show 1 + t = t + 1 by omega] at hcomb
        rw [minskyStepN, hcomb]
        refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
        by_cases hj : ∃ i, e i = j
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          exact hrest j fun i hi => hj ⟨i, hi⟩
  have hstepN_bwd : ∀ (t pc : ℕ) (regs : Fin k₂ → ℕ) (c_end : MinskyConfig k₂),
      MinskyHaltsIn ⟨liftProg e p⟩ t ⟨pc, regs⟩ c_end →
      MinskyHaltsFrom ⟨p⟩ ⟨pc, regs ∘ e⟩ := by
    intro t
    induction t with
    | zero =>
      intro pc regs c_end ⟨h0, hnone⟩
      simp only [detStepN_zero, Option.some.injEq] at h0
      subst h0
      cases h1 : minskyStep ⟨p⟩ ⟨pc, regs ∘ e⟩ with
      | none => exact ⟨0, ⟨pc, regs ∘ e⟩, rfl, h1⟩
      | some c₁ =>
        obtain ⟨_, hs₂, _, _⟩ := (hstep_sim pc regs).2 c₁.pc c₁.regs h1
        rw [hs₂] at hnone; cases hnone
    | succ t ih =>
      intro pc regs c_end ⟨hst, hnone⟩
      cases h1 : minskyStep ⟨p⟩ ⟨pc, regs ∘ e⟩ with
      | none => exact ⟨0, ⟨pc, regs ∘ e⟩, rfl, h1⟩
      | some c₁ =>
        obtain ⟨regs₂', hs₂, hcomp, _⟩ := (hstep_sim pc regs).2 c₁.pc c₁.regs h1
        rw [detStepN_succ, hs₂, Option.bind_some] at hst
        obtain ⟨t', ce, ht', hce⟩ := ih c₁.pc regs₂' c_end ⟨hst, hnone⟩
        rw [hcomp] at ht'
        refine ⟨t' + 1, ce, ?_, hce⟩
        rw [detStepN_succ, h1, Option.bind_some]
        exact ht'
  refine ⟨structuredProg_lift e hs, by simpa using hpos, fun regs => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨t, c_end, hh⟩
    exact (hspec (regs ∘ e)).1.mp (hstepN_bwd t 0 regs c_end hh)
  · intro hdom
    have hdom' : (F (regs ∘ e)).Dom := hdom
    obtain ⟨t, _, ht⟩ := (hspec (regs ∘ e)).2 _ (Part.get_mem hdom')
    have hrun := hstepN_sim t 0 regs p.length _ ht
    exact ⟨t, _, by simpa [minskyStepN, liftProg_length] using hrun,
      by unfold minskyStep; rw [List.getElem?_eq_none (by simp)]⟩
  · intro regs' hmem
    rw [Part.mem_map_iff] at hmem
    obtain ⟨regs₁', hmem₁, rfl⟩ := hmem
    obtain ⟨t, ht, hrun⟩ := (hspec (regs ∘ e)).2 regs₁' hmem₁
    exact ⟨t, ht, by simpa [liftProg_length] using hstepN_sim t 0 regs p.length regs₁' hrun⟩

/-- Loop step lemma for `loopProg r body` (bounded total/partial iteration):
if `body` computes `F`, then `loopProg r body` iterates `r-- ; body` while `r > 0`. -/
theorem loopProg_step_zero {k : ℕ} (r : Fin k) (body : List (MinskyInstr k))
    (regs : Fin k → ℕ) (hz : regs r = 0) :
    minskyStep ⟨loopProg r body⟩ ⟨0, regs⟩ = some ⟨(loopProg r body).length, regs⟩ := by
  have h0 : (loopProg r body)[0]? = some (.decJump r (body.length + 1) 1) := rfl
  have hs := minskyStep_decJump_zero (M := ⟨loopProg r body⟩) (c := ⟨0, regs⟩) h0 hz
  simpa only [loopProg_length] using hs

/-- One full loop iteration of `loopProg r body` when `regs r = n + 1` and `body` finishes. -/
theorem loopProg_step_succ {k : ℕ} (r : Fin k) {body : List (MinskyInstr k)}
    (hs : StructuredProg body) {regs regs' : Fin k → ℕ} {t : ℕ} (ht : 0 < t)
    (hne : regs r ≠ 0)
    (hrun : minskyStepN ⟨body⟩ t ⟨0, Function.update regs r (regs r - 1)⟩ =
      some ⟨body.length, regs'⟩) :
    minskyStepN ⟨loopProg r body⟩ (1 + t) ⟨0, regs⟩ = some ⟨0, regs'⟩ := by
  have h0 : (loopProg r body)[0]? = some (.decJump r (body.length + 1) 1) := rfl
  have s0 := minskyStep_decJump_succ (M := ⟨loopProg r body⟩) (c := ⟨0, regs⟩) h0 hne
  have hblk : BlockContains ⟨loopProg r body⟩ 1
      (redirectProg (1 + body.length) 0 (shiftProg 1 body)) := by
    intro j hj
    unfold loopProg
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hj
  have eB := structured_embed_fwd hs hblk ht hrun
  simp only [Nat.add_zero] at eB
  exact detStepN_trans (f := minskyStep ⟨loopProg r body⟩) (by rw [detStepN_one]; exact s0) eB

/-- Backward decomposition of halting for `loopProg r body` when `regs r ≠ 0`. -/
theorem loopProg_halts_bwd_succ {k : ℕ} (r : Fin k) {body : List (MinskyInstr k)}
    (hs : StructuredProg body) (hpos : 0 < body.length)
    {t : ℕ} {regs : Fin k → ℕ} {c_end : MinskyConfig k} (hne : regs r ≠ 0)
    (hh : MinskyHaltsIn ⟨loopProg r body⟩ t ⟨0, regs⟩ c_end) :
    ∃ t₁ regs', 0 < t₁ ∧ t₁ < t ∧
      minskyStepN ⟨body⟩ t₁ ⟨0, Function.update regs r (regs r - 1)⟩ =
        some ⟨body.length, regs'⟩ ∧
      MinskyHaltsIn ⟨loopProg r body⟩ (t - (1 + t₁)) ⟨0, regs'⟩ c_end := by
  have h0 : (loopProg r body)[0]? = some (.decJump r (body.length + 1) 1) := rfl
  have s0 := minskyStep_decJump_succ (M := ⟨loopProg r body⟩) (c := ⟨0, regs⟩) h0 hne
  cases t with
  | zero =>
    obtain ⟨hrun, hnone⟩ := hh
    simp only [detStepN_zero, Option.some.injEq] at hrun
    subst hrun; rw [s0] at hnone; cases hnone
  | succ t =>
    obtain ⟨hrun, hnone⟩ := hh
    rw [detStepN_succ, s0, Option.bind_some] at hrun
    have hblk : BlockContains ⟨loopProg r body⟩ 1
        (redirectProg (1 + body.length) 0 (shiftProg 1 body)) := by
      intro j hj
      unfold loopProg
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hj
    obtain ⟨t₁, regs', ht₁pos, ht₁le, hrunB, hrem⟩ :=
      structured_embed_bwd hs hblk (c := ⟨0, Function.update regs r (regs r - 1)⟩) hpos ⟨hrun, hnone⟩
    refine ⟨t₁, regs', ht₁pos, by omega, hrunB, ?_⟩
    have hsub : t + 1 - (1 + t₁) = t - t₁ := by omega
    rwa [hsub]

/-! ### Basic Total `k`-Counter Gadgets -/

/-- No-op structured fragment (`inc r; dec r`, length `2`, `2` steps, preserves all registers). -/
def nopProg {k : ℕ} (r : Fin k) : List (MinskyInstr k) :=
  [.inc r 1, .decJump r 2 2]

/-- `nopProg r` preserves all registers. -/
theorem kSimulatesTotal_nop {k : ℕ} (r : Fin k) : KSimulatesTotal (nopProg r) id := by
  apply kSimulatesTotal_of_run
  · intro ins hins; simp only [nopProg, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl <;> simp [nopProg]
  · simp [nopProg]
  · intro regs
    refine ⟨2, by omega, ?_⟩
    have s1 : minskyStep ⟨nopProg r⟩ ⟨0, regs⟩ =
        some ⟨1, Function.update regs r (regs r + 1)⟩ := minskyStep_inc rfl
    have s2 : minskyStep ⟨nopProg r⟩ ⟨1, Function.update regs r (regs r + 1)⟩ =
        some ⟨2, regs⟩ := by
      rw [minskyStep_decJump_succ (c := ⟨1, Function.update regs r (regs r + 1)⟩) rfl (by simp)]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : j = r
      · subst j; simp
      · simp [Function.update_of_ne hj]
    simp only [minskyStepN, detStepN, s1, s2, Option.bind_some]
    rfl

/-- Increment register `r` by `1` (`[.inc r 1]`). -/
def incProg {k : ℕ} (r : Fin k) : List (MinskyInstr k) := [.inc r 1]

/-- `incProg r` computes `Function.update regs r (regs r + 1)`. -/
theorem kSimulatesTotal_inc {k : ℕ} (r : Fin k) :
    KSimulatesTotal (incProg r) (fun regs => Function.update regs r (regs r + 1)) := by
  apply kSimulatesTotal_of_run
  · intro ins hins; simp only [incProg, List.mem_singleton] at hins; subst hins; simp [incProg]
  · simp [incProg]
  · intro regs; exact ⟨1, by omega, by rw [minskyStepN, detStepN_one]; exact minskyStep_inc rfl⟩

/-- Saturating decrement of register `r` (`[.decJump r 1 1]`). -/
def decProg {k : ℕ} (r : Fin k) : List (MinskyInstr k) := [.decJump r 1 1]

/-- `decProg r` computes `Function.update regs r (regs r - 1)`. -/
theorem kSimulatesTotal_dec {k : ℕ} (r : Fin k) :
    KSimulatesTotal (decProg r) (fun regs => Function.update regs r (regs r - 1)) := by
  apply kSimulatesTotal_of_run
  · intro ins hins; simp only [decProg, List.mem_singleton] at hins; subst hins; simp [decProg]
  · simp [decProg]
  · intro regs
    refine ⟨1, by omega, ?_⟩
    rw [minskyStepN, detStepN_one]
    by_cases hz : regs r = 0
    · rw [minskyStep_decJump_zero (c := ⟨0, regs⟩) rfl hz]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : j = r
      · rcases hj with rfl; simp [hz]
      · simp [Function.update_of_ne hj]
    · exact minskyStep_decJump_succ (c := ⟨0, regs⟩) rfl hz

/-- Clear register `r` to `0` (`[.decJump r 1 0]`). -/
def clearProg {k : ℕ} (r : Fin k) : List (MinskyInstr k) := [.decJump r 1 0]

/-- `clearProg r` computes `Function.update regs r 0`. -/
theorem kSimulatesTotal_clear {k : ℕ} (r : Fin k) :
    KSimulatesTotal (clearProg r) (fun regs => Function.update regs r 0) := by
  apply kSimulatesTotal_of_run
  · intro ins hins; simp only [clearProg, List.mem_singleton] at hins; subst hins; simp [clearProg]
  · simp [clearProg]
  · intro regs
    generalize hn : regs r = n
    induction n generalizing regs with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      rw [minskyStepN, detStepN_one, minskyStep_decJump_zero (c := ⟨0, regs⟩) rfl hn]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : j = r
      · rcases hj with rfl; simp [hn]
      · simp [Function.update_of_ne hj]
    | succ n ih =>
      have s1 := minskyStep_decJump_succ (M := ⟨clearProg r⟩) (c := ⟨0, regs⟩) rfl
        (by dsimp only; omega)
      have hupd : Function.update regs r (regs r - 1) r = n := by simp [hn]
      obtain ⟨t, ht, hrun⟩ := ih (Function.update regs r (regs r - 1)) hupd
      refine ⟨1 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep ⟨clearProg r⟩)
        (by rw [detStepN_one]; exact s1) hrun
      simpa [minskyStepN, Function.update_idem] using hcomb

/-- Move-and-add `src` into `dst` (`src := 0`, `dst := dst + src`), for `src ≠ dst`. -/
def moveAddProg {k : ℕ} (src dst : Fin k) : List (MinskyInstr k) :=
  loopProg src (incProg dst)

/-- Exact specification of `moveAddProg src dst` for `src ≠ dst`. -/
theorem kSimulatesTotal_moveAdd {k : ℕ} {src dst : Fin k} (hne : src ≠ dst) :
    KSimulatesTotal (moveAddProg src dst)
      (fun regs => Function.update (Function.update regs dst (regs dst + regs src)) src 0) := by
  have hs := (kSimulatesTotal_inc dst).1
  apply kSimulatesTotal_of_run (structuredProg_loop src hs) (by simp)
  intro regs
  generalize hn : regs src = n
  induction n generalizing regs with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    rw [minskyStepN, detStepN_one, loopProg_step_zero src (incProg dst) regs hn]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    by_cases hjs : j = src
    · subst j; simp [hn]
    · by_cases hjd : j = dst
      · subst j; simp [Function.update_of_ne hjs]
      · simp [Function.update_of_ne hjs]
  | succ n ih =>
    have hbody : minskyStepN ⟨incProg dst⟩ 1 ⟨0, Function.update regs src (regs src - 1)⟩ =
        some ⟨(incProg dst).length,
          Function.update (Function.update regs src (regs src - 1)) dst (regs dst + 1)⟩ := by
      rw [minskyStepN, detStepN_one, minskyStep_inc (c := ⟨0, _⟩) rfl]
      simp [incProg, Function.update_of_ne hne.symm]
    have hstep := loopProg_step_succ src hs (by omega : 0 < 1) (by omega : regs src ≠ 0) hbody
    set regs₁ := Function.update (Function.update regs src (regs src - 1)) dst (regs dst + 1)
    have hsrc₁ : regs₁ src = n := by simp [regs₁, Function.update_of_ne hne, hn]
    obtain ⟨t, ht, hrun⟩ := ih regs₁ hsrc₁
    refine ⟨1 + 1 + t, by omega, ?_⟩
    have hcomb := detStepN_trans (f := minskyStep ⟨loopProg src (incProg dst)⟩) hstep hrun
    rw [minskyStepN, hcomb]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    by_cases hjs : j = src
    · subst j; simp
    · by_cases hjd : j = dst
      · subst j
        simp only [Function.update_of_ne hjs, Function.update_self, regs₁, hn]
        omega
      · simp [Function.update_of_ne hjs, Function.update_of_ne hjd, regs₁]

/-- Copy-and-add `src` into `dst` using scratch `tmp` (which starts at `0` and returns to `0`). -/
def copyAddProg {k : ℕ} (src dst tmp : Fin k) : List (MinskyInstr k) :=
  seqProg (loopProg src (seqProg (incProg dst) (incProg tmp))) (moveAddProg tmp src)

/-- Exact specification of `copyAddProg src dst tmp` when `src, dst, tmp` are pairwise distinct. -/
theorem kSimulatesTotal_copyAdd {k : ℕ} {src dst tmp : Fin k}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) :
    KSimulatesTotal (copyAddProg src dst tmp)
      (fun regs => Function.update
        (Function.update (Function.update regs dst (regs dst + regs src)) src (regs src + regs tmp))
        tmp 0) := by
  have hbody := kSimulatesTotal_seq (kSimulatesTotal_inc dst) (kSimulatesTotal_inc tmp)
  have hloop : KSimulatesTotal (loopProg src (seqProg (incProg dst) (incProg tmp)))
      (fun regs => Function.update
        (Function.update (Function.update regs dst (regs dst + regs src)) tmp (regs tmp + regs src))
        src 0) := by
    apply kSimulatesTotal_of_run (structuredProg_loop src hbody.1) (by simp)
    intro regs
    generalize hn : regs src = n
    induction n generalizing regs with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      rw [minskyStepN, detStepN_one, loopProg_step_zero src _ regs hn]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjs : j = src
      · subst j; simp [hn]
      · by_cases hjt : j = tmp
        · subst j; simp [Function.update_of_ne hjs]
        · by_cases hjd : j = dst
          · subst j; simp [Function.update_of_ne hjs]
          · simp [Function.update_of_ne hjs]
    | succ n ih =>
      obtain ⟨tb, htb, hrunB⟩ := (hbody.2.2 (Function.update regs src (regs src - 1))).2 _
        (Part.mem_some _)
      have hstep := loopProg_step_succ src hbody.1 htb (by omega : regs src ≠ 0) hrunB
      set regs₁ := Function.update
        (Function.update (Function.update regs src (regs src - 1)) dst
          (Function.update regs src (regs src - 1) dst + 1)) tmp
        (Function.update (Function.update regs src (regs src - 1)) dst
          (Function.update regs src (regs src - 1) dst + 1) tmp + 1)
      have hsrc₁ : regs₁ src = n := by
        simp [regs₁, Function.update_of_ne h2, Function.update_of_ne h1, hn]
      obtain ⟨t, ht, hrun⟩ := ih regs₁ hsrc₁
      refine ⟨1 + tb + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep ⟨loopProg src _⟩) hstep hrun
      rw [minskyStepN, hcomb]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjs : j = src
      · subst j; simp
      · by_cases hjt : j = tmp
        · subst j
          simp only [Function.update_of_ne hjs, Function.update_self, regs₁,
            Function.update_of_ne h3.symm, hn]
          omega
        · by_cases hjd : j = dst
          · subst j
            simp only [Function.update_of_ne hjs, Function.update_of_ne hjt, Function.update_self,
              regs₁, hn]
            omega
          · simp [Function.update_of_ne hjs, Function.update_of_ne hjt, Function.update_of_ne hjd,
              regs₁]
  have hseq := kSimulatesTotal_seq hloop (kSimulatesTotal_moveAdd h2.symm)
  have heq : (fun (regs : Fin k → ℕ) => Function.update
      (Function.update (Function.update (Function.update (Function.update regs dst (regs dst + regs src))
        tmp (regs tmp + regs src)) src 0) src
        (Function.update (Function.update (Function.update regs dst (regs dst + regs src))
          tmp (regs tmp + regs src)) src 0 src +
        Function.update (Function.update (Function.update regs dst (regs dst + regs src))
          tmp (regs tmp + regs src)) src 0 tmp)) tmp 0) =
      (fun (regs : Fin k → ℕ) => Function.update
        (Function.update (Function.update regs dst (regs dst + regs src)) src (regs src + regs tmp))
        tmp 0) := by
    funext regs j
    by_cases hjt : j = tmp
    · subst j; simp
    · by_cases hjs : j = src
      · subst j; simp [Function.update_of_ne h2, Function.update_of_ne h2.symm, Nat.add_comm]
      · by_cases hjd : j = dst
        · subst j; simp [Function.update_of_ne h3, Function.update_of_ne h1.symm]
        · simp [Function.update_of_ne hjt, Function.update_of_ne hjs, Function.update_of_ne hjd]
  rwa [heq] at hseq

/-- Subtract `src` from `dst` (`dst := dst - src`, `src := 0`) for `src ≠ dst`. -/
def subMoveProg {k : ℕ} (src dst : Fin k) : List (MinskyInstr k) :=
  loopProg src (decProg dst)

/-- Exact specification of `subMoveProg src dst` for `src ≠ dst`. -/
theorem kSimulatesTotal_subMove {k : ℕ} {src dst : Fin k} (hne : src ≠ dst) :
    KSimulatesTotal (subMoveProg src dst)
      (fun regs => Function.update (Function.update regs dst (regs dst - regs src)) src 0) := by
  have hs := (kSimulatesTotal_dec dst).1
  apply kSimulatesTotal_of_run (structuredProg_loop src hs) (by simp)
  intro regs
  generalize hn : regs src = n
  induction n generalizing regs with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    rw [minskyStepN, detStepN_one, loopProg_step_zero src (decProg dst) regs hn]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    by_cases hjs : j = src
    · subst j; simp [hn]
    · by_cases hjd : j = dst
      · subst j; simp [Function.update_of_ne hjs]
      · simp [Function.update_of_ne hjs]
  | succ n ih =>
    obtain ⟨tb, htb, hrunB⟩ :=
      ((kSimulatesTotal_dec dst).2.2 (Function.update regs src (regs src - 1))).2 _ (Part.mem_some _)
    have hstep := loopProg_step_succ src hs htb (by omega : regs src ≠ 0) hrunB
    set regs₁ := Function.update (Function.update regs src (regs src - 1)) dst
      (Function.update regs src (regs src - 1) dst - 1)
    have hsrc₁ : regs₁ src = n := by simp [regs₁, Function.update_of_ne hne, hn]
    obtain ⟨t, ht, hrun⟩ := ih regs₁ hsrc₁
    refine ⟨1 + tb + t, by omega, ?_⟩
    have hcomb := detStepN_trans (f := minskyStep ⟨loopProg src (decProg dst)⟩) hstep hrun
    rw [minskyStepN, hcomb]
    refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
    by_cases hjs : j = src
    · subst j; simp
    · by_cases hjd : j = dst
      · subst j
        simp only [Function.update_of_ne hjs, Function.update_self, regs₁, hn]
        omega
      · simp [Function.update_of_ne hjs, Function.update_of_ne hjd, regs₁]

/-- Multiply-and-add `a * b` into `dst` (preserving `a` and `b`, assuming `t1 = t2 = 0` at entry
and restoring `t1 = t2 = 0`). Requires `a, b, dst, t1, t2` pairwise distinct except `a = b` is
allowed! -/
def mulAddProg {k : ℕ} (a b dst t1 t2 : Fin k) : List (MinskyInstr k) :=
  seqProg (copyAddProg a t1 t2) (loopProg t1 (copyAddProg b dst t2))

/-- Precondition-guarded total run specification for structured arithmetic gadgets. -/
def KRunsOn {k : ℕ} (p : List (MinskyInstr k)) (Pre : (Fin k → ℕ) → Prop)
    (f : (Fin k → ℕ) → (Fin k → ℕ)) : Prop :=
  StructuredProg p ∧ 0 < p.length ∧
  ∀ regs, Pre regs → ∃ t > 0, minskyStepN ⟨p⟩ t ⟨0, regs⟩ = some ⟨p.length, f regs⟩

/-- Any `KSimulatesTotal` satisfies `KRunsOn` for any precondition. -/
theorem kRunsOn_of_total {k : ℕ} {p : List (MinskyInstr k)} {f : (Fin k → ℕ) → (Fin k → ℕ)}
    {Pre : (Fin k → ℕ) → Prop} (h : KSimulatesTotal p f) : KRunsOn p Pre f :=
  ⟨h.1, h.2.1, fun regs _ => (h.2.2 regs).2 (f regs) (Part.mem_some _)⟩

/-- Sequential composition for `KRunsOn`. -/
theorem kRunsOn_seq {k : ℕ} {p₁ p₂ : List (MinskyInstr k)}
    {P₁ P₂ : (Fin k → ℕ) → Prop} {f₁ f₂ : (Fin k → ℕ) → (Fin k → ℕ)}
    (h₁ : KRunsOn p₁ P₁ f₁) (h₂ : KRunsOn p₂ P₂ f₂) (himp : ∀ r, P₁ r → P₂ (f₁ r)) :
    KRunsOn (seqProg p₁ p₂) P₁ (fun r => f₂ (f₁ r)) := by
  obtain ⟨hs₁, hpos₁, hr₁⟩ := h₁
  obtain ⟨hs₂, hpos₂, hr₂⟩ := h₂
  have hblk₁ : BlockContains ⟨seqProg p₁ p₂⟩ 0
      (redirectProg (0 + p₁.length) p₁.length (shiftProg 0 p₁)) := by
    rw [Nat.zero_add, shiftProg_zero, redirectProg_self]
    intro j hj
    simp only [seqProg, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hblk₂ : BlockContains ⟨seqProg p₁ p₂⟩ p₁.length
      (redirectProg (p₁.length + p₂.length) (p₁.length + p₂.length) (shiftProg p₁.length p₂)) := by
    rw [redirectProg_shift_self]
    intro j hj
    rw [shiftProg_length] at hj
    simp only [seqProg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hj)]
  refine ⟨structuredProg_seq hs₁ hs₂, by simp; omega, fun regs hpre => ?_⟩
  obtain ⟨t₁, ht₁, hrun₁⟩ := hr₁ regs hpre
  obtain ⟨t₂, ht₂, hrun₂⟩ := hr₂ (f₁ regs) (himp regs hpre)
  have e₁ := structured_embed_fwd hs₁ hblk₁ ht₁ hrun₁
  have e₂ := structured_embed_fwd hs₂ hblk₂ ht₂ hrun₂
  simp only [Nat.add_zero] at e₁ e₂
  exact ⟨t₁ + t₂, by omega, by
    simpa [minskyStepN, seqProg_length] using detStepN_trans (f := minskyStep ⟨seqProg p₁ p₂⟩) e₁ e₂⟩

/-- Conditional zero-branching for `KRunsOn`. -/
theorem kRunsOn_ifZero {k : ℕ} (r : Fin k) {pZ pP : List (MinskyInstr k)}
    {PZ PP : (Fin k → ℕ) → Prop} {fZ fP : (Fin k → ℕ) → (Fin k → ℕ)}
    (hZ : KRunsOn pZ PZ fZ) (hP : KRunsOn pP PP fP) :
    KRunsOn (ifZeroProg r pZ pP)
      (fun regs => (regs r = 0 → PZ regs) ∧ (regs r ≠ 0 → PP regs))
      (fun regs => if regs r = 0 then fZ regs else fP regs) := by
  obtain ⟨hsZ, _, hrZ⟩ := hZ
  obtain ⟨hsP, _, hrP⟩ := hP
  set P := ifZeroProg r pZ pP
  have h0 : P[0]? = some (.decJump r 1 (pZ.length + 1)) := by simp [P, ifZeroProg]
  have hinc : P[pZ.length + 1]? = some (.inc r (pZ.length + 2)) := by
    unfold P ifZeroProg; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  have hblkZ : BlockContains ⟨P⟩ 1
      (redirectProg (1 + pZ.length) (pZ.length + pP.length + 2) (shiftProg 1 pZ)) := by
    intro j hj
    have hj' : j < pZ.length := by simpa using hj
    unfold P ifZeroProg; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hj'), List.getElem?_eq_getElem (by simpa using hj')]
  have hblkP : BlockContains ⟨P⟩ (pZ.length + 2)
      (redirectProg (pZ.length + 2 + pP.length) (pZ.length + 2 + pP.length)
        (shiftProg (pZ.length + 2) pP)) := by
    rw [redirectProg_shift_self]
    intro j hj
    have hj' : j < pP.length := by simpa using hj
    unfold P ifZeroProg; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    have hsub : pZ.length + 2 + j - 1 - pZ.length - 1 = j := by omega
    simp only [List.length_singleton, redirectProg_length, shiftProg_length, hsub]
    rw [List.getElem?_eq_getElem (by simpa using hj')]
  refine ⟨structuredProg_ifZero r hsZ hsP, by simp [P], fun regs ⟨hpreZ, hpreP⟩ => ?_⟩
  by_cases hz : regs r = 0
  · simp only [hz, ↓reduceIte]
    have s0 := minskyStep_decJump_zero (M := ⟨P⟩) (c := ⟨0, regs⟩) h0 hz
    obtain ⟨t, ht, hrun⟩ := hrZ regs (hpreZ hz)
    have eZ := structured_embed_fwd hsZ hblkZ ht hrun
    simp only [Nat.add_zero] at eZ
    exact ⟨1 + t, by omega, by
      simpa [minskyStepN, P, ifZeroProg_length] using detStepN_trans (f := minskyStep ⟨P⟩)
        (by rw [detStepN_one]; exact s0) eZ⟩
  · simp only [hz, ↓reduceIte]
    have s0 := minskyStep_decJump_succ (M := ⟨P⟩) (c := ⟨0, regs⟩) h0 hz
    have s1 : minskyStep ⟨P⟩ ⟨pZ.length + 1, Function.update regs r (regs r - 1)⟩ =
        some ⟨pZ.length + 2, regs⟩ := by
      rw [minskyStep_inc (M := ⟨P⟩) (c := ⟨pZ.length + 1, Function.update regs r (regs r - 1)⟩) hinc]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj : j = r
      · subst j; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
      · simp [Function.update_of_ne hj]
    have h01 : minskyStepN ⟨P⟩ 2 ⟨0, regs⟩ = some ⟨pZ.length + 2, regs⟩ := by
      simp [minskyStepN, detStepN, s0, s1]
    obtain ⟨t, ht, hrun⟩ := hrP regs (hpreP hz)
    have eP := structured_embed_fwd hsP hblkP ht hrun
    simp only [Nat.add_zero] at eP
    have hlen : pZ.length + 2 + pP.length = P.length := by simp [P, ifZeroProg_length]; omega
    exact ⟨2 + t, by omega, by simpa [minskyStepN, hlen] using detStepN_trans (f := minskyStep ⟨P⟩) h01 eP⟩

/-- Congruence for `KRunsOn` on inputs satisfying the precondition. -/
theorem kRunsOn_congr {k : ℕ} {p : List (MinskyInstr k)} {Pre : (Fin k → ℕ) → Prop}
    {f g : (Fin k → ℕ) → (Fin k → ℕ)} (h : KRunsOn p Pre f)
    (heq : ∀ r, Pre r → f r = g r) : KRunsOn p Pre g :=
  ⟨h.1, h.2.1, fun r hr => by rw [← heq r hr]; exact h.2.2 r hr⟩

/-- Exact `KRunsOn` specification of `mulAddProg a b dst t1 t2` when `t1 = t2 = 0` at entry
(preserves `a` and `b`, allows `a = b` for squaring, and restores `t1 = t2 = 0`). -/
theorem kRunsOn_mulAdd {k : ℕ} {a b dst t1 t2 : Fin k}
    (ha1 : a ≠ t1) (ha2 : a ≠ t2) (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hbd : b ≠ dst)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2) :
    KRunsOn (mulAddProg a b dst t1 t2)
      (fun regs => regs t1 = 0 ∧ regs t2 = 0)
      (fun regs => Function.update regs dst (regs dst + regs a * regs b)) := by
  have hcopy1 := kSimulatesTotal_copyAdd ha1 ha2 h12
  have hbody := kSimulatesTotal_copyAdd hbd hb2 hd2
  have hloop : KRunsOn (loopProg t1 (copyAddProg b dst t2))
      (fun regs => regs t2 = 0)
      (fun regs => Function.update (Function.update regs dst (regs dst + regs t1 * regs b)) t1 0) := by
    refine ⟨structuredProg_loop t1 hbody.1, by simp, fun regs ht2 => ?_⟩
    generalize hn : regs t1 = n
    induction n generalizing regs with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      rw [minskyStepN, detStepN_one, loopProg_step_zero t1 _ regs hn]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hj1 : j = t1
      · rcases hj1 with rfl; simp [hn]
      · by_cases hjd : j = dst
        · rcases hjd with rfl; simp [Function.update_of_ne hj1, hn]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hjd]
    | succ n ih =>
      obtain ⟨tb, htb, hrunB⟩ :=
        (hbody.2.2 (Function.update regs t1 (regs t1 - 1))).2 _ (Part.mem_some _)
      have hstep := loopProg_step_succ t1 hbody.1 htb (by omega : regs t1 ≠ 0) hrunB
      set r0 := Function.update regs t1 (regs t1 - 1)
      set r1 := Function.update
        (Function.update (Function.update r0 dst (r0 dst + r0 b)) b (r0 b + r0 t2)) t2 0
      have hr1_t2 : r1 t2 = 0 := by simp [r1]
      have hr1_t1 : r1 t1 = n := by
        simp [r1, r0, Function.update_of_ne h12, Function.update_of_ne hb1.symm,
          Function.update_of_ne hd1.symm, hn]
      obtain ⟨t, ht, hrun⟩ := ih r1 hr1_t2 hr1_t1
      refine ⟨1 + tb + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep ⟨loopProg t1 _⟩) hstep hrun
      rw [minskyStepN, hcomb]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      have hr0_b : r0 b = regs b := Function.update_of_ne hb1 _ _
      have hr0_t2 : r0 t2 = 0 := by simp [r0, Function.update_of_ne h12.symm, ht2]
      have hr1_b : r1 b = regs b := by simp [r1, Function.update_of_ne hb2, hr0_b, hr0_t2]
      by_cases hj1 : j = t1
      · subst j; simp
      · by_cases hjd : j = dst
        · subst j
          simp only [Function.update_of_ne hj1, Function.update_self, hr1_t1, hr1_b, hn]
          have hr1_d : r1 dst = regs dst + regs b := by
            simp [r1, r0, Function.update_of_ne hd2, Function.update_of_ne hbd.symm,
              Function.update_of_ne hd1, hr0_b]
          rw [hr1_d]; ring
        · by_cases hj2 : j = t2
          · subst j; simp [Function.update_of_ne hj1, Function.update_of_ne hjd, ht2, hr1_t2]
          · by_cases hjb : j = b
            · subst j; simp [Function.update_of_ne hj1, Function.update_of_ne hjd, hr1_b]
            · simp [Function.update_of_ne hj1, Function.update_of_ne hjd, r1, r0,
                Function.update_of_ne hj2, Function.update_of_ne hjb]
  have hseq := kRunsOn_seq (kRunsOn_of_total (Pre := fun r => r t1 = 0 ∧ r t2 = 0) hcopy1) hloop
    (fun r _ => by simp)
  apply kRunsOn_congr hseq
  intro regs ⟨ht1, ht2⟩
  funext j
  by_cases hj1 : j = t1
  · subst j; simp [ht1, Function.update_of_ne hd1.symm]
  · by_cases hjd : j = dst
    · subst j
      have hb_eq : Function.update (Function.update (Function.update regs t1 (regs t1 + regs a))
          a (regs a + regs t2)) t2 0 b = regs b := by
        by_cases hab : b = a
        · subst b; simp [Function.update_of_ne ha2, ht2]
        · simp [Function.update_of_ne hb2, Function.update_of_ne hab, Function.update_of_ne hb1]
      have hd_eq : Function.update (Function.update (Function.update regs t1 (regs t1 + regs a))
          a (regs a + regs t2)) t2 0 dst = regs dst := by
        by_cases had : dst = a
        · subst dst; simp [Function.update_of_ne ha2, ht2]
        · simp [Function.update_of_ne hd2, Function.update_of_ne had, Function.update_of_ne hd1]
      rw [Function.update_of_ne hj1, Function.update_self, hd_eq, hb_eq]
      simp [Function.update_of_ne h12, Function.update_of_ne ha1.symm, ht1]
    · by_cases hj2 : j = t2
      · subst j; simp [Function.update_of_ne hj1, Function.update_of_ne hjd, ht2]
      · by_cases hja : j = a
        · subst j; simp [Function.update_of_ne hj1, Function.update_of_ne hjd,
            Function.update_of_ne hj2, ht2]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hjd,
            Function.update_of_ne hj2, Function.update_of_ne hja]

/-- Three-instruction destructive strict comparison loop: sets `flag := 1` iff `t1 < t2`
(assuming `flag = 0` at entry). -/
def cmpLoopProg {k : ℕ} (t1 t2 flag : Fin k) : List (MinskyInstr k) :=
  [.decJump t2 3 1, .decJump t1 2 0, .inc flag 3]

/-- Exact specification of `cmpLoopProg` followed by clearing `t1` and `t2`. -/
def ltFlagProg {k : ℕ} (a b flag t1 t2 t3 : Fin k) : List (MinskyInstr k) :=
  seqProg (copyAddProg a t1 t3)
    (seqProg (copyAddProg b t2 t3)
      (seqProg (cmpLoopProg t1 t2 flag)
        (seqProg (clearProg t1) (clearProg t2))))

/-- `cmpLoopProg` computes `flag := if t1 < t2 then 1 else 0` (modifying only `t1, t2, flag`). -/
theorem kRunsOn_cmpLoop {k : ℕ} {t1 t2 flag : Fin k}
    (h12 : t1 ≠ t2) (h1f : t1 ≠ flag) (h2f : t2 ≠ flag) :
    KRunsOn (cmpLoopProg t1 t2 flag) (fun r => r flag = 0)
      (fun r => Function.update
        (Function.update (Function.update r t1 (r t1 - r t2)) t2 (r t2 - r t1 - 1))
        flag (if r t1 < r t2 then 1 else 0)) := by
  have hs : StructuredProg (cmpLoopProg t1 t2 flag) := by
    intro ins hins
    simp only [cmpLoopProg, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> simp [cmpLoopProg]
  refine ⟨hs, by simp [cmpLoopProg], fun regs hfl => ?_⟩
  generalize ha : regs t1 = n1
  generalize hb : regs t2 = n2
  induction n1 generalizing regs n2 with
  | zero =>
    cases n2 with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      rw [minskyStepN, detStepN_one, minskyStep_decJump_zero (c := ⟨0, regs⟩) rfl hb]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjf : j = flag
      · rcases hjf with rfl; simp [ha, hb, hfl]
      · by_cases hj2 : j = t2
        · rcases hj2 with rfl; simp [Function.update_of_ne hjf, ha, hb]
        · by_cases hj1 : j = t1
          · rcases hj1 with rfl; simp [Function.update_of_ne hjf, Function.update_of_ne hj2, ha, hb]
          · simp [Function.update_of_ne hjf, Function.update_of_ne hj2, Function.update_of_ne hj1]
    | succ m2 =>
      have s1 := minskyStep_decJump_succ (M := ⟨cmpLoopProg t1 t2 flag⟩) (c := ⟨0, regs⟩) rfl
        (by dsimp only; omega)
      have s2 := minskyStep_decJump_zero (M := ⟨cmpLoopProg t1 t2 flag⟩)
        (c := ⟨1, Function.update regs t2 (regs t2 - 1)⟩) rfl
        (by dsimp only; rw [Function.update_of_ne h12, ha])
      have s3 := minskyStep_inc (M := ⟨cmpLoopProg t1 t2 flag⟩)
        (c := ⟨2, Function.update regs t2 (regs t2 - 1)⟩) rfl
      refine ⟨3, by omega, ?_⟩
      have h123 : minskyStepN ⟨cmpLoopProg t1 t2 flag⟩ 3 ⟨0, regs⟩ =
          some ⟨3, Function.update (Function.update regs t2 (regs t2 - 1)) flag
            (Function.update regs t2 (regs t2 - 1) flag + 1)⟩ := by
        simp [minskyStepN, detStepN, s1, s2, s3]
      rw [h123]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjf : j = flag
      · rcases hjf with rfl; simp [ha, hb, Function.update_of_ne h2f.symm, hfl]
      · by_cases hj2 : j = t2
        · rcases hj2 with rfl; simp [Function.update_of_ne hjf, ha, hb]
        · by_cases hj1 : j = t1
          · rcases hj1 with rfl; simp [Function.update_of_ne hjf, Function.update_of_ne hj2, ha]
          · simp [Function.update_of_ne hjf, Function.update_of_ne hj2, Function.update_of_ne hj1]
  | succ m1 ih =>
    cases n2 with
    | zero =>
      refine ⟨1, by omega, ?_⟩
      rw [minskyStepN, detStepN_one, minskyStep_decJump_zero (c := ⟨0, regs⟩) rfl hb]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjf : j = flag
      · rcases hjf with rfl; simp [ha, hb, hfl]
      · by_cases hj2 : j = t2
        · rcases hj2 with rfl; simp [Function.update_of_ne hjf, ha, hb]
        · by_cases hj1 : j = t1
          · rcases hj1 with rfl; simp [Function.update_of_ne hjf, Function.update_of_ne hj2, ha, hb]
          · simp [Function.update_of_ne hjf, Function.update_of_ne hj2, Function.update_of_ne hj1]
    | succ m2 =>
      have s1 := minskyStep_decJump_succ (M := ⟨cmpLoopProg t1 t2 flag⟩) (c := ⟨0, regs⟩) rfl
        (by dsimp only; omega)
      have s2 := minskyStep_decJump_succ (M := ⟨cmpLoopProg t1 t2 flag⟩)
        (c := ⟨1, Function.update regs t2 (regs t2 - 1)⟩) rfl
        (by dsimp only; rw [Function.update_of_ne h12, ha]; omega)
      set regs' := Function.update (Function.update regs t2 (regs t2 - 1)) t1
        (Function.update regs t2 (regs t2 - 1) t1 - 1)
      have h12_s : minskyStepN ⟨cmpLoopProg t1 t2 flag⟩ 2 ⟨0, regs⟩ = some ⟨0, regs'⟩ := by
        simp [minskyStepN, detStepN, s1, s2, regs']
      have hf' : regs' flag = 0 := by
        simp [regs', Function.update_of_ne h1f.symm, Function.update_of_ne h2f.symm, hfl]
      have ha' : regs' t1 = m1 := by simp [regs', Function.update_of_ne h12, ha]
      have hb' : regs' t2 = m2 := by simp [regs', Function.update_of_ne h12.symm, hb]
      obtain ⟨t, ht, hrun⟩ := ih regs' hf' ha' m2 hb'
      refine ⟨2 + t, by omega, ?_⟩
      have hcomb := detStepN_trans (f := minskyStep ⟨cmpLoopProg t1 t2 flag⟩) h12_s hrun
      rw [minskyStepN, hcomb]
      refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
      by_cases hjf : j = flag
      · subst j
        simp only [Function.update_self, ha, hb, ha', hb']
        split_ifs <;> omega
      · by_cases hj2 : j = t2
        · subst j
          simp only [Function.update_of_ne hjf, Function.update_self, ha, hb, ha', hb']
          omega
        · by_cases hj1 : j = t1
          · subst j
            simp only [Function.update_of_ne hjf, Function.update_of_ne hj2, Function.update_self,
              ha, hb, ha', hb']
            omega
          · simp [Function.update_of_ne hjf, Function.update_of_ne hj2, Function.update_of_ne hj1,
              regs']

/-- Non-destructive strict comparison: sets `flag := if regs a < regs b then 1 else 0`
(preserving `a, b` and leaving `t1 = t2 = t3 = 0`). -/
theorem kRunsOn_ltFlag {k : ℕ} {a b flag t1 t2 t3 : Fin k}
    (ha1 : a ≠ t1) (ha2 : a ≠ t2) (ha3 : a ≠ t3) (haf : a ≠ flag)
    (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hb3 : b ≠ t3) (hbf : b ≠ flag)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (h1f : t1 ≠ flag) (h2f : t2 ≠ flag) (h3f : t3 ≠ flag) :
    KRunsOn (ltFlagProg a b flag t1 t2 t3)
      (fun r => r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => Function.update r flag (if r a < r b then 1 else 0)) := by
  have hc1 := kRunsOn_of_total (Pre := fun r => r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
    (kSimulatesTotal_copyAdd ha1 ha3 h13)
  have hc2 := kRunsOn_of_total (Pre := fun r => r flag = 0) (kSimulatesTotal_copyAdd hb2 hb3 h23)
  have hcmp := kRunsOn_cmpLoop h12 h1f h2f
  have hcl1 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear t1)
  have hcl2 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear t2)
  have s45 := kRunsOn_seq hcl1 hcl2 (fun _ _ => trivial)
  have s345 := kRunsOn_seq hcmp s45 (fun _ _ => trivial)
  have s2345 := kRunsOn_seq hc2 s345 (fun r hf => by
    simp [Function.update_of_ne h3f.symm, Function.update_of_ne hbf.symm,
      Function.update_of_ne h2f.symm, hf])
  have s12345 := kRunsOn_seq hc1 s2345 (fun r ⟨hf, _, _, _⟩ => by
    simp [Function.update_of_ne h3f.symm, Function.update_of_ne haf.symm,
      Function.update_of_ne h1f.symm, hf])
  apply kRunsOn_congr s12345
  intro r ⟨hf, ht1, ht2, ht3⟩
  set r1 := Function.update (Function.update (Function.update r t1 (r t1 + r a)) a (r a + r t3)) t3 0
  set r2 := Function.update (Function.update (Function.update r1 t2 (r1 t2 + r1 b)) b (r1 b + r1 t3)) t3 0
  have hr1_t1 : r1 t1 = r a := by simp [r1, Function.update_of_ne h13, Function.update_of_ne ha1.symm, ht1]
  have hr1_t2 : r1 t2 = 0 := by
    simp [r1, Function.update_of_ne h23, Function.update_of_ne ha2.symm, Function.update_of_ne h12.symm, ht2]
  have hr1_t3 : r1 t3 = 0 := by simp [r1]
  have hr1_a : r1 a = r a := by simp [r1, Function.update_of_ne ha3, ht3]
  have hr1_b : r1 b = r b := by
    by_cases hab : b = a
    · subst b; exact hr1_a
    · simp [r1, Function.update_of_ne hb3, Function.update_of_ne hab, Function.update_of_ne hb1]
  have hr2_t1 : r2 t1 = r a := by
    simp [r2, Function.update_of_ne h13, Function.update_of_ne hb1.symm, Function.update_of_ne h12, hr1_t1]
  have hr2_t2 : r2 t2 = r b := by
    simp [r2, Function.update_of_ne h23, Function.update_of_ne hb2.symm, hr1_t2, hr1_b]
  funext j
  by_cases hjf : j = flag
  · subst j
    simp only [Function.update_of_ne h2f.symm, Function.update_of_ne h1f.symm, Function.update_self,
      hr2_t1, hr2_t2]
  · by_cases hj2 : j = t2
    · subst j; simp [Function.update_of_ne h2f, ht2]
    · by_cases hj1 : j = t1
      · subst j; simp [Function.update_of_ne h1f, Function.update_of_ne h12, ht1]
      · by_cases hj3 : j = t3
        · subst j; simp [Function.update_of_ne h3f, Function.update_of_ne h23.symm,
            Function.update_of_ne h13.symm, r2, ht3]
        · by_cases hjb : j = b
          · subst j
            simp [Function.update_of_ne hjf, Function.update_of_ne hj2,
              Function.update_of_ne hj1, r2, Function.update_of_ne hb3, hr1_b, hr1_t3]
          · by_cases hja : j = a
            · subst j
              simp [Function.update_of_ne hjf, Function.update_of_ne hj2,
                Function.update_of_ne hj1, r2, Function.update_of_ne ha3, Function.update_of_ne hjb,
                hr1_a]
            · simp [Function.update_of_ne hjf, Function.update_of_ne hj2,
                Function.update_of_ne hj1, r2, r1, Function.update_of_ne hj3,
                Function.update_of_ne hjb, hja]

/-- Non-destructive Cantor-style `Nat.pair` gadget: sets `out := Nat.pair (regs a) (regs b)`
(assuming `out = flag = t1 = t2 = t3 = 0`, preserving `a, b`, restoring scratch to `0`). -/
def pairProg {k : ℕ} (a b out flag t1 t2 t3 : Fin k) : List (MinskyInstr k) :=
  seqProg (ltFlagProg a b flag t1 t2 t3)
    (ifZeroProg flag
      (seqProg (mulAddProg a a out t1 t2) (seqProg (copyAddProg a out t1) (copyAddProg b out t1)))
      (seqProg (clearProg flag) (seqProg (mulAddProg b b out t1 t2) (copyAddProg a out t1))))

/-- Exact `KRunsOn` specification of `pairProg` when all `7` registers are pairwise distinct. -/
theorem kRunsOn_pair {k : ℕ} {a b out flag t1 t2 t3 : Fin k}
    (ha_o : a ≠ out) (ha_f : a ≠ flag) (ha1 : a ≠ t1) (ha2 : a ≠ t2) (ha3 : a ≠ t3)
    (hb_o : b ≠ out) (hb_f : b ≠ flag) (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hb3 : b ≠ t3)
    (ho_f : out ≠ flag) (ho1 : out ≠ t1) (ho2 : out ≠ t2) (_ho3 : out ≠ t3)
    (hf1 : flag ≠ t1) (hf2 : flag ≠ t2) (hf3 : flag ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    KRunsOn (pairProg a b out flag t1 t2 t3)
      (fun r => r out = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => Function.update r out (Nat.pair (r a) (r b))) := by
  have hlt := kRunsOn_ltFlag ha1 ha2 ha3 ha_f hb1 hb2 hb3 hb_f h12 h13 h23 hf1.symm hf2.symm hf3.symm
  have hge_branch : KRunsOn
      (seqProg (mulAddProg a a out t1 t2) (seqProg (copyAddProg a out t1) (copyAddProg b out t1)))
      (fun r => r out = 0 ∧ r t1 = 0 ∧ r t2 = 0)
      (fun r => Function.update r out (r a * r a + r a + r b)) := by
    have m1 := kRunsOn_mulAdd ha1 ha2 ha1 ha2 ha_o ho1 ho2 h12
    have m1' : KRunsOn (mulAddProg a a out t1 t2) (fun r => r out = 0 ∧ r t1 = 0 ∧ r t2 = 0)
        (fun r => Function.update r out (r out + r a * r a)) :=
      ⟨m1.1, m1.2.1, fun r ⟨_, h1, h2⟩ => m1.2.2 r ⟨h1, h2⟩⟩
    have c1 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_copyAdd ha_o ha1 ho1)
    have c2 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_copyAdd hb_o hb1 ho1)
    have s := kRunsOn_seq m1' (kRunsOn_seq c1 c2 (fun _ _ => trivial)) (fun _ _ => trivial)
    apply kRunsOn_congr s
    intro r ⟨ho, ht1, ht2⟩
    set r1 := Function.update r out (r out + r a * r a)
    set r2 := Function.update (Function.update (Function.update r1 out (r1 out + r1 a)) a (r1 a + r1 t1)) t1 0
    have hr1_o : r1 out = r a * r a := by simp [r1, ho]
    have hr1_a : r1 a = r a := by simp [r1, Function.update_of_ne ha_o]
    have hr1_b : r1 b = r b := by simp [r1, Function.update_of_ne hb_o]
    have hr1_t1 : r1 t1 = 0 := by simp [r1, Function.update_of_ne ho1.symm, ht1]
    have hr2_o : r2 out = r a * r a + r a := by
      simp [r2, Function.update_of_ne ho1, Function.update_of_ne ha_o.symm, hr1_o, hr1_a]
    have hr2_a : r2 a = r a := by simp [r2, Function.update_of_ne ha1, hr1_a, hr1_t1]
    have hr2_b : r2 b = r b := by
      by_cases hab : b = a
      · subst b; exact hr2_a
      · simp [r2, Function.update_of_ne hb1, Function.update_of_ne hab,
          Function.update_of_ne hb_o, hr1_b]
    have hr2_t1 : r2 t1 = 0 := by simp [r2]
    funext j
    by_cases hjo : j = out
    · subst j
      simp [Function.update_of_ne ho1, Function.update_of_ne hb_o.symm, hr2_o, hr2_b]
    · by_cases hj1 : j = t1
      · subst j; simp [Function.update_of_ne hjo, ht1]
      · by_cases hjb : j = b
        · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hj1, hr2_b, hr2_t1]
        · by_cases hja : j = a
          · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hj1,
              Function.update_of_ne hjb, hr2_a]
          · simp [Function.update_of_ne hjo, Function.update_of_ne hj1,
              Function.update_of_ne hjb, r2, r1, Function.update_of_ne hja]
  have hlt_branch : KRunsOn
      (seqProg (clearProg flag) (seqProg (mulAddProg b b out t1 t2) (copyAddProg a out t1)))
      (fun r => r out = 0 ∧ r t1 = 0 ∧ r t2 = 0)
      (fun r => Function.update (Function.update r flag 0) out (r b * r b + r a)) := by
    have cl := kRunsOn_of_total (Pre := fun r => r out = 0 ∧ r t1 = 0 ∧ r t2 = 0)
      (kSimulatesTotal_clear flag)
    have m2 := kRunsOn_mulAdd hb1 hb2 hb1 hb2 hb_o ho1 ho2 h12
    have c1 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_copyAdd ha_o ha1 ho1)
    have s := kRunsOn_seq cl (kRunsOn_seq m2 c1 (fun _ _ => trivial))
      (fun r ⟨_, ht1, ht2⟩ => ⟨by simp [Function.update_of_ne hf1.symm, ht1],
        by simp [Function.update_of_ne hf2.symm, ht2]⟩)
    apply kRunsOn_congr s
    intro r ⟨ho, ht1, ht2⟩
    set r1 := Function.update (Function.update r flag 0) out
      (Function.update r flag 0 out + Function.update r flag 0 b * Function.update r flag 0 b)
    have hr1_o : r1 out = r b * r b := by
      simp [r1, Function.update_of_ne ho_f, Function.update_of_ne hb_f, ho]
    have hr1_a : r1 a = r a := by
      simp [r1, Function.update_of_ne ha_o, Function.update_of_ne ha_f]
    have hr1_t1 : r1 t1 = 0 := by
      simp [r1, Function.update_of_ne ho1.symm, Function.update_of_ne hf1.symm, ht1]
    have hr1_f : r1 flag = 0 := by simp [r1, Function.update_of_ne ho_f.symm]
    funext j
    by_cases hjo : j = out
    · subst j
      simp [Function.update_of_ne ho1, Function.update_of_ne ha_o.symm, hr1_o, hr1_a]
    · by_cases hjf : j = flag
      · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hf1,
          Function.update_of_ne ha_f.symm, hr1_f]
      · by_cases hj1 : j = t1
        · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hjf, ht1]
        · by_cases hja : j = a
          · subst j; simp [Function.update_of_ne hjo, Function.update_of_ne hjf,
              Function.update_of_ne hj1, hr1_a, hr1_t1]
          · simp [Function.update_of_ne hjo, Function.update_of_ne hjf,
              Function.update_of_ne hj1, r1, Function.update_of_ne hja]
  have hbranch := kRunsOn_ifZero flag hge_branch hlt_branch
  have hfull := kRunsOn_seq
    (kRunsOn_congr (Pre := fun r => r out = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      ⟨hlt.1, hlt.2.1, fun r ⟨_, hf, h1, h2, h3⟩ => hlt.2.2 r ⟨hf, h1, h2, h3⟩⟩
      (fun _ _ => rfl))
    hbranch
    (fun r ⟨ho, _, h1, h2, _⟩ =>
      ⟨fun _ => ⟨by simp [Function.update_of_ne ho_f, ho],
        by simp [Function.update_of_ne hf1.symm, h1], by simp [Function.update_of_ne hf2.symm, h2]⟩,
       fun _ => ⟨by simp [Function.update_of_ne ho_f, ho],
        by simp [Function.update_of_ne hf1.symm, h1], by simp [Function.update_of_ne hf2.symm, h2]⟩⟩)
  apply kRunsOn_congr hfull
  intro r ⟨_, hf, _, _, _⟩
  funext j
  by_cases hltab : r a < r b
  · simp only [hltab, ↓reduceIte, Function.update_self, one_ne_zero, Nat.pair]
    by_cases hjo : j = out
    · subst j; simp [Function.update_of_ne ha_f, Function.update_of_ne hb_f]
    · by_cases hjf : j = flag
      · subst j; simp [Function.update_of_ne hjo, hf]
      · simp [Function.update_of_ne hjo, Function.update_of_ne hjf]
  · simp only [hltab, ↓reduceIte, Function.update_self, Nat.pair]
    by_cases hjo : j = out
    · subst j; simp [Function.update_of_ne ha_f, Function.update_of_ne hb_f]
    · by_cases hjf : j = flag
      · subst j; simp [Function.update_of_ne hjo, hf]
      · simp [Function.update_of_ne hjo, Function.update_of_ne hjf]

/-- Non-destructive Cantor-style `Nat.unpair` gadget using 10 fixed registers `Fin 10`:
input in `0`, outputs `outL = 1`, `outR = 2`, scratch `s = 3`, `sq = 4`, `diff = 5`,
`flag = 6`, `t1 = 7`, `t2 = 8`, `t3 = 9` (all `≥ 1` start at `0`, scratch `≥ 3` restored to `0`). -/
def unpairCoreProg : List (MinskyInstr 10) :=
  let x : Fin 10 := 0; let outL : Fin 10 := 1; let outR : Fin 10 := 2
  let s : Fin 10 := 3; let sq : Fin 10 := 4; let diff : Fin 10 := 5
  let flag : Fin 10 := 6; let t1 : Fin 10 := 7; let t2 : Fin 10 := 8; let t3 : Fin 10 := 9
  let sqrtStep :=
    seqProg (incProg s)
      (seqProg (mulAddProg s s sq t1 t2)
        (seqProg (decProg s)
          (seqProg (ltFlagProg x sq flag t1 t2 t3)
            (seqProg (clearProg sq)
              (ifZeroProg flag (seqProg (incProg s) (incProg flag)) (clearProg flag))))))
  let sqrtPhase := seqProg (incProg flag) (loopProg flag sqrtStep)
  let diffPhase :=
    seqProg (mulAddProg s s sq t1 t2)
      (seqProg (copyAddProg x diff t1) (subMoveProg sq diff))
  let splitPhase :=
    seqProg (ltFlagProg diff s flag t1 t2 t3)
      (ifZeroProg flag
        (seqProg (copyAddProg s outL t1)
          (seqProg (subMoveProg s diff) (moveAddProg diff outR)))
        (seqProg (clearProg flag) (seqProg (moveAddProg diff outL) (moveAddProg s outR))))
  seqProg sqrtPhase (seqProg diffPhase splitPhase)

/-- Exact `KRunsOn` specification of `unpairCoreProg` on `Fin 10`:
sets `regs 1 := (Nat.unpair (regs 0)).1`, `regs 2 := (Nat.unpair (regs 0)).2`, preserves `regs 0`,
and restores registers `3..9` to `0`. -/
theorem kRunsOn_unpairCore :
    KRunsOn unpairCoreProg
      (fun r => ∀ i : Fin 10, i.val ≠ 0 → r i = 0)
      (fun r => Function.update (Function.update r 1 (Nat.unpair (r 0)).1) 2 (Nat.unpair (r 0)).2) := by
  let x : Fin 10 := 0; let outL : Fin 10 := 1; let outR : Fin 10 := 2
  let s : Fin 10 := 3; let sq : Fin 10 := 4; let diff : Fin 10 := 5
  let flag : Fin 10 := 6; let t1 : Fin 10 := 7; let t2 : Fin 10 := 8; let t3 : Fin 10 := 9
  let sqrtStep :=
    seqProg (incProg s)
      (seqProg (mulAddProg s s sq t1 t2)
        (seqProg (decProg s)
          (seqProg (ltFlagProg x sq flag t1 t2 t3)
            (seqProg (clearProg sq)
              (ifZeroProg flag (seqProg (incProg s) (incProg flag)) (clearProg flag))))))
  have hstep : KRunsOn sqrtStep
      (fun r => r sq = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => if r x < (r s + 1) * (r s + 1) then r
        else Function.update (Function.update r s (r s + 1)) flag 1) := by
    have p1 := kRunsOn_of_total (Pre := fun r => r sq = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (kSimulatesTotal_inc s)
    have p2 := kRunsOn_mulAdd (a := s) (b := s) (dst := sq) (t1 := t1) (t2 := t2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have p2' : KRunsOn (mulAddProg s s sq t1 t2)
        (fun r => r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
        (fun r => Function.update r sq (r sq + r s * r s)) :=
      ⟨p2.1, p2.2.1, fun r ⟨_, h1, h2, _⟩ => p2.2.2 r ⟨h1, h2⟩⟩
    have p3 := kRunsOn_of_total (Pre := fun r => r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (kSimulatesTotal_dec s)
    have p4 := kRunsOn_ltFlag (a := x) (b := sq) (flag := flag) (t1 := t1) (t2 := t2) (t3 := t3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have p5 := kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear sq)
    have p6 := kRunsOn_ifZero flag
      (kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_seq (kSimulatesTotal_inc s) (kSimulatesTotal_inc flag)))
      (kRunsOn_of_total (Pre := fun _ => True) (kSimulatesTotal_clear flag))
    have s56 := kRunsOn_seq p5 p6 (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    have s456 := kRunsOn_seq p4 s56 (fun _ _ => trivial)
    have s3456 := kRunsOn_seq p3 s456 (fun r ⟨hf, h1, h2, h3⟩ =>
      ⟨by simpa [s, flag] using hf, by simpa [s, t1] using h1,
       by simpa [s, t2] using h2, by simpa [s, t3] using h3⟩)
    have s23456 := kRunsOn_seq p2' s3456 (fun r ⟨hf, h1, h2, h3⟩ =>
      ⟨by simpa [sq, flag] using hf, by simpa [sq, t1] using h1,
       by simpa [sq, t2] using h2, by simpa [sq, t3] using h3⟩)
    have s123456 := kRunsOn_seq p1 s23456 (fun r ⟨_, hf, h1, h2, h3⟩ =>
      ⟨by simpa [s, flag] using hf, by simpa [s, t1] using h1,
       by simpa [s, t2] using h2, by simpa [s, t3] using h3⟩)
    apply kRunsOn_congr s123456
    intro r ⟨hsq, hf, h1, h2, h3⟩
    funext j
    by_cases hlt : r x < (r s + 1) * (r s + 1)
    · simp only [hlt, ↓reduceIte]
      fin_cases j <;> simp [x, s, sq, flag, hsq, hf, hlt]
    · simp only [hlt, ↓reduceIte]
      fin_cases j <;> simp [x, s, sq, flag, hsq, hlt]
  have hsqrtLoop : KRunsOn (seqProg (incProg flag) (loopProg flag sqrtStep))
      (fun r => r s = 0 ∧ r sq = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => Function.update r s (Nat.sqrt (r x))) := by
    have hloop : KRunsOn (loopProg flag sqrtStep)
        (fun r => r s ≤ Nat.sqrt (r x) ∧ r sq = 0 ∧ r flag = 1 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
        (fun r => Function.update (Function.update r s (Nat.sqrt (r x))) flag 0) := by
      refine ⟨structuredProg_loop flag hstep.1, by simp, fun r hpre => ?_⟩
      generalize hd : Nat.sqrt (r x) - r s = d
      induction d generalizing r with
      | zero =>
        rcases hpre with ⟨hle, hsq, hfl, h1, h2, h3⟩
        have hseq : r s = Nat.sqrt (r x) := by omega
        have hlt : r x < (r s + 1) * (r s + 1) := by rw [hseq]; exact Nat.lt_succ_sqrt (r x)
        set r0 := Function.update r flag (r flag - 1)
        have hpre0 : r0 sq = 0 ∧ r0 flag = 0 ∧ r0 t1 = 0 ∧ r0 t2 = 0 ∧ r0 t3 = 0 := by
          refine ⟨by simpa [r0, sq, flag] using hsq, by simp [r0, hfl],
            by simpa [r0, t1, flag] using h1, by simpa [r0, t2, flag] using h2,
            by simpa [r0, t3, flag] using h3⟩
        obtain ⟨tb, htb, hrunB⟩ := hstep.2.2 r0 hpre0
        have hrx0 : r0 x = r x := by simp [r0, x, flag]
        have hrs0 : r0 s = r s := by simp [r0, s, flag]
        simp only [hrx0, hrs0, hlt, ↓reduceIte] at hrunB
        have hs1 := loopProg_step_succ flag hstep.1 htb (by omega : r flag ≠ 0) hrunB
        have hs2 := loopProg_step_zero flag sqrtStep r0 (by simp [r0, hfl])
        refine ⟨1 + tb + 1, by omega, ?_⟩
        have hcomb := detStepN_trans (f := minskyStep ⟨loopProg flag sqrtStep⟩) hs1
          (by rw [detStepN_one]; exact hs2)
        rw [minskyStepN, hcomb]
        refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
        fin_cases j <;> simp [r0, s, flag, hseq, hfl]
      | succ d ih =>
        rcases hpre with ⟨hle, hsq, hfl, h1, h2, h3⟩
        have hlt_sq : (r s + 1) * (r s + 1) ≤ r x := by
          have hle1 : r s + 1 ≤ Nat.sqrt (r x) := by omega
          exact Nat.le_trans (Nat.mul_le_mul hle1 hle1) (Nat.sqrt_le (r x))
        have hnotlt : ¬ r x < (r s + 1) * (r s + 1) := by omega
        set r0 := Function.update r flag (r flag - 1)
        have hpre0 : r0 sq = 0 ∧ r0 flag = 0 ∧ r0 t1 = 0 ∧ r0 t2 = 0 ∧ r0 t3 = 0 := by
          refine ⟨by simpa [r0, sq, flag] using hsq, by simp [r0, hfl],
            by simpa [r0, t1, flag] using h1, by simpa [r0, t2, flag] using h2,
            by simpa [r0, t3, flag] using h3⟩
        obtain ⟨tb, htb, hrunB⟩ := hstep.2.2 r0 hpre0
        have hrx0 : r0 x = r x := by simp [r0, x, flag]
        have hrs0 : r0 s = r s := by simp [r0, s, flag]
        simp only [hrx0, hrs0, hnotlt, ↓reduceIte] at hrunB
        have hs1 := loopProg_step_succ flag hstep.1 htb (by omega : r flag ≠ 0) hrunB
        set r1 := Function.update (Function.update r0 s (r s + 1)) flag 1
        have hr1_s : r1 s = r s + 1 := by simp [r1, s, flag]
        have hr1_x : r1 x = r x := by simp [r1, r0, x, s, flag]
        have hle1 : r1 s ≤ Nat.sqrt (r1 x) := by rw [hr1_s, hr1_x]; omega
        have hsq1 : r1 sq = 0 := by simpa [r1, r0, sq, s, flag] using hsq
        have hfl1 : r1 flag = 1 := by simp [r1]
        have h1' : r1 t1 = 0 := by simpa [r1, r0, t1, s, flag] using h1
        have h2' : r1 t2 = 0 := by simpa [r1, r0, t2, s, flag] using h2
        have h3' : r1 t3 = 0 := by simpa [r1, r0, t3, s, flag] using h3
        have hd1 : Nat.sqrt (r1 x) - r1 s = d := by rw [hr1_s, hr1_x]; omega
        obtain ⟨t, ht, hrun⟩ := ih r1 ⟨hle1, hsq1, hfl1, h1', h2', h3'⟩ hd1
        refine ⟨1 + tb + t, by omega, ?_⟩
        have hcomb := detStepN_trans (f := minskyStep ⟨loopProg flag sqrtStep⟩) hs1 hrun
        rw [minskyStepN, hcomb]
        refine congrArg some (MinskyConfig.ext rfl fun j => ?_)
        fin_cases j <;> simp [r1, r0, x, s, flag]
    have hseq := kRunsOn_seq
      (kRunsOn_of_total (Pre := fun r => r s = 0 ∧ r sq = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
        (kSimulatesTotal_inc flag)) hloop
      (fun r ⟨hs, hsq, hf, h1, h2, h3⟩ =>
        ⟨by simp [s, flag, hs], by simpa [sq, flag] using hsq, by simp [hf],
         by simpa [t1, flag] using h1, by simpa [t2, flag] using h2, by simpa [t3, flag] using h3⟩)
    apply kRunsOn_congr hseq
    intro r ⟨_, _, hf, _, _, _⟩
    funext j; fin_cases j <;> simp [x, s, flag, hf]
  have hdiffPhase : KRunsOn
      (seqProg (mulAddProg s s sq t1 t2) (seqProg (copyAddProg x diff t1) (subMoveProg sq diff)))
      (fun r => r sq = 0 ∧ r diff = 0 ∧ r t1 = 0 ∧ r t2 = 0)
      (fun r => Function.update r diff (r x - r s * r s)) := by
    have m := kRunsOn_mulAdd (a := s) (b := s) (dst := sq) (t1 := t1) (t2 := t2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c := kRunsOn_of_total (Pre := fun _ => True)
      (kSimulatesTotal_copyAdd (src := x) (dst := diff) (tmp := t1) (by decide) (by decide) (by decide))
    have sb := kRunsOn_of_total (Pre := fun _ => True)
      (kSimulatesTotal_subMove (src := sq) (dst := diff) (by decide))
    have hseq := kRunsOn_seq m (kRunsOn_seq c sb (fun _ _ => trivial)) (fun _ _ => trivial)
    apply kRunsOn_congr ⟨hseq.1, hseq.2.1, fun r ⟨_, _, h1, h2⟩ => hseq.2.2 r ⟨h1, h2⟩⟩
    intro r ⟨hsq, hdiff, h1, _⟩
    funext j; fin_cases j <;> simp [x, s, sq, diff, t1, hsq, hdiff, h1]
  have hsplitPhase : KRunsOn
      (seqProg (ltFlagProg diff s flag t1 t2 t3)
        (ifZeroProg flag
          (seqProg (copyAddProg s outL t1) (seqProg (subMoveProg s diff) (moveAddProg diff outR)))
          (seqProg (clearProg flag) (seqProg (moveAddProg diff outL) (moveAddProg s outR)))))
      (fun r => r outL = 0 ∧ r outR = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => Function.update (Function.update (Function.update (Function.update r outL
        (if r diff < r s then r diff else r s)) outR
        (if r diff < r s then r s else r diff - r s)) diff 0) s 0) := by
    have hlt := kRunsOn_ltFlag (a := diff) (b := s) (flag := flag) (t1 := t1) (t2 := t2) (t3 := t3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have bZ := kRunsOn_of_total (Pre := fun _ => True)
      (kSimulatesTotal_seq
        (kSimulatesTotal_copyAdd (src := s) (dst := outL) (tmp := t1) (by decide) (by decide) (by decide))
        (kSimulatesTotal_seq (kSimulatesTotal_subMove (src := s) (dst := diff) (by decide))
          (kSimulatesTotal_moveAdd (src := diff) (dst := outR) (by decide))))
    have bP := kRunsOn_of_total (Pre := fun _ => True)
      (kSimulatesTotal_seq (kSimulatesTotal_clear flag)
        (kSimulatesTotal_seq (kSimulatesTotal_moveAdd (src := diff) (dst := outL) (by decide))
          (kSimulatesTotal_moveAdd (src := s) (dst := outR) (by decide))))
    have hif := kRunsOn_ifZero flag bZ bP
    have hlt' : KRunsOn (ltFlagProg diff s flag t1 t2 t3)
        (fun r => r outL = 0 ∧ r outR = 0 ∧ r flag = 0 ∧ r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
        (fun r => Function.update r flag (if r diff < r s then 1 else 0)) :=
      ⟨hlt.1, hlt.2.1, fun r ⟨_, _, hf, h1, h2, h3⟩ => hlt.2.2 r ⟨hf, h1, h2, h3⟩⟩
    have hseq := kRunsOn_seq hlt' hif (fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    apply kRunsOn_congr hseq
    intro r ⟨hL, hR, hf, h1, _, _⟩
    funext j
    by_cases hds : r diff < r s
    · fin_cases j <;> simp [outL, outR, s, diff, flag, t1, hL, hR, hf, h1, hds]
    · fin_cases j <;> simp [outL, outR, s, diff, flag, t1, hL, hR, hf, h1, hds]
  have hdiffPhase' : KRunsOn
      (seqProg (mulAddProg s s sq t1 t2) (seqProg (copyAddProg x diff t1) (subMoveProg sq diff)))
      (fun r => r outL = 0 ∧ r outR = 0 ∧ r sq = 0 ∧ r diff = 0 ∧ r flag = 0 ∧
        r t1 = 0 ∧ r t2 = 0 ∧ r t3 = 0)
      (fun r => Function.update r diff (r x - r s * r s)) :=
    ⟨hdiffPhase.1, hdiffPhase.2.1, fun r ⟨_, _, hsq, hdiff, _, h1, h2, _⟩ =>
      hdiffPhase.2.2 r ⟨hsq, hdiff, h1, h2⟩⟩
  have h23 := kRunsOn_seq hdiffPhase' hsplitPhase
    (fun r ⟨hL, hR, _, _, hf, h1, h2, h3⟩ =>
      ⟨by simpa [outL, diff] using hL, by simpa [outR, diff] using hR,
       by simpa [flag, diff] using hf, by simpa [t1, diff] using h1,
       by simpa [t2, diff] using h2, by simpa [t3, diff] using h3⟩)
  have hsqrtLoop' : KRunsOn (seqProg (incProg flag) (loopProg flag sqrtStep))
      (fun r => ∀ i : Fin 10, i.val ≠ 0 → r i = 0)
      (fun r => Function.update r s (Nat.sqrt (r x))) :=
    ⟨hsqrtLoop.1, hsqrtLoop.2.1, fun r h => hsqrtLoop.2.2 r
      ⟨h s (by decide), h sq (by decide), h flag (by decide), h t1 (by decide),
       h t2 (by decide), h t3 (by decide)⟩⟩
  have h123 := kRunsOn_seq hsqrtLoop' h23
    (fun r h =>
      ⟨by simpa [outL, s] using h outL (by decide), by simpa [outR, s] using h outR (by decide),
       by simpa [sq, s] using h sq (by decide), by simpa [diff, s] using h diff (by decide),
       by simpa [flag, s] using h flag (by decide), by simpa [t1, s] using h t1 (by decide),
       by simpa [t2, s] using h t2 (by decide), by simpa [t3, s] using h t3 (by decide)⟩)
  unfold unpairCoreProg
  apply kRunsOn_congr h123
  intro r h
  funext j
  fin_cases j
  · simp [x, outL, outR, s, diff]
  · simp [Nat.unpair, x, outL, outR, s, diff]; split_ifs <;> rfl
  · simp [Nat.unpair, x, outL, outR, s, diff]; split_ifs <;> rfl
  · simp [x, outL, outR, s, diff, h 3 (by decide)]
  · simp [x, outL, outR, s, diff]
  · simp [x, outL, outR, s, diff, h 5 (by decide)]
  · simp [x, outL, outR, s, diff]
  · simp [x, outL, outR, s, diff]
  · simp [x, outL, outR, s, diff]
  · simp [x, outL, outR, s, diff]


/-- Precondition-guarded partial simulation specification for a structured `k`-counter fragment. -/
def KPartOn {k : ℕ} (p : List (MinskyInstr k)) (Pre : (Fin k → ℕ) → Prop)
    (F : (Fin k → ℕ) →. (Fin k → ℕ)) : Prop :=
  StructuredProg p ∧ 0 < p.length ∧
  ∀ regs, Pre regs →
    (MinskyHaltsFrom ⟨p⟩ ⟨0, regs⟩ ↔ (F regs).Dom) ∧
    (∀ regs' ∈ F regs, ∃ t > 0, minskyStepN ⟨p⟩ t ⟨0, regs⟩ = some ⟨p.length, regs'⟩)

/-- Every `KRunsOn` yields `KPartOn` with `Part.some`. -/
theorem kPartOn_of_runsOn {k : ℕ} {p : List (MinskyInstr k)} {Pre : (Fin k → ℕ) → Prop}
    {f : (Fin k → ℕ) → (Fin k → ℕ)} (h : KRunsOn p Pre f) :
    KPartOn p Pre (fun r => Part.some (f r)) :=
  ⟨h.1, h.2.1, fun r hr =>
    ⟨⟨fun _ => trivial, fun _ => let ⟨t, _, ht⟩ := h.2.2 r hr;
      ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩,
     fun r' hmem => by rw [Part.mem_some_iff] at hmem; subst hmem; exact h.2.2 r hr⟩⟩

/-- Sequential composition for `KPartOn`. -/
theorem kPartOn_seq {k : ℕ} {p₁ p₂ : List (MinskyInstr k)}
    {P₁ P₂ : (Fin k → ℕ) → Prop} {F₁ F₂ : (Fin k → ℕ) →. (Fin k → ℕ)}
    (h₁ : KPartOn p₁ P₁ F₁) (h₂ : KPartOn p₂ P₂ F₂)
    (himp : ∀ r, P₁ r → ∀ r' ∈ F₁ r, P₂ r') :
    KPartOn (seqProg p₁ p₂) P₁ (fun r => (F₁ r).bind (fun x => F₂ x)) := by
  obtain ⟨hs₁, hpos₁, hspec₁⟩ := h₁
  obtain ⟨hs₂, hpos₂, hspec₂⟩ := h₂
  have hblk₁ : BlockContains ⟨seqProg p₁ p₂⟩ 0
      (redirectProg (0 + p₁.length) p₁.length (shiftProg 0 p₁)) := by
    rw [Nat.zero_add, shiftProg_zero, redirectProg_self]
    intro j hj
    simp only [seqProg, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hblk₂ : BlockContains ⟨seqProg p₁ p₂⟩ p₁.length
      (redirectProg (p₁.length + p₂.length) (p₁.length + p₂.length) (shiftProg p₁.length p₂)) := by
    rw [redirectProg_shift_self]
    intro j hj
    rw [shiftProg_length] at hj
    simp only [seqProg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hj)]
  refine ⟨structuredProg_seq hs₁ hs₂, by simp; omega, fun regs hpre => ?_⟩
  have hfwd : ∀ regs' ∈ (F₁ regs).bind (fun x => F₂ x),
      ∃ t > 0, minskyStepN ⟨seqProg p₁ p₂⟩ t ⟨0, regs⟩ = some ⟨(seqProg p₁ p₂).length, regs'⟩ := by
    intro regs' hmem
    obtain ⟨mid, hmid, hfin⟩ := Part.mem_bind_iff.mp hmem
    obtain ⟨t₁, ht₁, hrun₁⟩ := (hspec₁ regs hpre).2 mid hmid
    obtain ⟨t₂, ht₂, hrun₂⟩ := (hspec₂ mid (himp regs hpre mid hmid)).2 regs' hfin
    have e₁ := structured_embed_fwd hs₁ hblk₁ ht₁ hrun₁
    have e₂ := structured_embed_fwd hs₂ hblk₂ ht₂ hrun₂
    simp only [Nat.add_zero] at e₁ e₂
    exact ⟨t₁ + t₂, by omega, by
      simpa [minskyStepN, seqProg_length] using detStepN_trans (f := minskyStep ⟨seqProg p₁ p₂⟩) e₁ e₂⟩
  refine ⟨⟨?_, fun hd => let ⟨t, _, ht⟩ := hfwd _ (Part.get_mem hd);
    ⟨t, _, ht, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩⟩, hfwd⟩
  rintro ⟨t, c_end, hh⟩
  obtain ⟨t₁, mid, _, _, hrun₁, hrem⟩ :=
    structured_embed_bwd hs₁ hblk₁ (c := ⟨0, regs⟩) hpos₁ hh
  have hdom₁ : (F₁ regs).Dom := (hspec₁ regs hpre).1.mp ⟨t₁, ⟨p₁.length, mid⟩, hrun₁,
    by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
  have hmid_eq : mid = (F₁ regs).get hdom₁ := by
    obtain ⟨t₁', _, ht₁'⟩ := (hspec₁ regs hpre).2 _ (Part.get_mem hdom₁)
    have ⟨_, heq⟩ := minskyHaltsIn_unique
      ⟨hrun₁, by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
      ⟨ht₁', by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
    exact congrArg MinskyConfig.regs heq
  have hP₂ : P₂ mid := hmid_eq ▸ himp regs hpre _ (Part.get_mem hdom₁)
  obtain ⟨t₂, fin, _, _, hrun₂, _⟩ :=
    structured_embed_bwd hs₂ hblk₂ (c := ⟨0, mid⟩) hpos₂ hrem
  have hdom₂ : (F₂ mid).Dom := (hspec₂ mid hP₂).1.mp ⟨t₂, ⟨p₂.length, fin⟩, hrun₂,
    by unfold minskyStep; rw [List.getElem?_eq_none le_rfl]⟩
  exact Part.bind_dom.mpr ⟨hdom₁, hmid_eq ▸ hdom₂⟩

/-- Lifting `KPartOn` along an injective register map `e : Fin k₁ → Fin k₂`. -/
theorem kPartOn_lift {k₁ k₂ : ℕ} (e : Fin k₁ → Fin k₂) (he : Function.Injective e)
    {p : List (MinskyInstr k₁)} {Pre : (Fin k₁ → ℕ) → Prop} {F : (Fin k₁ → ℕ) →. (Fin k₁ → ℕ)}
    (hp : KPartOn p Pre F) :
    KPartOn (liftProg e p) (fun r => Pre (r ∘ e))
      (fun regs => (F (regs ∘ e)).map fun regs' => fun j =>
        if h : ∃ i, e i = j then regs' h.choose else regs j) := by
  classical
  obtain ⟨hs, hpos, hspec⟩ := hp
  have hwrap : KSimulates p (fun r => if Pre r then F r else
      ⟨MinskyHaltsFrom ⟨p⟩ ⟨0, r⟩,
        fun h => (Classical.choose (Classical.choose_spec h)).regs⟩) := by
    refine ⟨hs, hpos, fun r => ?_⟩
    by_cases hr : Pre r
    · simp only [hr, ↓reduceIte]; exact hspec r hr
    · simp only [hr, ↓reduceIte]
      refine ⟨trivial, fun r' hmem => ?_⟩
      obtain ⟨hdom, heq⟩ := hmem
      dsimp only at hdom heq
      have hdom' : ∃ t, ∃ c_end, MinskyHaltsIn ⟨p⟩ t ⟨0, r⟩ c_end := hdom
      have ⟨t, ce, hh⟩ := hdom'
      have hpc := structured_halts_at_length hs (by dsimp only; omega) hh
      have hpos_t : 0 < t := by
        cases t with
        | zero =>
          obtain ⟨h0, hnone⟩ := hh
          simp only [detStepN_zero, Option.some.injEq] at h0; subst h0
          obtain ⟨c', hs', _⟩ := structured_step_bounds (c := ⟨0, r⟩) hs hpos
          rw [hs'] at hnone; cases hnone
        | succ _ => exact Nat.succ_pos _
      have hce_eq : ce = Classical.choose (Classical.choose_spec hdom) :=
        (minskyHaltsIn_unique hh (Classical.choose_spec (Classical.choose_spec hdom))).2
      refine ⟨t, hpos_t, ?_⟩
      rw [← heq, ← hce_eq]
      exact hh.1.trans (congrArg some (MinskyConfig.ext hpc (fun _ => rfl)))
  have hlift := kSimulates_lift e he hwrap
  refine ⟨hlift.1, hlift.2.1, fun regs hpre => ?_⟩
  have h := hlift.2.2 regs
  simp only [hpre, ↓reduceIte] at h
  exact h


end PNP.Minsky61
