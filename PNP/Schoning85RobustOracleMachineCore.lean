/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Oracle Machines & Helping Classes (Schöning 1985 Core)

This module formalizes the concrete step-indexed deterministic oracle machine model,
transcript-agreement theory, and helping complexity classes introduced by Uwe Schöning
(*Robust algorithms: A different approach to oracles*, Theoretical Computer Science,
Vol. 40, pp. 57–66, 1985, `doi:10.1016/0304-3975(85)90158-6`).

## Key Components

1. **Self-Delimiting Bitstring Pairing & Polynomial Bounds:**
   - Binary words `Word := List Bool`, prefix-free encoding `encWord` / `encPair` / `decPair`,
     and concrete polynomial step bounds `polyBound c d n = c * (n + 1) ^ d + c` closed under
     addition, multiplication, and composition.
2. **Concrete Multi-Stack Deterministic Oracle Machine (`OracleMachine`):**
   - Finite syntax `Instr` (`halt`, `jump`, `push`, `popBranch`, `query`) operating on
     bit-stacks `regs : List Word`, where every instruction performs `O(1)` bit work and
     explicitly records oracle queries in `runWithTrace M A x steps`.
   - Fundamental resource bounds: every `t`-step run makes at most `t` queries, and every
     register and query word has length at most `x.length + t`.
3. **Transcript Consistency, Agreement, and Total Extension:**
   - Every concrete run produces a consistent query transcript (`runWithTrace_consistent`),
     depends only on the oracle values along its transcript (`runWithTrace_congr_of_agree`),
     and any finite consistent transcript extends to a total oracle (`extendTrace`,
     `extendTrace_agrees`).
4. **Concrete Complexity Classes & Structured Compiler (`Prog`):**
   - `InP`, `InNP`, `InCoNP`, `InPOracle`, `TuringPolyRed` (`≤_T^p`), `IsRobust`,
     `InPHelp` (`P_help(H)`), and `InP1Help` (`P_{1-help}(H)`), all grounded directly on
     `OracleMachine`.
   - Verified structured combinator layer `Prog` with `compileProg`, register-manipulation
     macros (`clearReg`, `revMove`, `copyReg`, `polyUnary`, `encPairProg`, `decPairProg`),
     explicit clocking (`clockedMachine`), and subroutine oracle composition (`composeOracle`).
5. **Hierarchy, Complement Closure, and Monotonicity:**
   - `InP ⊆ InPHelp H ⊆ InP1Help H` and `InPHelp H ⊆ InPOracle H`,
   - `InP H → InPHelp H L ↔ InP L`,
   - Complement closure `inPHelp_compl : InPHelp H L ↔ InPHelp H (fun x => !L x)`,
   - Turing-reducibility monotonicity `inPHelp_mono_turing` and `inP1Help_mono_turing`.
-/

namespace Schoning85

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- A finite query-answer transcript recorded chronologically during an oracle computation. -/
abbrev Trace := List (Word × Bool)

/-! ### Section 1: Polynomial Bounds and Self-Delimiting Pairing -/

/-- Concrete polynomial bound `c * (n + 1) ^ d + c` used uniformly across all complexity classes. -/
def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d + c

/-- `polyBound c d` is monotone in the input length `n`. -/
theorem polyBound_mono (c d : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ := by
  unfold polyBound
  have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d); omega

/-- `polyBound` is monotone in both the coefficient `c` and the degree `d`. -/
theorem polyBound_le_of_le {c₁ c₂ d₁ d₂ : Nat} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (n : Nat) :
    polyBound c₁ d₁ n ≤ polyBound c₂ d₂ n := by
  have hmul : c₁ * (n + 1) ^ d₁ ≤ c₂ * (n + 1) ^ d₂ :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd)
  unfold polyBound; omega

/-- Every positive-coefficient polynomial bound is at least `2 * c` and in particular positive. -/
theorem polyBound_pos {c : Nat} (hc : 1 ≤ c) (d n : Nat) : 1 ≤ polyBound c d n := by
  unfold polyBound; omega

/-- Any linear expression `a * n + b` is bounded by a `polyBound`. -/
theorem polyBound_linear_exists (a b : Nat) : ∃ c d, ∀ n, a * n + b ≤ polyBound c d n := by
  refine ⟨a + b + 1, 1, fun n => ?_⟩; unfold polyBound; simp only [Nat.pow_one]; nlinarith

/-- Sum of two `polyBound` functions is bounded by a single `polyBound`. -/
theorem polyBound_add_exists (c₁ d₁ c₂ d₂ : Nat) :
    ∃ c d, ∀ n, polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound c d n := by
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hm1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d₁ d₂))
  have hm2 := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d₁ d₂))
  unfold polyBound; nlinarith

/-- Product of two `polyBound` functions is bounded by a single `polyBound`. -/
theorem polyBound_mul_exists (c₁ d₁ c₂ d₂ : Nat) :
    ∃ c d, ∀ n, polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤ polyBound c d n := by
  refine ⟨4 * (c₁ + 1) * (c₂ + 1), d₁ + d₂, fun n => ?_⟩
  have h1 := Nat.one_le_pow d₁ (n + 1) (Nat.succ_pos n)
  have h2 := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hb1 : polyBound c₁ d₁ n ≤ 2 * (c₁ + 1) * (n + 1) ^ d₁ := by unfold polyBound; nlinarith
  have hb2 : polyBound c₂ d₂ n ≤ 2 * (c₂ + 1) * (n + 1) ^ d₂ := by unfold polyBound; nlinarith
  have hmul := Nat.mul_le_mul hb1 hb2
  have hrhs : (2 * (c₁ + 1) * (n + 1) ^ d₁) * (2 * (c₂ + 1) * (n + 1) ^ d₂) =
      4 * (c₁ + 1) * (c₂ + 1) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
  rw [hrhs] at hmul; exact Nat.le_trans hmul (Nat.le_add_right _ _)

/-- Composition of two `polyBound` functions is bounded by a single `polyBound`. -/
theorem polyBound_comp_exists (c₁ d₁ c₂ d₂ : Nat) :
    ∃ c d, ∀ n, polyBound c₂ d₂ (polyBound c₁ d₁ n) ≤ polyBound c d n := by
  refine ⟨c₂ * (2 * c₁ + 1) ^ d₂ + c₂, d₁ * d₂, fun n => ?_⟩
  have h1 := Nat.one_le_pow d₁ (n + 1) (Nat.succ_pos n)
  have hinner : polyBound c₁ d₁ n + 1 ≤ (2 * c₁ + 1) * (n + 1) ^ d₁ := by unfold polyBound; nlinarith
  have hpow : (polyBound c₁ d₁ n + 1) ^ d₂ ≤ (2 * c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂) := by
    simpa [Nat.mul_pow, ← Nat.pow_mul] using Nat.pow_le_pow_left hinner d₂
  have hmul : c₂ * (polyBound c₁ d₁ n + 1) ^ d₂ ≤ (c₂ * (2 * c₁ + 1) ^ d₂) * (n + 1) ^ (d₁ * d₂) := by
    calc c₂ * (polyBound c₁ d₁ n + 1) ^ d₂
        ≤ c₂ * ((2 * c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂)) := Nat.mul_le_mul_left c₂ hpow
      _ = (c₂ * (2 * c₁ + 1) ^ d₂) * (n + 1) ^ (d₁ * d₂) := by ring
  unfold polyBound
  exact Nat.add_le_add (Nat.le_trans hmul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) (Nat.le_add_left _ _)

/-- Self-delimiting 2-bit encoding of a binary word (`00` = `false`, `01` = `true`, `10` = end). -/
def encWord : Word → Word
  | [] => [true, false]
  | false :: rest => false :: false :: encWord rest
  | true :: rest => false :: true :: encWord rest

/-- Exact bit length of `encWord x`. -/
theorem encWord_length (x : Word) : (encWord x).length = 2 * x.length + 2 := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [encWord, ih] <;> omega

/-- Prefix-free pairing of two binary words: `encPair x y = encWord x ++ y`. -/
def encPair (x y : Word) : Word :=
  encWord x ++ y

/-- Exact bit length of `encPair x y`. -/
theorem encPair_length (x y : Word) : (encPair x y).length = 2 * x.length + 2 + y.length := by
  simp [encPair, encWord_length]

/-- Decoder for self-delimiting pairs `encWord x ++ y`, accumulating the prefix `x` in reverse. -/
def decPairAux : Word → Word → Option (Word × Word)
  | acc, false :: false :: rest => decPairAux (false :: acc) rest
  | acc, false :: true :: rest => decPairAux (true :: acc) rest
  | acc, true :: false :: rest => some (acc.reverse, rest)
  | _, _ => none

/-- Decode a self-delimiting pair `encPair x y` back into `some (x, y)`. -/
def decPair (w : Word) : Option (Word × Word) :=
  decPairAux [] w

private theorem decPairAux_encWord (acc x y : Word) :
    decPairAux acc (encWord x ++ y) = some (acc.reverse ++ x, y) := by
  induction x generalizing acc with
  | nil => simp [encWord, decPairAux]
  | cons b rest ih =>
    cases b <;> simp [encWord, decPairAux, ih, List.append_assoc]

/-- `decPair` is a left inverse to `encPair`. -/
theorem decPair_encPair (x y : Word) : decPair (encPair x y) = some (x, y) := by
  simpa [decPair, encPair] using decPairAux_encWord [] x y

/-- `encPair` is injective in both arguments. -/
theorem encPair_injective {x₁ y₁ x₂ y₂ : Word} (h : encPair x₁ y₁ = encPair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hdec : decPair (encPair x₁ y₁) = decPair (encPair x₂ y₂) := congrArg decPair h
  rw [decPair_encPair, decPair_encPair] at hdec
  injection hdec with hpair
  exact Prod.mk.inj hpair

/-! ### Section 2: Concrete Step-Indexed Deterministic Oracle Machine -/

/-- Elementary instructions of a deterministic multi-stack oracle machine. -/
inductive Instr : Type where
  -- Halt immediately and return `ans`.
  | halt (ans : Bool)
  -- Unconditionally jump to instruction index `next`.
  | jump (next : Nat)
  -- Push a single bit `b` onto stack register `r` and jump to `next`.
  | push (r : Nat) (b : Bool) (next : Nat)
  -- Inspect stack register `r`: jump to `onEmpty` if empty, else pop top bit and branch.
  | popBranch (r : Nat) (onEmpty onFalse onTrue : Nat)
  -- Query the oracle on the contents of register `r`, record `(q, ans)`, and branch.
  | query (r : Nat) (onFalse onTrue : Nat)
  deriving DecidableEq, Repr

/-- Concrete finite-syntax deterministic multi-stack oracle machine.
    Register `0` receives the input word `x`; there are `numRegs + 1` bit-stacks (`0 .. numRegs`). -/
structure OracleMachine where
  -- Number of auxiliary bit-stack registers beyond input register `0`.
  numRegs : Nat
  -- Finite instruction table indexed by `pc : Nat`.
  code : List Instr
  deriving DecidableEq, Repr

/-- Machine runtime configuration: program counter, bit-stack registers, and reverse query log. -/
structure Config where
  -- Current instruction pointer.
  pc : Nat
  -- Current contents of all bit-stack registers (`0 .. numRegs`).
  regs : List Word
  -- Chronologically reversed list of `(query, answer)` pairs issued so far.
  traceRev : Trace
  deriving DecidableEq, Repr

/-- Outcome of executing a single elementary machine step. -/
inductive StepResult where
  -- Machine halted with return value `ans` and reversed query log `traceRev`.
  | halted (ans : Bool) (traceRev : Trace)
  -- Machine transitioned to the next running configuration `cfg`.
  | running (cfg : Config)
  deriving DecidableEq, Repr

/-- Execute one elementary step of `M` with oracle `A` from configuration `cfg`. -/
def stepConfig (M : OracleMachine) (A : Word → Bool) (cfg : Config) : StepResult :=
  match M.code[cfg.pc]? with
  | none => .halted false cfg.traceRev
  | some (.halt ans) => .halted ans cfg.traceRev
  | some (.jump next) => .running ⟨next, cfg.regs, cfg.traceRev⟩
  | some (.push r b next) =>
      let w := cfg.regs.getD r []
      .running ⟨next, cfg.regs.set r (b :: w), cfg.traceRev⟩
  | some (.popBranch r onEmpty onFalse onTrue) =>
      match cfg.regs.getD r [] with
      | [] => .running ⟨onEmpty, cfg.regs, cfg.traceRev⟩
      | false :: rest => .running ⟨onFalse, cfg.regs.set r rest, cfg.traceRev⟩
      | true :: rest => .running ⟨onTrue, cfg.regs.set r rest, cfg.traceRev⟩
  | some (.query r onFalse onTrue) =>
      let q := cfg.regs.getD r []
      let ans := A q
      let next := if ans then onTrue else onFalse
      .running ⟨next, cfg.regs, (q, ans) :: cfg.traceRev⟩

/-- Run `M` with oracle `A` for at most `steps` steps starting from configuration `cfg`. -/
def runFrom (M : OracleMachine) (A : Word → Bool) : Nat → Config → Option (Bool × Trace)
  | 0, _ => none
  | steps + 1, cfg =>
      match stepConfig M A cfg with
      | .halted ans trRev => some (ans, trRev.reverse)
      | .running cfg' => runFrom M A steps cfg'

/-- Initial configuration of `M` on input word `x`: `pc = 0`, reg `0 = x`, regs `1..numRegs = []`. -/
def initConfig (M : OracleMachine) (x : Word) : Config :=
  ⟨0, x :: List.replicate M.numRegs [], []⟩

/-- Run `M` with oracle `A` on input `x` for at most `steps` steps, returning `(ans, trace)`. -/
def runWithTrace (M : OracleMachine) (A : Word → Bool) (x : Word) (steps : Nat) :
    Option (Bool × Trace) :=
  runFrom M A steps (initConfig M x)

/-- Monotonicity of `runFrom` in the step budget. -/
theorem runFrom_mono (M : OracleMachine) (A : Word → Bool) {t₁ t₂ : Nat} {cfg : Config}
    {res : Bool × Trace} (hle : t₁ ≤ t₂) (h : runFrom M A t₁ cfg = some res) :
    runFrom M A t₂ cfg = some res := by
  induction t₁ generalizing t₂ cfg with
  | zero => simp [runFrom] at h
  | succ k ih =>
    cases t₂ with
    | zero => omega
    | succ m =>
      simp only [runFrom] at h ⊢
      cases hstep : stepConfig M A cfg with
      | halted ans trRev =>
        rw [hstep] at h
        exact h
      | running cfg' =>
        rw [hstep] at h
        exact ih (Nat.le_of_succ_le_succ hle) h

/-- Monotonicity of `runWithTrace` in the step budget. -/
theorem runWithTrace_mono (M : OracleMachine) (A : Word → Bool) (x : Word) {t₁ t₂ : Nat}
    {res : Bool × Trace} (hle : t₁ ≤ t₂) (h : runWithTrace M A x t₁ = some res) :
    runWithTrace M A x t₂ = some res :=
  runFrom_mono M A hle h

/-- Uniqueness of halting outcomes across different step budgets. -/
theorem runWithTrace_unique (M : OracleMachine) (A : Word → Bool) (x : Word) {t₁ t₂ : Nat}
    {r₁ r₂ : Bool × Trace} (h₁ : runWithTrace M A x t₁ = some r₁)
    (h₂ : runWithTrace M A x t₂ = some r₂) : r₁ = r₂ := by
  cases Nat.le_total t₁ t₂ with
  | inl hle =>
    have h₁' := runWithTrace_mono M A x hle h₁
    rw [h₁'] at h₂
    exact Option.some.inj h₂
  | inr hle =>
    have h₂' := runWithTrace_mono M A x hle h₂
    rw [h₂'] at h₁
    exact (Option.some.inj h₁).symm

/-- Total number of bits stored across all registers of a machine configuration. -/
def totalBits (regs : List Word) : Nat :=
  (regs.map List.length).sum

private theorem getD_length_le_totalBits (regs : List Word) (r : Nat) :
    (regs.getD r []).length ≤ totalBits regs := by
  induction regs generalizing r with
  | nil => simp [totalBits]
  | cons w rest ih =>
    cases r with
    | zero => simp [totalBits]
    | succ k =>
      have hk := ih k
      simp only [List.getD_cons_succ, totalBits, List.map_cons, List.sum_cons] at hk ⊢
      omega

private theorem totalBits_set_le (regs : List Word) (r : Nat) (w : Word) :
    totalBits (regs.set r w) ≤ totalBits regs + w.length := by
  induction regs generalizing r with
  | nil => simp [totalBits]
  | cons u rest ih =>
    cases r with
    | zero =>
      simp [totalBits]
      omega
    | succ k =>
      have hk := ih k
      simp only [List.set_cons_succ, totalBits, List.map_cons, List.sum_cons] at hk ⊢
      omega

private theorem totalBits_set_push (regs : List Word) (r : Nat) (b : Bool) :
    totalBits (regs.set r (b :: regs.getD r [])) ≤ totalBits regs + 1 := by
  induction regs generalizing r with
  | nil => simp [totalBits]
  | cons u rest ih =>
    cases r with
    | zero => simp [totalBits]; omega
    | succ k =>
      have hk := ih k
      simp only [List.set_cons_succ, List.getD_cons_succ, totalBits, List.map_cons,
        List.sum_cons] at hk ⊢
      omega

private theorem totalBits_set_pop (regs : List Word) (r : Nat) {b : Bool} {rest : Word}
    (h : regs.getD r [] = b :: rest) :
    totalBits (regs.set r rest) ≤ totalBits regs := by
  induction regs generalizing r with
  | nil => simp at h
  | cons u tail ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at h
      subst h
      simp [totalBits]
    | succ k =>
      simp only [List.getD_cons_succ] at h
      have hk := ih k h
      simp only [List.set_cons_succ, totalBits, List.map_cons, List.sum_cons] at hk ⊢
      omega

/-- Every single machine step preserves register list length, grows `totalBits` by at most `1`,
    and appends at most `1` query whose length is bounded by `totalBits cfg.regs`. -/
theorem stepConfig_resource_bounds (M : OracleMachine) (A : Word → Bool) {cfg cfg' : Config}
    (h : stepConfig M A cfg = .running cfg') :
    cfg'.regs.length = cfg.regs.length ∧
    totalBits cfg'.regs ≤ totalBits cfg.regs + 1 ∧
    cfg'.traceRev.length ≤ cfg.traceRev.length + 1 ∧
    (∀ p ∈ cfg'.traceRev, p ∈ cfg.traceRev ∨ p.1.length ≤ totalBits cfg.regs) := by
  unfold stepConfig at h
  cases hcode : M.code[cfg.pc]? with
  | none => rw [hcode] at h; cases h
  | some instr =>
    rw [hcode] at h
    cases instr with
    | halt _ => cases h
    | jump _ => cases h; exact ⟨rfl, Nat.le_succ _, Nat.le_succ _, fun _ hp => Or.inl hp⟩
    | push r b _ =>
      cases h
      exact ⟨List.length_set, totalBits_set_push cfg.regs r b, Nat.le_succ _, fun _ hp => Or.inl hp⟩
    | popBranch r _ _ _ =>
      dsimp only at h
      cases hreg : cfg.regs.getD r [] with
      | nil => rw [hreg] at h; cases h; exact ⟨rfl, Nat.le_succ _, Nat.le_succ _, fun _ hp => Or.inl hp⟩
      | cons b rest =>
        cases b <;> rw [hreg] at h <;> cases h <;>
          exact ⟨List.length_set, Nat.le_trans (totalBits_set_pop cfg.regs r hreg) (Nat.le_succ _),
            Nat.le_succ _, fun _ hp => Or.inl hp⟩
    | query r _ _ =>
      cases h; refine ⟨rfl, Nat.le_succ _, Nat.le_refl _, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr (getD_length_le_totalBits cfg.regs r)
      · exact Or.inl hmem

private theorem stepConfig_halted_traceRev (M : OracleMachine) (A : Word → Bool)
    {cfg : Config} {ans : Bool} {trRev : Trace}
    (hstep : stepConfig M A cfg = .halted ans trRev) : trRev = cfg.traceRev := by
  unfold stepConfig at hstep
  cases hcode : M.code[cfg.pc]? with
  | none => rw [hcode] at hstep; cases hstep; rfl
  | some instr =>
    rw [hcode] at hstep
    cases instr with
    | halt _ => cases hstep; rfl
    | jump _ | push _ _ _ | query _ _ _ => cases hstep
    | popBranch r _ _ _ =>
      dsimp only at hstep
      cases hreg : cfg.regs.getD r [] with
      | nil => rw [hreg] at hstep; cases hstep
      | cons b _ => cases b <;> rw [hreg] at hstep <;> cases hstep

private theorem runFrom_resource_bounds (M : OracleMachine) (A : Word → Bool) :
    ∀ t cfg ans tr, runFrom M A t cfg = some (ans, tr) →
      tr.length ≤ cfg.traceRev.length + t ∧
      (∀ p ∈ tr, p ∈ cfg.traceRev ∨ p.1.length ≤ totalBits cfg.regs + t) := by
  intro t; induction t with
  | zero => intro _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro cfg ans tr h; simp only [runFrom] at h
    cases hstep : stepConfig M A cfg with
    | halted ans' trRev =>
      rw [hstep] at h; injection h with hp; cases hp
      have htr := stepConfig_halted_traceRev M A hstep; subst htr
      exact ⟨by simp, fun p hp => Or.inl (List.mem_reverse.mp hp)⟩
    | running cfg' =>
      rw [hstep] at h
      have ⟨_, hbits, htrlen, hq⟩ := stepConfig_resource_bounds M A hstep
      have ⟨hlen', hmem'⟩ := ih cfg' ans tr h
      refine ⟨by omega, fun p hp => ?_⟩
      rcases hmem' p hp with h1 | hlen
      · rcases hq p h1 with h0 | hlen
        · exact Or.inl h0
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)

private theorem totalBits_initConfig (M : OracleMachine) (x : Word) :
    totalBits (initConfig M x).regs = x.length := by
  simp [initConfig, totalBits]

/-- In any `t`-step halting run on input `x`, at most `t` queries are made and every queried
    word has length at most `x.length + t`. -/
theorem runWithTrace_resource_bounds (M : OracleMachine) (A : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr)) :
    tr.length ≤ t ∧ ∀ p ∈ tr, p.1.length ≤ x.length + t := by
  have ⟨hlen, hmem⟩ := runFrom_resource_bounds M A t (initConfig M x) ans tr h
  rw [totalBits_initConfig] at hmem
  refine ⟨by simpa [initConfig] using hlen, ?_⟩
  intro p hp
  cases hmem p hp with
  | inl hnil => simp [initConfig] at hnil
  | inr hle => exact hle

/-! ### Section 3: Transcript Consistency, Agreement, and Total Extension -/

/-- A query transcript is consistent if no query word appears with two different answer bits. -/
def TraceConsistent (tr : Trace) : Prop :=
  ∀ q b₁ b₂, (q, b₁) ∈ tr → (q, b₂) ∈ tr → b₁ = b₂

/-- An oracle `A` agrees with a transcript `tr` if `A q = b` for every `(q, b) ∈ tr`. -/
def AgreeOnTrace (A : Word → Bool) (tr : Trace) : Prop :=
  ∀ q b, (q, b) ∈ tr → A q = b

/-- Extend any finite transcript `tr` to a total oracle by first-match lookup, defaulting to
    `false` on unrecorded queries. -/
def extendTrace (tr : Trace) (q : Word) : Bool :=
  match tr.find? (fun p => p.1 == q) with
  | some (_, b) => b
  | none => false

/-- Every consistent transcript is agreed with by its total oracle extension `extendTrace tr`. -/
theorem extendTrace_agrees {tr : Trace} (hcons : TraceConsistent tr) :
    AgreeOnTrace (extendTrace tr) tr := by
  intro q b hmem
  unfold extendTrace
  cases hfind : tr.find? (fun p => p.1 == q) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind (q, b) hmem
    simp at hfalse
  | some p =>
    have hp_mem : p ∈ tr := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = q := by
      have hp_pred := List.find?_some hfind
      simpa using hp_pred
    cases p with
    | mk q' b' =>
      simp only at hp_eq
      subst hp_eq
      exact hcons q' b' b hp_mem hmem

/-- Every oracle `A` agrees with the transcript recorded during its own `runFrom` execution,
    provided it already agreed with the prefix `cfg.traceRev`. -/
theorem runFrom_agrees (M : OracleMachine) (A : Word → Bool) :
    ∀ t cfg ans tr, AgreeOnTrace A cfg.traceRev →
      runFrom M A t cfg = some (ans, tr) → AgreeOnTrace A tr := by
  intro t; induction t with
  | zero => intro _ _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro cfg ans tr hpre h; simp only [runFrom] at h
    cases hstep : stepConfig M A cfg with
    | halted ans' trRev =>
      rw [hstep] at h; injection h with hp; cases hp
      have htr := stepConfig_halted_traceRev M A hstep; subst htr
      exact fun q b hmem => hpre q b (List.mem_reverse.mp hmem)
    | running cfg' =>
      rw [hstep] at h
      refine ih cfg' ans tr ?_ h
      unfold stepConfig at hstep
      cases hcode : M.code[cfg.pc]? with
      | none => rw [hcode] at hstep; cases hstep
      | some instr =>
        rw [hcode] at hstep
        cases instr with
        | halt _ => cases hstep
        | jump _ | push _ _ _ => cases hstep; exact hpre
        | popBranch r _ _ _ =>
          dsimp only at hstep
          cases hreg : cfg.regs.getD r [] with
          | nil => rw [hreg] at hstep; cases hstep; exact hpre
          | cons b _ => cases b <;> rw [hreg] at hstep <;> cases hstep <;> exact hpre
        | query r _ _ =>
          cases hstep; intro q b hmem; simp only [List.mem_cons] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | htail
          · rfl
          · exact hpre q b htail

/-- Oracle `A` agrees with every `(q, b)` entry of the transcript returned by `runWithTrace`. -/
theorem runWithTrace_agrees (M : OracleMachine) (A : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr)) :
    AgreeOnTrace A tr :=
  runFrom_agrees M A t (initConfig M x) ans tr (fun _ _ hmem => by simp [initConfig] at hmem) h

/-- Every transcript produced by `runWithTrace` is automatically consistent. -/
theorem runWithTrace_consistent (M : OracleMachine) (A : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr)) :
    TraceConsistent tr := by
  have hag := runWithTrace_agrees M A x h
  exact fun q b₁ b₂ h₁ h₂ => (hag q b₁ h₁).symm.trans (hag q b₂ h₂)

private theorem runFrom_traceRev_subset (M : OracleMachine) (A : Word → Bool) :
    ∀ t cfg ans tr, runFrom M A t cfg = some (ans, tr) → ∀ p ∈ cfg.traceRev, p ∈ tr := by
  intro t; induction t with
  | zero => intro _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro cfg ans tr h p hp; simp only [runFrom] at h
    cases hstep : stepConfig M A cfg with
    | halted ans' trRev =>
      rw [hstep] at h; injection h with hp'; cases hp'
      have htr := stepConfig_halted_traceRev M A hstep; subst htr
      exact List.mem_reverse.mpr hp
    | running cfg' =>
      rw [hstep] at h; refine ih cfg' ans tr h p ?_
      unfold stepConfig at hstep
      cases hcode : M.code[cfg.pc]? with
      | none => rw [hcode] at hstep; cases hstep
      | some instr =>
        rw [hcode] at hstep
        cases instr with
        | halt _ => cases hstep
        | jump _ | push _ _ _ => cases hstep; exact hp
        | popBranch r _ _ _ =>
          dsimp only at hstep
          cases hreg : cfg.regs.getD r [] with
          | nil => rw [hreg] at hstep; cases hstep; exact hp
          | cons b _ => cases b <;> rw [hreg] at hstep <;> cases hstep <;> exact hp
        | query _ _ _ => cases hstep; exact List.mem_cons_of_mem _ hp

/-- **Transcript Agreement Lemma (`runFrom`):** if `M^A` halts from `cfg` with `(ans, tr)`,
    then for any oracle `B` agreeing with `tr`, `M^B` halts from `cfg` with the exact same
    `(ans, tr)` in the same step budget. -/
theorem runFrom_congr_of_agree (M : OracleMachine) (A B : Word → Bool) :
    ∀ t cfg ans tr, runFrom M A t cfg = some (ans, tr) →
      AgreeOnTrace B tr → runFrom M B t cfg = some (ans, tr) := by
  intro t; induction t with
  | zero => intro _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro cfg ans tr h hB; simp only [runFrom] at h ⊢
    cases hstep : stepConfig M A cfg with
    | halted ans' trRev =>
      rw [hstep] at h
      have hstepB : stepConfig M B cfg = .halted ans' trRev := by
        unfold stepConfig at hstep ⊢
        cases hcode : M.code[cfg.pc]? with
        | none => rw [hcode] at hstep; exact hstep
        | some instr =>
          rw [hcode] at hstep
          cases instr with
          | halt _ => exact hstep
          | jump _ | push _ _ _ | query _ _ _ => cases hstep
          | popBranch r _ _ _ =>
            dsimp only at hstep
            cases hreg : cfg.regs.getD r [] with
            | nil => rw [hreg] at hstep; cases hstep
            | cons b _ => cases b <;> rw [hreg] at hstep <;> cases hstep
      rw [hstepB]; exact h
    | running cfg' =>
      rw [hstep] at h
      have hstepB : stepConfig M B cfg = .running cfg' := by
        unfold stepConfig at hstep ⊢
        cases hcode : M.code[cfg.pc]? with
        | none => rw [hcode] at hstep; cases hstep
        | some instr =>
          rw [hcode] at hstep
          cases instr with
          | halt _ => cases hstep
          | jump _ | push _ _ _ => exact hstep
          | popBranch r _ _ _ =>
            dsimp only at hstep ⊢
            cases hreg : cfg.regs.getD r [] with
            | nil => rw [hreg] at hstep; exact hstep
            | cons b _ => cases b <;> rw [hreg] at hstep <;> exact hstep
          | query r f t =>
            dsimp only at hstep ⊢; cases hstep
            have hBeq : B (cfg.regs.getD r []) = A (cfg.regs.getD r []) :=
              hB _ _ (runFrom_traceRev_subset M A k _ ans tr h _ (List.mem_cons_self ..))
            simp only [hBeq]
      rw [hstepB]; exact ih cfg' ans tr h hB

/-- **Transcript Agreement Lemma (`runWithTrace`):** if `M^A(x)` halts in `t` steps with
    `(ans, tr)`, then for any oracle `B` agreeing with `tr`, `M^B(x)` halts in `t` steps
    with the exact same `(ans, tr)`. -/
theorem runWithTrace_congr_of_agree (M : OracleMachine) (A B : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr))
    (hB : AgreeOnTrace B tr) :
    runWithTrace M B x t = some (ans, tr) :=
  runFrom_congr_of_agree M A B t (initConfig M x) ans tr h hB

/-- Running `M` with `extendTrace tr` reproduces any halted run whose transcript is `tr`. -/
theorem runWithTrace_extendTrace (M : OracleMachine) (A : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr)) :
    runWithTrace M (extendTrace tr) x t = some (ans, tr) :=
  runWithTrace_congr_of_agree M A (extendTrace tr) x h
    (extendTrace_agrees (runWithTrace_consistent M A x h))

/-! ### Section 4: Concrete Complexity Classes, Robustness, and Helping -/

/-- `M^A(x)` halts within `t` steps. -/
def haltsIn (M : OracleMachine) (A : Word → Bool) (x : Word) (t : Nat) : Prop :=
  (runWithTrace M A x t).isSome

/-- `M^A(x)` halts within `t` steps and outputs `ans` (recording some finite query trace). -/
def AcceptsIn (M : OracleMachine) (A : Word → Bool) (x : Word) (t : Nat) (ans : Bool) : Prop :=
  ∃ tr, runWithTrace M A x t = some (ans, tr)

/-- The language accepted by `M` with oracle `A` (inputs on which `M^A` halts with `true`). -/
def LangOf (M : OracleMachine) (A : Word → Bool) (x : Word) : Prop :=
  ∃ t, AcceptsIn M A x t true

/-- A machine is query-free if its instruction table contains no `query` instructions. -/
def QueryFree (M : OracleMachine) : Prop :=
  ∀ instr ∈ M.code, match instr with | .query _ _ _ => False | _ => True

/-- A query-free machine makes no oracle queries and behaves identically under all oracles. -/
theorem runFrom_queryFree_indep (M : OracleMachine) (hqf : QueryFree M) (A B : Word → Bool) :
    ∀ t cfg, runFrom M A t cfg = runFrom M B t cfg := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    intro cfg
    simp only [runFrom]
    have hstep : stepConfig M A cfg = stepConfig M B cfg := by
      unfold stepConfig
      cases hcode : M.code[cfg.pc]? with
      | none => rfl
      | some instr =>
        have hmem : instr ∈ M.code := List.mem_of_getElem? hcode
        have hnq := hqf instr hmem
        cases instr with
        | halt _ => rfl
        | jump _ => rfl
        | push _ _ _ => rfl
        | popBranch _ _ _ _ => rfl
        | query _ _ _ => exact False.elim hnq
    rw [hstep]
    cases stepConfig M B cfg with
    | halted _ _ => rfl
    | running cfg' => exact ih cfg'

/-- Query-free machines have oracle-independent `runWithTrace`. -/
theorem runWithTrace_queryFree_indep (M : OracleMachine) (hqf : QueryFree M)
    (A B : Word → Bool) (x : Word) (t : Nat) :
    runWithTrace M A x t = runWithTrace M B x t :=
  runFrom_queryFree_indep M hqf A B t (initConfig M x)

/-- Concrete deterministic polynomial-time oracle class `P^H` over `OracleMachine`. -/
def InPOracle (H L : Word → Bool) : Prop :=
  ∃ M c d, ∀ x, AcceptsIn M H x (polyBound c d x.length) (L x)

/-- Concrete polynomial-time Turing reducibility `L ≤_T^p K` (`InPOracle K L`). -/
def TuringPolyRed (L K : Word → Bool) : Prop :=
  InPOracle K L

/-- Concrete deterministic polynomial-time class `P` (query-free polynomial-time `OracleMachine`). -/
def InP (L : Word → Bool) : Prop :=
  ∃ M c d, QueryFree M ∧ ∀ x, AcceptsIn M (fun _ => false) x (polyBound c d x.length) (L x)

/-- Concrete nondeterministic polynomial-time class `NP`: there exists a query-free deterministic
    polynomial-time `OracleMachine` verifier `V` halting on all polynomial-length witness pairs
    `encPair x w` and accepting iff `L x = true`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ V c d, QueryFree V ∧
    (∀ x w, w.length ≤ polyBound c d x.length →
      ∃ b, AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d x.length) b) ∧
    (∀ x, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c d x.length ∧
        AcceptsIn V (fun _ => false) (encPair x w) (polyBound c d x.length) true)

/-- Concrete class `co-NP`: complement lies in `InNP`. -/
def InCoNP (L : Word → Bool) : Prop :=
  InNP (fun x => !L x)

/-- **Schöning (1985) Robustness:** `M` is robust for `L` if for EVERY oracle `A : Word → Bool`
    and EVERY input `x : Word`, `M^A(x)` halts in some finite number of steps and returns `L x`. -/
def IsRobust (M : OracleMachine) (L : Word → Bool) : Prop :=
  ∀ (A : Word → Bool) (x : Word), ∃ t, AcceptsIn M A x t (L x)

/-- **Schöning (1985) Two-Sided Helping Class `P_help(H)`:** `L` is decided by a robust oracle
    machine `M` that runs in polynomial time when aided by oracle `H`. -/
def InPHelp (H L : Word → Bool) : Prop :=
  ∃ M c d, IsRobust M L ∧ ∀ x, AcceptsIn M H x (polyBound c d x.length) (L x)

/-- **Schöning (1985) One-Sided Helping Class `P_{1-help}(H)`:** `L` is decided by a robust
    oracle machine `M` that runs in polynomial time on all `x ∈ L` when aided by oracle `H`. -/
def InP1Help (H L : Word → Bool) : Prop :=
  ∃ M c d, IsRobust M L ∧ ∀ x, L x = true → AcceptsIn M H x (polyBound c d x.length) true

/-- A robust machine decides the exact same language `L` under every oracle `A`. -/
theorem isRobust_langOf {M : OracleMachine} {L : Word → Bool} (hrob : IsRobust M L)
    (A : Word → Bool) (x : Word) : LangOf M A x ↔ L x = true := by
  constructor
  · rintro ⟨t₁, tr₁, h₁⟩
    obtain ⟨t₂, tr₂, h₂⟩ := hrob A x
    have heq := runWithTrace_unique M A x h₁ h₂
    exact (Prod.mk.inj heq).1.symm
  · intro hL
    obtain ⟨t, tr, ht⟩ := hrob A x
    rw [hL] at ht
    exact ⟨t, tr, ht⟩

/-- Every language in `InP` belongs to `InPHelp H` for every oracle `H`. -/
theorem inP_subset_inPHelp (H : Word → Bool) {L : Word → Bool} (h : InP L) : InPHelp H L := by
  obtain ⟨M, c, d, hqf, hrun⟩ := h
  refine ⟨M, c, d, ?_, ?_⟩
  · intro A x
    refine ⟨polyBound c d x.length, ?_⟩
    obtain ⟨tr, htr⟩ := hrun x
    refine ⟨tr, ?_⟩
    rw [runWithTrace_queryFree_indep M hqf A (fun _ => false)]
    exact htr
  · intro x
    obtain ⟨tr, htr⟩ := hrun x
    refine ⟨tr, ?_⟩
    rw [runWithTrace_queryFree_indep M hqf H (fun _ => false)]
    exact htr

/-- Two-sided helping is contained in one-sided helping: `P_help(H) ⊆ P_{1-help}(H)`. -/
theorem inPHelp_subset_inP1Help (H : Word → Bool) {L : Word → Bool} (h : InPHelp H L) :
    InP1Help H L := by
  obtain ⟨M, c, d, hrob, hfast⟩ := h
  refine ⟨M, c, d, hrob, fun x hx => ?_⟩
  simpa [hx] using hfast x

/-- Two-sided helping is contained in standard polynomial-time oracle computation: `P_help(H) ⊆ P^H`. -/
theorem inPHelp_subset_inPOracle (H : Word → Bool) {L : Word → Bool} (h : InPHelp H L) :
    InPOracle H L := by
  obtain ⟨M, c, d, _, hfast⟩ := h
  exact ⟨M, c, d, hfast⟩

/-- Clamp an instruction pointer to `len` when it falls out of bounds. -/
def clampPC (len pc : Nat) : Nat :=
  if pc < len then pc else len

/-- Complement an instruction while routing out-of-bounds jumps to `len` (which halts `true`). -/
def complInstr (len : Nat) : Instr → Instr
  | .halt b => .halt (!b)
  | .jump n => .jump (clampPC len n)
  | .push r b n => .push r b (clampPC len n)
  | .popBranch r e f t => .popBranch r (clampPC len e) (clampPC len f) (clampPC len t)
  | .query r f t => .query r (clampPC len f) (clampPC len t)

/-- Complement machine flipping every halting output bit of `M` in the exact same step count. -/
def flipMachine (M : OracleMachine) : OracleMachine where
  numRegs := M.numRegs
  code := M.code.map (complInstr M.code.length) ++ [.halt true]

private theorem flipMachine_getElem? (M : OracleMachine) (pc : Nat) :
    (flipMachine M).code[clampPC M.code.length pc]? =
      match M.code[pc]? with
      | none => some (.halt true)
      | some instr => some (complInstr M.code.length instr) := by
  unfold flipMachine clampPC
  by_cases hlt : pc < M.code.length
  · simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem hlt]
    rw [List.getElem?_append_left (by simpa using hlt)]; simp [hlt]
  · simp only [hlt, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    have hlen : (M.code.map (complInstr M.code.length)).length = M.code.length := by simp
    rw [List.getElem?_append_right (by omega)]; simp [hlen]

/-- `flipMachine M` preserves `QueryFree`. -/
theorem flipMachine_queryFree {M : OracleMachine} (hqf : QueryFree M) :
    QueryFree (flipMachine M) := by
  intro instr hmem; unfold flipMachine at hmem
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨i, hi, rfl⟩ | rfl
  · have hi' := hqf i hi; cases i <;> simp [complInstr] at hi' ⊢
  · trivial

private theorem runFrom_flipMachine (M : OracleMachine) (A : Word → Bool) :
    ∀ t cfg ans tr, runFrom M A t cfg = some (ans, tr) →
      runFrom (flipMachine M) A t ⟨clampPC M.code.length cfg.pc, cfg.regs, cfg.traceRev⟩ =
        some (!ans, tr) := by
  intro t; induction t with
  | zero => intro _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro cfg ans tr h; simp only [runFrom] at h ⊢; unfold stepConfig at h ⊢
    rw [flipMachine_getElem?]
    cases hcode : M.code[cfg.pc]? with
    | none => rw [hcode] at h; dsimp only at h ⊢; injection h with hp; cases hp; rfl
    | some instr =>
      rw [hcode] at h; dsimp only at h ⊢
      cases instr with
      | halt b => dsimp only at h ⊢; injection h with hp; cases hp; rfl
      | jump next => exact ih ⟨next, cfg.regs, cfg.traceRev⟩ ans tr h
      | push r b next => exact ih ⟨next, cfg.regs.set r (b :: cfg.regs.getD r []), cfg.traceRev⟩ ans tr h
      | popBranch r e f t =>
        dsimp only [complInstr] at h ⊢
        cases hreg : cfg.regs.getD r [] with
        | nil => rw [hreg] at h; exact ih ⟨e, cfg.regs, cfg.traceRev⟩ ans tr h
        | cons b rest =>
          cases b <;> rw [hreg] at h
          · exact ih ⟨f, cfg.regs.set r rest, cfg.traceRev⟩ ans tr h
          · exact ih ⟨t, cfg.regs.set r rest, cfg.traceRev⟩ ans tr h
      | query r f t =>
        dsimp only [complInstr] at h ⊢
        cases hA : A (cfg.regs.getD r [])
        · rw [hA] at h; exact ih ⟨f, cfg.regs, (cfg.regs.getD r [], false) :: cfg.traceRev⟩ ans tr h
        · rw [hA] at h; exact ih ⟨t, cfg.regs, (cfg.regs.getD r [], true) :: cfg.traceRev⟩ ans tr h

/-- `flipMachine M` computes the exact boolean negation of `M` in the same step budget and trace. -/
theorem runWithTrace_flipMachine (M : OracleMachine) (A : Word → Bool) (x : Word)
    {t : Nat} {ans : Bool} {tr : Trace} (h : runWithTrace M A x t = some (ans, tr)) :
    runWithTrace (flipMachine M) A x t = some (!ans, tr) := by
  unfold runWithTrace initConfig at h ⊢
  have hcl : clampPC M.code.length 0 = 0 := by
    unfold clampPC
    split <;> omega
  have hrun := runFrom_flipMachine M A t ⟨0, x :: List.replicate M.numRegs [], []⟩ ans tr h
  simpa [flipMachine, hcl] using hrun

/-- **Complement Closure of `P_help(H)`:** `L ∈ P_help(H) ↔ ¬L ∈ P_help(H)`. -/
theorem inPHelp_compl (H L : Word → Bool) :
    InPHelp H L ↔ InPHelp H (fun x => !L x) := by
  constructor
  · rintro ⟨M, c, d, hrob, hfast⟩
    refine ⟨flipMachine M, c, d, ?_, ?_⟩
    · intro A x
      obtain ⟨t, tr, ht⟩ := hrob A x
      exact ⟨t, tr, runWithTrace_flipMachine M A x ht⟩
    · intro x
      obtain ⟨tr, ht⟩ := hfast x
      exact ⟨tr, runWithTrace_flipMachine M H x ht⟩
  · rintro ⟨M, c, d, hrob, hfast⟩
    refine ⟨flipMachine M, c, d, ?_, ?_⟩
    · intro A x
      obtain ⟨t, tr, ht⟩ := hrob A x
      refine ⟨t, tr, ?_⟩
      simpa using runWithTrace_flipMachine M A x ht
    · intro x
      obtain ⟨tr, ht⟩ := hfast x
      refine ⟨tr, ?_⟩
      simpa using runWithTrace_flipMachine M H x ht

/-- `InP` is closed under complementation. -/
theorem inP_compl {L : Word → Bool} (h : InP L) : InP (fun x => !L x) := by
  obtain ⟨M, c, d, hqf, hrun⟩ := h
  refine ⟨flipMachine M, c, d, flipMachine_queryFree hqf, fun x => ?_⟩
  obtain ⟨tr, ht⟩ := hrun x
  exact ⟨tr, runWithTrace_flipMachine M (fun _ => false) x ht⟩

/-- `InPOracle H` is closed under complementation. -/
theorem inPOracle_compl {H L : Word → Bool} (h : InPOracle H L) :
    InPOracle H (fun x => !L x) := by
  obtain ⟨M, c, d, hrun⟩ := h
  refine ⟨flipMachine M, c, d, fun x => ?_⟩
  obtain ⟨tr, ht⟩ := hrun x
  exact ⟨tr, runWithTrace_flipMachine M H x ht⟩

/-! ### Section 5: Multi-Step Reachability and Structured `Prog` Compiler -/

/-- Exact `t`-step running reachability `Reaches M A c₁ c₂ t` between machine configurations. -/
inductive Reaches (M : OracleMachine) (A : Word → Bool) : Config → Config → Nat → Prop where
  -- Zero steps: every configuration reaches itself.
  | refl (cfg : Config) : Reaches M A cfg cfg 0
  -- One running step followed by `t` steps.
  | step {c₁ c₂ c₃ : Config} {t : Nat}
      (hstep : stepConfig M A c₁ = .running c₂)
      (hrest : Reaches M A c₂ c₃ t) : Reaches M A c₁ c₃ (t + 1)

/-- Transitivity of multi-step reachability. -/
theorem Reaches.trans {M : OracleMachine} {A : Word → Bool} {c₁ c₂ c₃ : Config} {t₁ t₂ : Nat}
    (h₁ : Reaches M A c₁ c₂ t₁) (h₂ : Reaches M A c₂ c₃ t₂) :
    Reaches M A c₁ c₃ (t₁ + t₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih =>
    have h := Reaches.step hstep (ih h₂)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- If `c₁` reaches `c₂` in `t₁` steps and `c₂` halts within `t₂` steps, then `c₁` halts within
    `t₁ + t₂` steps with the exact same outcome. -/
theorem Reaches.runFrom_of_runFrom {M : OracleMachine} {A : Word → Bool} {c₁ c₂ : Config}
    {t₁ t₂ : Nat} {res : Bool × Trace}
    (hreach : Reaches M A c₁ c₂ t₁) (hrun : runFrom M A t₂ c₂ = some res) :
    runFrom M A (t₁ + t₂) c₁ = some res := by
  induction hreach with
  | refl _ => simpa using hrun
  | step hstep _ ih =>
    have hsucc : ∀ a b, a + 1 + b = (a + b) + 1 := fun a b => by omega
    rw [hsucc]
    simp only [runFrom, hstep]
    exact ih hrun

/-- If `c₁` reaches a `halt ans` instruction at `c₂` in `t` steps, then `runFrom` halts in `t + 1`
    steps with `(ans, c₂.traceRev.reverse)`. -/
theorem Reaches.runFrom_of_halt {M : OracleMachine} {A : Word → Bool} {c₁ c₂ : Config} {t : Nat}
    {ans : Bool} (hreach : Reaches M A c₁ c₂ t) (hhalt : M.code[c₂.pc]? = some (.halt ans)) :
    runFrom M A (t + 1) c₁ = some (ans, c₂.traceRev.reverse) := by
  have h1 : runFrom M A 1 c₂ = some (ans, c₂.traceRev.reverse) := by
    simp [runFrom, stepConfig, hhalt]
  exact hreach.runFrom_of_runFrom h1

/-- `CodeSlice M base block` asserts that `M.code` contains `block` verbatim starting at `base`. -/
def CodeSlice (M : OracleMachine) (base : Nat) (block : List Instr) : Prop :=
  ∀ i (hi : i < block.length), M.code[base + i]? = some block[i]

/-- Sub-slice of a `CodeSlice` on the left half of an append. -/
theorem CodeSlice.left {M : OracleMachine} {base : Nat} {b₁ b₂ : List Instr}
    (h : CodeSlice M base (b₁ ++ b₂)) : CodeSlice M base b₁ := by
  intro i hi
  have hi' : i < (b₁ ++ b₂).length := by simp; omega
  have heq := h i hi'
  rw [List.getElem_append_left hi] at heq
  exact heq

/-- Sub-slice of a `CodeSlice` on the right half of an append. -/
theorem CodeSlice.right {M : OracleMachine} {base : Nat} {b₁ b₂ : List Instr}
    (h : CodeSlice M base (b₁ ++ b₂)) : CodeSlice M (base + b₁.length) b₂ := by
  intro i hi
  have hi' : b₁.length + i < (b₁ ++ b₂).length := by simp; omega
  have heq := h (b₁.length + i) hi'
  rw [List.getElem_append_right (Nat.le_add_right b₁.length i)] at heq
  simpa [Nat.add_assoc] using heq

/-- Head element of a `CodeSlice` on a `cons` block. -/
theorem CodeSlice.head {M : OracleMachine} {base : Nat} {instr : Instr} {rest : List Instr}
    (h : CodeSlice M base (instr :: rest)) : M.code[base]? = some instr := by
  have h0 := h 0 (by simp)
  simpa using h0

/-- Tail sub-slice of a `CodeSlice` on a `cons` block. -/
theorem CodeSlice.tail {M : OracleMachine} {base : Nat} {instr : Instr} {rest : List Instr}
    (h : CodeSlice M base (instr :: rest)) : CodeSlice M (base + 1) rest := by
  intro i hi
  have hi' : i + 1 < (instr :: rest).length := by simp; omega
  have heq := h (i + 1) hi'
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heq

/-- Whole code of `M` is a `CodeSlice` at offset `0`. -/
theorem codeSlice_self (M : OracleMachine) : CodeSlice M 0 M.code := by
  intro i hi
  simp [List.getElem?_eq_getElem hi]

/-- Structured combinator language compiling cleanly to flat `OracleMachine` instruction blocks. -/
inductive Prog : Type where
  -- No-op (`jump exitPC`).
  | skip
  -- Push bit `b` onto stack register `r`.
  | push (r : Nat) (b : Bool)
  -- Sequential composition.
  | seq (p₁ p₂ : Prog)
  -- Pop top bit of register `r` and branch on empty / `false` / `true`.
  | popBranch (r : Nat) (onEmpty onFalse onTrue : Prog)
  -- Repeat `body` while register `r` is non-empty (preserving `r`'s top bit on each entry).
  | whileNonEmpty (r : Nat) (body : Prog)
  -- Query oracle on register `r` and branch on `false` / `true`.
  | query (r : Nat) (onFalse onTrue : Prog)
  deriving DecidableEq, Repr

/-- Exact number of `Instr` instructions emitted by `compileProg p`. -/
def progCodeLen : Prog → Nat
  | .skip => 1
  | .push _ _ => 1
  | .seq p₁ p₂ => progCodeLen p₁ + progCodeLen p₂
  | .popBranch _ e f t => 1 + progCodeLen e + progCodeLen f + progCodeLen t
  | .whileNonEmpty _ body => 3 + progCodeLen body
  | .query _ f t => 1 + progCodeLen f + progCodeLen t

/-- Compile a structured `Prog` into a flat `List Instr` anchored at `basePC` exiting to `exitPC`. -/
def compileProg : Prog → Nat → Nat → List Instr
  | .skip, _, exitPC => [.jump exitPC]
  | .push r b, _, exitPC => [.push r b exitPC]
  | .seq p₁ p₂, basePC, exitPC =>
      let mid := basePC + progCodeLen p₁
      compileProg p₁ basePC mid ++ compileProg p₂ mid exitPC
  | .popBranch r e f t, basePC, exitPC =>
      let pcE := basePC + 1
      let pcF := pcE + progCodeLen e
      let pcT := pcF + progCodeLen f
      .popBranch r pcE pcF pcT ::
        (compileProg e pcE exitPC ++ compileProg f pcF exitPC ++ compileProg t pcT exitPC)
  | .whileNonEmpty r body, basePC, exitPC =>
      let pcF := basePC + 1
      let pcT := basePC + 2
      let pcBody := basePC + 3
      [.popBranch r exitPC pcF pcT, .push r false pcBody, .push r true pcBody] ++
        compileProg body pcBody basePC
  | .query r f t, basePC, exitPC =>
      let pcF := basePC + 1
      let pcT := pcF + progCodeLen f
      .query r pcF pcT :: (compileProg f pcF exitPC ++ compileProg t pcT exitPC)

/-- `compileProg p basePC exitPC` always has exact length `progCodeLen p`. -/
theorem compileProg_length (p : Prog) (basePC exitPC : Nat) :
    (compileProg p basePC exitPC).length = progCodeLen p := by
  induction p generalizing basePC exitPC with
  | skip => rfl
  | push _ _ => rfl
  | seq p₁ p₂ ih₁ ih₂ => simp [compileProg, progCodeLen, ih₁, ih₂]
  | popBranch r e f t ihE ihF ihT =>
    simp [compileProg, progCodeLen, ihE, ihF, ihT]; omega
  | whileNonEmpty r body ih =>
    simp [compileProg, progCodeLen, ih]; omega
  | query r f t ihF ihT =>
    simp [compileProg, progCodeLen, ihF, ihT]; omega

/-- Syntactic predicate stating that a `Prog` contains no `query` nodes. -/
def Prog.IsQueryFree : Prog → Prop
  | .skip => True
  | .push _ _ => True
  | .seq p₁ p₂ => p₁.IsQueryFree ∧ p₂.IsQueryFree
  | .popBranch _ e f t => e.IsQueryFree ∧ f.IsQueryFree ∧ t.IsQueryFree
  | .whileNonEmpty _ body => body.IsQueryFree
  | .query _ _ _ => False

/-- All instructions emitted by a query-free `Prog` are non-query instructions. -/
theorem compileProg_queryFree {p : Prog} (hqf : p.IsQueryFree) (basePC exitPC : Nat) :
    ∀ instr ∈ compileProg p basePC exitPC, match instr with | .query _ _ _ => False | _ => True := by
  induction p generalizing basePC exitPC with
  | skip =>
    intro instr hmem; simp [compileProg] at hmem; subst hmem; trivial
  | push _ _ =>
    intro instr hmem; simp [compileProg] at hmem; subst hmem; trivial
  | seq p₁ p₂ ih₁ ih₂ =>
    intro instr hmem
    simp only [compileProg, List.mem_append] at hmem
    cases hmem with
    | inl h => exact ih₁ hqf.1 _ _ _ h
    | inr h => exact ih₂ hqf.2 _ _ _ h
  | popBranch _ e f t ihE ihF ihT =>
    intro instr hmem
    simp only [compileProg, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | ((h | h) | h)
    · trivial
    · exact ihE hqf.1 _ _ _ h
    · exact ihF hqf.2.1 _ _ _ h
    · exact ihT hqf.2.2 _ _ _ h
  | whileNonEmpty _ body ih =>
    intro instr hmem
    simp only [compileProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl | rfl) | h
    · trivial
    · trivial
    · trivial
    · exact ih hqf _ _ _ h
  | query _ _ _ => exact False.elim hqf

/-- Helper lemma: pushing back the popped head of an in-bounds list register restores `regs`
    identically. -/
theorem regs_set_pop_push {regs : List Word} {r : Nat} {b : Bool} {rest : Word}
    (hr : r < regs.length) (hget : regs.getD r [] = b :: rest) :
    (regs.set r rest).set r (b :: (regs.set r rest).getD r []) = regs := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    by_cases hir : i = r
    · subst hir
      have hr' : i < (regs.set i rest).length := by simpa using hr
      have hget' : (regs.set i rest).getD i [] = rest := by
        simp [List.getD_eq_getElem?_getD, hr]
      have hregi : regs[i] = b :: rest := by
        have h1 : regs.getD i [] = regs[i] := by simp [List.getD_eq_getElem?_getD, hr]
        rw [← h1, hget]
      rw [List.getElem_set_self, hget', hregi]
    · rw [List.getElem_set_ne (Ne.symm hir), List.getElem_set_ne (Ne.symm hir)]

/-- Big-step operational semantics `ProgExec A p regs regs' t trRevDelta` for structured `Prog`.
    Tracks exact machine step count `t` and reversed trace additions `trRevDelta`. -/
inductive ProgExec (A : Word → Bool) : Prog → List Word → List Word → Nat → Trace → Prop where
  -- `skip` executes in `1` step leaving registers unchanged.
  | skip (regs : List Word) : ProgExec A .skip regs regs 1 []
  -- `push r b` executes in `1` step updating register `r`.
  | push (r : Nat) (b : Bool) (regs : List Word) :
      ProgExec A (.push r b) regs (regs.set r (b :: regs.getD r [])) 1 []
  -- Sequential composition adds step counts and concatenates reversed traces.
  | seq {p₁ p₂ : Prog} {r₀ r₁ r₂ : List Word} {t₁ t₂ : Nat} {tr₁ tr₂ : Trace}
      (h₁ : ProgExec A p₁ r₀ r₁ t₁ tr₁) (h₂ : ProgExec A p₂ r₁ r₂ t₂ tr₂) :
      ProgExec A (.seq p₁ p₂) r₀ r₂ (t₁ + t₂) (tr₂ ++ tr₁)
  -- `popBranch` on empty register `r`.
  | popEmpty {r : Nat} {e f t : Prog} {regs regs' : List Word} {steps : Nat} {tr : Trace}
      (hreg : regs.getD r [] = []) (he : ProgExec A e regs regs' steps tr) :
      ProgExec A (.popBranch r e f t) regs regs' (steps + 1) tr
  -- `popBranch` on top bit `false` in register `r`.
  | popFalse {r : Nat} {e f t : Prog} {regs regs' : List Word} {rest : Word}
      {steps : Nat} {tr : Trace}
      (hreg : regs.getD r [] = false :: rest)
      (hf : ProgExec A f (regs.set r rest) regs' steps tr) :
      ProgExec A (.popBranch r e f t) regs regs' (steps + 1) tr
  -- `popBranch` on top bit `true` in register `r`.
  | popTrue {r : Nat} {e f t : Prog} {regs regs' : List Word} {rest : Word}
      {steps : Nat} {tr : Trace}
      (hreg : regs.getD r [] = true :: rest)
      (ht : ProgExec A t (regs.set r rest) regs' steps tr) :
      ProgExec A (.popBranch r e f t) regs regs' (steps + 1) tr
  -- `whileNonEmpty` exits in `1` step when register `r` is empty.
  | whileEmpty {r : Nat} {body : Prog} {regs : List Word}
      (hreg : regs.getD r [] = []) :
      ProgExec A (.whileNonEmpty r body) regs regs 1 []
  -- `whileNonEmpty` checks non-empty in `2` steps (pop + push), runs `body`, and loops.
  | whileStep {r : Nat} {body : Prog} {regs r₁ r₂ : List Word} {b : Bool} {rest : Word}
      {t₁ t₂ : Nat} {tr₁ tr₂ : Trace}
      (hr : r < regs.length) (hreg : regs.getD r [] = b :: rest)
      (hb : ProgExec A body regs r₁ t₁ tr₁)
      (hloop : ProgExec A (.whileNonEmpty r body) r₁ r₂ t₂ tr₂) :
      ProgExec A (.whileNonEmpty r body) regs r₂ (t₁ + t₂ + 2) (tr₂ ++ tr₁)
  -- `query` queries oracle `A`, records `(q, ans)`, and runs the selected branch.
  | query {r : Nat} {f t : Prog} {regs regs' : List Word} {steps : Nat} {tr : Trace}
      (hbranch : ProgExec A (if A (regs.getD r []) then t else f) regs regs' steps tr) :
      ProgExec A (.query r f t) regs regs' (steps + 1) (tr ++ [(regs.getD r [], A (regs.getD r []))])

/-- `ProgExec` preserves the number of registers. -/
theorem ProgExec.length_eq {A : Word → Bool} {p : Prog} {r₀ r₁ : List Word} {t : Nat} {tr : Trace}
    (h : ProgExec A p r₀ r₁ t tr) : r₁.length = r₀.length := by
  induction h with
  | skip _ => rfl
  | push _ _ _ => exact List.length_set
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | popEmpty _ _ ih => exact ih
  | popFalse _ _ ih => exact ih.trans List.length_set
  | popTrue _ _ ih => exact ih.trans List.length_set
  | whileEmpty _ => rfl
  | whileStep _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | query _ ih => exact ih

/-- **Compiler Soundness Theorem:** Any `ProgExec` derivation compiles to exact `Reaches` steps
    inside any `OracleMachine` containing `compileProg p basePC exitPC` at `basePC`. -/
theorem compileProg_sound {M : OracleMachine} {A : Word → Bool} {p : Prog}
    {basePC exitPC : Nat} {r₀ r₁ : List Word} {t : Nat} {tr tr₀ : Trace}
    (hslice : CodeSlice M basePC (compileProg p basePC exitPC))
    (hexec : ProgExec A p r₀ r₁ t tr) :
    Reaches M A ⟨basePC, r₀, tr₀⟩ ⟨exitPC, r₁, tr ++ tr₀⟩ t := by
  induction hexec generalizing basePC exitPC tr₀ with
  | skip regs =>
    have h0 := hslice.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ = .running ⟨exitPC, regs, tr₀⟩ := by
      simp [stepConfig, h0]
    exact Reaches.step hstep (Reaches.refl _)
  | push r b regs =>
    have h0 := hslice.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ =
        .running ⟨exitPC, regs.set r (b :: regs.getD r []), tr₀⟩ := by
      simp [stepConfig, h0]
    exact Reaches.step hstep (Reaches.refl _)
  | seq h₁ h₂ ih₁ ih₂ =>
    rename_i p₁ p₂ r₀ r₁ r₂ t₁ t₂ tr₁ tr₂
    simp only [compileProg] at hslice
    have hs₁ := hslice.left
    have hs₂ := hslice.right
    rw [compileProg_length] at hs₂
    have hr₁ := ih₁ hs₁ (tr₀ := tr₀)
    have hr₂ := ih₂ hs₂ (tr₀ := tr₁ ++ tr₀)
    have htr := hr₁.trans hr₂
    simpa [List.append_assoc] using htr
  | popEmpty hreg he ih =>
    rename_i r e f t regs regs' steps tr
    simp only [compileProg] at hslice
    have h0 := hslice.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ = .running ⟨basePC + 1, regs, tr₀⟩ := by
      unfold stepConfig; rw [h0]; dsimp only; rw [hreg]
    have hsE := hslice.tail.left.left
    exact Reaches.step hstep (ih hsE)
  | popFalse hreg hf ih =>
    rename_i r e f t regs regs' rest steps tr
    simp only [compileProg] at hslice
    have h0 := hslice.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ =
        .running ⟨basePC + 1 + progCodeLen e, regs.set r rest, tr₀⟩ := by
      unfold stepConfig; rw [h0]; dsimp only; rw [hreg]
    have hsF := hslice.tail.left.right
    rw [compileProg_length] at hsF
    exact Reaches.step hstep (ih hsF)
  | popTrue hreg ht ih =>
    rename_i r e f t regs regs' rest steps tr
    simp only [compileProg] at hslice
    have h0 := hslice.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ =
        .running ⟨basePC + 1 + progCodeLen e + progCodeLen f, regs.set r rest, tr₀⟩ := by
      unfold stepConfig; rw [h0]; dsimp only; rw [hreg]
    have hsT := hslice.tail.right
    simp only [List.length_append, compileProg_length] at hsT
    have hsT' : CodeSlice M (basePC + 1 + progCodeLen e + progCodeLen f)
        (compileProg t (basePC + 1 + progCodeLen e + progCodeLen f) exitPC) := by
      simpa [Nat.add_assoc] using hsT
    exact Reaches.step hstep (ih hsT')
  | whileEmpty hreg =>
    rename_i r body regs
    simp only [compileProg] at hslice
    have h0 := hslice.left.head
    have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ = .running ⟨exitPC, regs, tr₀⟩ := by
      unfold stepConfig; rw [h0]; dsimp only; rw [hreg]
    exact Reaches.step hstep (Reaches.refl _)
  | whileStep hr hreg hb hloop ihB ihL =>
    rename_i r body regs r₁ r₂ b rest t₁ t₂ tr₁ tr₂
    have hslice_orig := hslice
    simp only [compileProg] at hslice
    have h0 := hslice.left.head
    have h1 := hslice.left.tail.head
    have h2 : M.code[basePC + 2]? = some (.push r true (basePC + 3)) := by
      simpa [Nat.add_assoc] using hslice.left.tail.tail.head
    have hsBody := hslice.right
    simp only [List.length_cons, List.length_nil] at hsBody
    have hstep0 : stepConfig M A ⟨basePC, regs, tr₀⟩ =
        .running ⟨if b then basePC + 2 else basePC + 1, regs.set r rest, tr₀⟩ := by
      cases b <;> (unfold stepConfig; rw [h0]; dsimp only; rw [hreg]; rfl)
    have hstep1 : stepConfig M A ⟨if b then basePC + 2 else basePC + 1, regs.set r rest, tr₀⟩ =
        .running ⟨basePC + 3, regs, tr₀⟩ := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold stepConfig; rw [h1]; dsimp only
        congr 2
        exact regs_set_pop_push hr hreg
      · simp only [↓reduceIte]
        unfold stepConfig; rw [h2]; dsimp only
        congr 2
        exact regs_set_pop_push hr hreg
    have hrBody := ihB (by simpa [Nat.add_assoc] using hsBody) (tr₀ := tr₀)
    have hrLoop := ihL hslice_orig (tr₀ := tr₁ ++ tr₀)
    have hcomb := Reaches.step hstep0 (Reaches.step hstep1 (hrBody.trans hrLoop))
    have htime : t₁ + t₂ + 1 + 1 = t₁ + t₂ + 2 := by omega
    simpa [List.append_assoc, htime] using hcomb
  | query hbranch ih =>
    rename_i r f t regs regs' steps tr
    simp only [compileProg] at hslice
    have h0 := hslice.head
    have hsF := hslice.tail.left
    have hsT := hslice.tail.right
    rw [compileProg_length] at hsT
    cases hA : A (regs.getD r [])
    · have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ =
          .running ⟨basePC + 1, regs, (regs.getD r [], false) :: tr₀⟩ := by
        unfold stepConfig; rw [h0]; dsimp only; rw [hA]; rfl
      have hbr := ih (by rw [hA]; exact hsF) (tr₀ := (regs.getD r [], false) :: tr₀)
      have hres := Reaches.step hstep hbr
      simpa [List.append_assoc, hA] using hres
    · have hstep : stepConfig M A ⟨basePC, regs, tr₀⟩ =
          .running ⟨basePC + 1 + progCodeLen f, regs, (regs.getD r [], true) :: tr₀⟩ := by
        unfold stepConfig; rw [h0]; dsimp only; rw [hA]; rfl
      have hbr := ih (by rw [hA]; exact hsT) (tr₀ := (regs.getD r [], true) :: tr₀)
      have hres := Reaches.step hstep hbr
      simpa [List.append_assoc, hA] using hres

/-- Package a `Prog` into a standalone `OracleMachine` that runs `p` and halts returning
    `true` iff register `outReg` is non-empty (and `false` if empty). -/
def progToMachine (numRegs outReg : Nat) (p : Prog) : OracleMachine where
  numRegs := numRegs
  code :=
    let exitPC := progCodeLen p
    compileProg p 0 exitPC ++
      [.popBranch outReg (exitPC + 1) (exitPC + 2) (exitPC + 2), .halt false, .halt true]

/-- `progToMachine` preserves `QueryFree`. -/
theorem progToMachine_queryFree {numRegs outReg : Nat} {p : Prog} (hqf : p.IsQueryFree) :
    QueryFree (progToMachine numRegs outReg p) := by
  intro instr hmem
  unfold progToMachine at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | (rfl | rfl | rfl)
  · exact compileProg_queryFree hqf 0 (progCodeLen p) instr h
  · trivial
  · trivial
  · trivial

/-- Top-level soundness for `progToMachine`: if `ProgExec A p initRegs finalRegs t tr`, then
    `runWithTrace` halts in `t + 2` steps returning `!(finalRegs.getD outReg []).isEmpty`. -/
theorem progToMachine_runWithTrace {numRegs outReg : Nat} {p : Prog} {A : Word → Bool}
    {x : Word} {finalRegs : List Word} {t : Nat} {tr : Trace}
    (hexec : ProgExec A p (x :: List.replicate numRegs []) finalRegs t tr) :
    runWithTrace (progToMachine numRegs outReg p) A x (t + 2) =
      some (!(finalRegs.getD outReg []).isEmpty, tr.reverse) := by
  let M := progToMachine numRegs outReg p
  have hsliceFull : CodeSlice M 0 M.code := codeSlice_self M
  have hsliceP : CodeSlice M 0 (compileProg p 0 (progCodeLen p)) := hsliceFull.left
  have hsliceTail : CodeSlice M (progCodeLen p)
      [.popBranch outReg (progCodeLen p + 1) (progCodeLen p + 2) (progCodeLen p + 2),
        .halt false, .halt true] := by
    have hr := hsliceFull.right
    simpa [compileProg_length] using hr
  have hreachP : Reaches M A (initConfig M x) ⟨progCodeLen p, finalRegs, tr⟩ t := by
    simpa [initConfig, M, progToMachine] using
      compileProg_sound (M := M) (tr₀ := []) hsliceP hexec
  have h0 := hsliceTail.head
  have h1 := hsliceTail.tail.head
  have h2 := hsliceTail.tail.tail.head
  cases hreg : finalRegs.getD outReg [] with
  | nil =>
    have hstep : stepConfig M A ⟨progCodeLen p, finalRegs, tr⟩ =
        .running ⟨progCodeLen p + 1, finalRegs, tr⟩ := by
      unfold stepConfig; rw [h0]; dsimp only; rw [hreg]
    have hreachAll : Reaches M A (initConfig M x) ⟨progCodeLen p + 1, finalRegs, tr⟩ (t + 1) :=
      hreachP.trans (Reaches.step hstep (Reaches.refl _))
    simpa [runWithTrace, hreg] using hreachAll.runFrom_of_halt h1
  | cons b rest =>
    have hstep : stepConfig M A ⟨progCodeLen p, finalRegs, tr⟩ =
        .running ⟨progCodeLen p + 2, finalRegs.set outReg rest, tr⟩ := by
      cases b <;> (unfold stepConfig; rw [h0]; dsimp only; rw [hreg])
    have hreachAll : Reaches M A (initConfig M x)
        ⟨progCodeLen p + 2, finalRegs.set outReg rest, tr⟩ (t + 1) :=
      hreachP.trans (Reaches.step hstep (Reaches.refl _))
    have h2' : M.code[progCodeLen p + 2]? = some (.halt true) := by
      simpa [Nat.add_assoc] using h2
    simpa [runWithTrace, hreg] using hreachAll.runFrom_of_halt h2'

/-! ### Section 6: Verified Query-Free Register Macros and Polynomial Unary Clock Builder -/

/-- Helper: `getD` after `set` at the same in-bounds index. -/
theorem list_getD_set_self {regs : List Word} {r : Nat} {w : Word} (hr : r < regs.length) :
    (regs.set r w).getD r [] = w := by
  simp [List.getD_eq_getElem?_getD, hr]

/-- Helper: `getD` after `set` at a different index. -/
theorem list_getD_set_ne {regs : List Word} {r r' : Nat} {w : Word} (hne : r ≠ r') :
    (regs.set r w).getD r' [] = regs.getD r' [] := by
  by_cases hlt : r' < regs.length
  · simp [List.getD_eq_getElem?_getD, hlt, List.getElem_set_ne hne]
  · have hlt' : ¬ r' < (regs.set r w).length := by simpa using hlt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      List.getElem?_eq_none (Nat.le_of_not_lt hlt')]

/-- Helper: overwriting the same index twice collapses to the second write. -/
theorem list_set_set_self (regs : List Word) (r : Nat) (w₁ w₂ : Word) :
    (regs.set r w₁).set r w₂ = regs.set r w₂ := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  by_cases h : i = r
  · subst h; simp [List.getElem_set_self]
  · simp [List.getElem_set_ne (Ne.symm h)]

/-- Extensionality for register lists via `getD`. -/
theorem regs_eq_of_getD {r₁ r₂ : List Word} (hlen : r₁.length = r₂.length)
    (h : ∀ i, i < r₁.length → r₁.getD i [] = r₂.getD i []) : r₁ = r₂ := by
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hg := h i hi₁
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hg

/-- Combined `getD` after `set` lemma for in-bounds index `r`. -/
theorem list_getD_set {regs : List Word} {r : Nat} (hr : r < regs.length) (w : Word) (i : Nat) :
    (regs.set r w).getD i [] = if i = r then w else regs.getD i [] := by
  by_cases h : i = r
  · subst h; simp only [↓reduceIte]; exact list_getD_set_self hr
  · simp only [h, ↓reduceIte]; exact list_getD_set_ne (Ne.symm h)

/-- Clear register `r` to `[]`. -/
def clearReg (r : Nat) : Prog :=
  .whileNonEmpty r (.popBranch r .skip .skip .skip)

/-- `clearReg r` is query-free. -/
theorem clearReg_queryFree (r : Nat) : (clearReg r).IsQueryFree := by
  simp [clearReg, Prog.IsQueryFree]

/-- `clearReg r` empties register `r` in `4 * (regs.getD r []).length + 1` steps, leaving all
    other registers unchanged. -/
theorem clearReg_exec (A : Word → Bool) (r : Nat) (regs : List Word) (hr : r < regs.length) :
    ProgExec A (clearReg r) regs (regs.set r []) (4 * (regs.getD r []).length + 1) [] := by
  have haux : ∀ (w : Word) (regs : List Word), r < regs.length → regs.getD r [] = w →
      ProgExec A (clearReg r) regs (regs.set r []) (4 * w.length + 1) [] := by
    intro w
    induction w with
    | nil =>
      intro regs hr hget
      have hset : regs.set r [] = regs := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        by_cases h : i = r
        · subst h
          have h1 : regs.getD i [] = regs[i] := by simp [List.getD_eq_getElem?_getD, hr]
          rw [List.getElem_set_self hi₁, ← h1, hget]
        · rw [List.getElem_set_ne (Ne.symm h)]
      rw [hset]
      simpa [clearReg] using ProgExec.whileEmpty (A := A) (body := .popBranch r .skip .skip .skip) hget
    | cons b rest ih =>
      intro regs hr hget
      have hbody : ProgExec A (.popBranch r .skip .skip .skip) regs (regs.set r rest) 2 [] := by
        cases b
        · exact ProgExec.popFalse hget (ProgExec.skip _)
        · exact ProgExec.popTrue hget (ProgExec.skip _)
      have hrest := ih (regs.set r rest) (by simpa using hr) (list_getD_set_self hr)
      rw [list_set_set_self] at hrest
      have hstep := ProgExec.whileStep hr hget hbody hrest
      have htime : 2 + (4 * rest.length + 1) + 2 = 4 * (b :: rest).length + 1 := by
        simp; omega
      simpa [clearReg, htime] using hstep
  exact haux (regs.getD r []) regs hr rfl

/-- Clear registers `base, base + 1, ..., base + k - 1` to `[]`. -/
def clearRange (base : Nat) : Nat → Prog
  | 0 => .skip
  | k + 1 => .seq (clearReg base) (clearRange (base + 1) k)

/-- `clearRange` is query-free. -/
theorem clearRange_queryFree (base k : Nat) : (clearRange base k).IsQueryFree := by
  induction k generalizing base with
  | zero => trivial
  | succ k ih => exact ⟨clearReg_queryFree base, ih (base + 1)⟩

/-- Helper clearing a range of list entries starting at `base` for length `k`. -/
def zeroRangeRegs (regs : List Word) (base : Nat) : Nat → List Word
  | 0 => regs
  | k + 1 => zeroRangeRegs (regs.set base []) (base + 1) k

/-- `zeroRangeRegs` preserves list length. -/
theorem zeroRangeRegs_length (regs : List Word) (base k : Nat) :
    (zeroRangeRegs regs base k).length = regs.length := by
  induction k generalizing regs base with
  | zero => rfl
  | succ k ih => simpa [zeroRangeRegs] using ih (regs.set base []) (base + 1)

/-- `zeroRangeRegs` sets indices in `[base, base + k)` to `[]` and preserves all others. -/
theorem zeroRangeRegs_getD (regs : List Word) (base k r : Nat) (hbound : base + k ≤ regs.length) :
    (zeroRangeRegs regs base k).getD r [] =
      if base ≤ r ∧ r < base + k then [] else regs.getD r [] := by
  induction k generalizing regs base with
  | zero =>
    simp [zeroRangeRegs]
  | succ k ih =>
    have hih := ih (regs.set base []) (base + 1) (by simp; omega)
    simp only [zeroRangeRegs]
    rw [hih]
    by_cases hrb : r = base
    · subst hrb
      have h1 : ¬ (r + 1 ≤ r ∧ r < r + 1 + k) := by omega
      have h2 : r ≤ r ∧ r < r + (k + 1) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact list_getD_set_self (by omega)
    · have hne : base ≠ r := Ne.symm hrb
      rw [list_getD_set_ne hne]
      by_cases hin : base + 1 ≤ r ∧ r < base + 1 + k
      · have hin2 : base ≤ r ∧ r < base + (k + 1) := by omega
        simp [hin, hin2]
      · have hin2 : ¬ (base ≤ r ∧ r < base + (k + 1)) := by omega
        simp [hin, hin2]

/-- `clearRange base k` executes to `zeroRangeRegs regs base k` in `≤ 4 * totalBits regs + 2 * k + 1`
    steps. -/
theorem clearRange_exec (A : Word → Bool) (base k : Nat) (regs : List Word)
    (hbound : base + k ≤ regs.length) :
    ∃ t, t ≤ 4 * totalBits regs + 2 * k + 1 ∧
      ProgExec A (clearRange base k) regs (zeroRangeRegs regs base k) t [] := by
  induction k generalizing base regs with
  | zero =>
    exact ⟨1, by omega, ProgExec.skip regs⟩
  | succ k ih =>
    have hcl := clearReg_exec A base regs (by omega)
    have htb : totalBits (regs.set base []) + (regs.getD base []).length = totalBits regs := by
      have haux : ∀ (l : List Word) (i : Nat), i < l.length →
          totalBits (l.set i []) + (l.getD i []).length = totalBits l := by
        intro l
        induction l with
        | nil => intro i hi; simp at hi
        | cons w rest ihl =>
          intro i hi
          cases i with
          | zero => simp [totalBits, Nat.add_comm]
          | succ m =>
            have hm := ihl m (by simpa using hi)
            simp only [List.set_cons_succ, List.getD_cons_succ, totalBits, List.map_cons,
              List.sum_cons] at hm ⊢
            omega
      exact haux regs base (by omega)
    obtain ⟨t₂, ht₂, hex₂⟩ := ih (base + 1) (regs.set base []) (by simp; omega)
    refine ⟨(4 * (regs.getD base []).length + 1) + t₂, by omega, ?_⟩
    simpa [clearRange, zeroRangeRegs] using ProgExec.seq hcl hex₂

/-- Reverse-move all bits of `src` onto the front of `dst`, emptying `src`. -/
def revMove (src dst : Nat) : Prog :=
  .whileNonEmpty src (.popBranch src .skip (.push dst false) (.push dst true))

/-- `revMove` is query-free. -/
theorem revMove_queryFree (src dst : Nat) : (revMove src dst).IsQueryFree := by
  simp [revMove, Prog.IsQueryFree]

/-- Exact specification of `revMove src dst` when `src ≠ dst`: moves `src` reversed onto `dst`
    in `4 * |src| + 1` steps. -/
theorem revMove_exec (A : Word → Bool) (src dst : Nat) (hne : src ≠ dst)
    (regs : List Word) (hsrc : src < regs.length) (hdst : dst < regs.length) :
    ProgExec A (revMove src dst) regs
      ((regs.set src []).set dst ((regs.getD src []).reverse ++ regs.getD dst []))
      (4 * (regs.getD src []).length + 1) [] := by
  have haux : ∀ (w : Word) (regs : List Word), src < regs.length → dst < regs.length →
      regs.getD src [] = w →
      ProgExec A (revMove src dst) regs
        ((regs.set src []).set dst (w.reverse ++ regs.getD dst []))
        (4 * w.length + 1) [] := by
    intro w
    induction w with
    | nil =>
      intro regs hsrc hdst hget
      have hset : (regs.set src []).set dst ([] ++ regs.getD dst []) = regs := by
        apply regs_eq_of_getD (by simp)
        intro i _; rw [list_getD_set (by simp; omega), list_getD_set hsrc]
        split <;> simp_all
      simp only [List.reverse_nil]; rw [hset]; exact ProgExec.whileEmpty hget
    | cons b rest ih =>
      intro regs hsrc hdst hget
      let r1 := (regs.set src rest).set dst (b :: regs.getD dst [])
      have hbody : ProgExec A (.popBranch src .skip (.push dst false) (.push dst true)) regs r1 2 [] := by
        have hdst_eq : (regs.set src rest).getD dst [] = regs.getD dst [] := list_getD_set_ne hne
        cases b
        · have hp := ProgExec.push (A := A) dst false (regs.set src rest); rw [hdst_eq] at hp
          exact ProgExec.popFalse hget hp
        · have hp := ProgExec.push (A := A) dst true (regs.set src rest); rw [hdst_eq] at hp
          exact ProgExec.popTrue hget hp
      have hr1_len : r1.length = regs.length := by simp [r1]
      have hr1_src : r1.getD src [] = rest := by
        dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hne), list_getD_set_self hsrc]
      have hr1_dst : r1.getD dst [] = b :: regs.getD dst [] := list_getD_set_self (by simpa using hdst)
      have hrest := ih r1 (by omega) (by omega) hr1_src
      have hfinal : (r1.set src []).set dst (rest.reverse ++ r1.getD dst []) =
          (regs.set src []).set dst ((b :: rest).reverse ++ regs.getD dst []) := by
        rw [hr1_dst]; apply regs_eq_of_getD (by simp [r1])
        intro i _; dsimp only [r1]
        rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega),
          list_getD_set (by simp; omega), list_getD_set hsrc,
          list_getD_set (by simp; omega), list_getD_set hsrc]
        by_cases h1 : i = dst <;> by_cases h2 : i = src <;> simp [h1, h2, List.append_assoc]
      rw [hfinal] at hrest
      have hstep := ProgExec.whileStep hsrc hget hbody hrest
      have htime : 2 + (4 * rest.length + 1) + 2 = 4 * (b :: rest).length + 1 := by simp; omega
      simpa [revMove, htime] using hstep
  exact haux (regs.getD src []) regs hsrc hdst rfl

/-- Reverse-move `tmp` simultaneously into `src` and `dst`, emptying `tmp`. -/
def revDup (tmp src dst : Nat) : Prog :=
  .whileNonEmpty tmp
    (.popBranch tmp .skip
      (.seq (.push src false) (.push dst false))
      (.seq (.push src true) (.push dst true)))

/-- `revDup` is query-free. -/
theorem revDup_queryFree (tmp src dst : Nat) : (revDup tmp src dst).IsQueryFree := by
  simp [revDup, Prog.IsQueryFree]

/-- Exact specification of `revDup tmp src dst` when `tmp, src, dst` are pairwise distinct:
    reverses `tmp` onto both `src` and `dst`, emptying `tmp` in `5 * |tmp| + 1` steps. -/
theorem revDup_exec (A : Word → Bool) (tmp src dst : Nat)
    (hts : tmp ≠ src) (htd : tmp ≠ dst) (hsd : src ≠ dst)
    (regs : List Word) (htmp : tmp < regs.length) (hsrc : src < regs.length)
    (hdst : dst < regs.length) :
    ProgExec A (revDup tmp src dst) regs
      (((regs.set tmp []).set src ((regs.getD tmp []).reverse ++ regs.getD src [])).set dst
        ((regs.getD tmp []).reverse ++ regs.getD dst []))
      (5 * (regs.getD tmp []).length + 1) [] := by
  have haux : ∀ (w : Word) (regs : List Word), tmp < regs.length → src < regs.length →
      dst < regs.length → regs.getD tmp [] = w →
      ProgExec A (revDup tmp src dst) regs
        (((regs.set tmp []).set src (w.reverse ++ regs.getD src [])).set dst
          (w.reverse ++ regs.getD dst []))
        (5 * w.length + 1) [] := by
    intro w
    induction w with
    | nil =>
      intro regs htmp hsrc hdst hget
      have hset : ((regs.set tmp []).set src ([] ++ regs.getD src [])).set dst
          ([] ++ regs.getD dst []) = regs := by
        apply regs_eq_of_getD (by simp)
        intro i _; rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega), list_getD_set htmp]
        by_cases h1 : i = dst <;> by_cases h2 : i = src <;> by_cases h3 : i = tmp <;> simp_all
      simp only [List.reverse_nil]; rw [hset]; exact ProgExec.whileEmpty hget
    | cons b rest ih =>
      intro regs htmp hsrc hdst hget
      let r1 := ((regs.set tmp rest).set src (b :: regs.getD src [])).set dst (b :: regs.getD dst [])
      have hbody : ProgExec A
          (.popBranch tmp .skip (.seq (.push src false) (.push dst false))
            (.seq (.push src true) (.push dst true))) regs r1 3 [] := by
        have hsrc_eq : (regs.set tmp rest).getD src [] = regs.getD src [] := list_getD_set_ne hts
        have hdst_eq : ((regs.set tmp rest).set src (b :: regs.getD src [])).getD dst [] =
            regs.getD dst [] := by rw [list_getD_set_ne hsd, list_getD_set_ne htd]
        cases b
        · have hp1 := ProgExec.push (A := A) src false (regs.set tmp rest); rw [hsrc_eq] at hp1
          have hp2 := ProgExec.push (A := A) dst false ((regs.set tmp rest).set src (false :: regs.getD src []))
          rw [hdst_eq] at hp2; exact ProgExec.popFalse hget (ProgExec.seq hp1 hp2)
        · have hp1 := ProgExec.push (A := A) src true (regs.set tmp rest); rw [hsrc_eq] at hp1
          have hp2 := ProgExec.push (A := A) dst true ((regs.set tmp rest).set src (true :: regs.getD src []))
          rw [hdst_eq] at hp2; exact ProgExec.popTrue hget (ProgExec.seq hp1 hp2)
      have hr1_len : r1.length = regs.length := by simp [r1]
      have hr1_tmp : r1.getD tmp [] = rest := by
        dsimp only [r1]; rw [list_getD_set_ne (Ne.symm htd), list_getD_set_ne (Ne.symm hts), list_getD_set_self htmp]
      have hr1_src : r1.getD src [] = b :: regs.getD src [] := by
        dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hsd), list_getD_set_self (by simpa using hsrc)]
      have hr1_dst : r1.getD dst [] = b :: regs.getD dst [] := list_getD_set_self (by simp; omega)
      have hrest := ih r1 (by omega) (by omega) (by omega) hr1_tmp
      have hfinal : ((r1.set tmp []).set src (rest.reverse ++ r1.getD src [])).set dst
          (rest.reverse ++ r1.getD dst []) =
          ((regs.set tmp []).set src ((b :: rest).reverse ++ regs.getD src [])).set dst
            ((b :: rest).reverse ++ regs.getD dst []) := by
        rw [hr1_src, hr1_dst]; apply regs_eq_of_getD (by simp [r1])
        intro i _; dsimp only [r1]
        rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega),
          list_getD_set (by simp; omega), list_getD_set (by simp; omega),
          list_getD_set (by simp; omega), list_getD_set htmp,
          list_getD_set (by simp; omega), list_getD_set (by simp; omega), list_getD_set htmp]
        by_cases h1 : i = dst <;> by_cases h2 : i = src <;> by_cases h3 : i = tmp <;>
          simp [h1, h2, h3, List.append_assoc]
      rw [hfinal] at hrest
      have hstep := ProgExec.whileStep htmp hget hbody hrest
      have htime : 3 + (5 * rest.length + 1) + 2 = 5 * (b :: rest).length + 1 := by simp; omega
      simpa [revDup, htime] using hstep
  exact haux (regs.getD tmp []) regs htmp hsrc hdst rfl

/-- Non-destructively prepend `src` onto `dst` using an initially empty scratch register `tmp`. -/
def copyAppend (src dst tmp : Nat) : Prog :=
  .seq (revMove src tmp) (revDup tmp src dst)

/-- `copyAppend` is query-free. -/
theorem copyAppend_queryFree (src dst tmp : Nat) : (copyAppend src dst tmp).IsQueryFree :=
  ⟨revMove_queryFree src tmp, revDup_queryFree tmp src dst⟩

/-- Exact specification of `copyAppend src dst tmp` when `tmp` is initially `[]`: prepends
    `regs.getD src []` onto `dst`, preserving `src` and leaving `tmp = []`, in
    `9 * |src| + 2` steps. -/
theorem copyAppend_exec (A : Word → Bool) (src dst tmp : Nat)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (regs : List Word) (hsrc : src < regs.length) (hdst : dst < regs.length)
    (htmp : tmp < regs.length) (htmpEmpty : regs.getD tmp [] = []) :
    ProgExec A (copyAppend src dst tmp) regs
      (regs.set dst (regs.getD src [] ++ regs.getD dst []))
      (9 * (regs.getD src []).length + 2) [] := by
  have h1 := revMove_exec A src tmp hst regs hsrc htmp
  let r1 := (regs.set src []).set tmp ((regs.getD src []).reverse ++ regs.getD tmp [])
  have hr1_len : r1.length = regs.length := by simp [r1]
  have hr1_tmp : r1.getD tmp [] = (regs.getD src []).reverse := by
    dsimp only [r1]; rw [list_getD_set_self (by simpa using htmp), htmpEmpty, List.append_nil]
  have hr1_src : r1.getD src [] = [] := by
    dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hst), list_getD_set_self hsrc]
  have hr1_dst : r1.getD dst [] = regs.getD dst [] := by
    dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hdt), list_getD_set_ne hsd]
  have h2 := revDup_exec A tmp src dst (Ne.symm hst) (Ne.symm hdt) hsd r1 (by omega) (by omega) (by omega)
  have hfinal : ((r1.set tmp []).set src ((r1.getD tmp []).reverse ++ r1.getD src [])).set dst
      ((r1.getD tmp []).reverse ++ r1.getD dst []) =
      regs.set dst (regs.getD src [] ++ regs.getD dst []) := by
    rw [hr1_tmp, hr1_src, hr1_dst, List.reverse_reverse, List.append_nil]
    apply regs_eq_of_getD (by simp [r1])
    intro i _; dsimp only [r1]
    rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega),
      list_getD_set (by simp; omega), list_getD_set (by simp; omega),
      list_getD_set hsrc, list_getD_set hdst]
    by_cases h1 : i = dst <;> by_cases h2 : i = src <;> by_cases h3 : i = tmp <;> simp_all
  have hlen_tmp : (r1.getD tmp []).length = (regs.getD src []).length := by
    rw [hr1_tmp, List.length_reverse]
  have h2' : ProgExec A (revDup tmp src dst) r1
      (regs.set dst (regs.getD src [] ++ regs.getD dst []))
      (5 * (regs.getD src []).length + 1) [] := by rw [← hlen_tmp, ← hfinal]; exact h2
  have hseq := ProgExec.seq h1 h2'
  have htime : 4 * (regs.getD src []).length + 1 + (5 * (regs.getD src []).length + 1) =
      9 * (regs.getD src []).length + 2 := by omega
  rw [htime] at hseq; exact hseq

/-- Push `k` copies of `true` onto register `r`. -/
def pushTrues (r : Nat) : Nat → Prog
  | 0 => .skip
  | k + 1 => .seq (.push r true) (pushTrues r k)

/-- `pushTrues` is query-free. -/
theorem pushTrues_queryFree (r k : Nat) : (pushTrues r k).IsQueryFree := by
  induction k with | zero => trivial | succ k ih => exact ⟨trivial, ih⟩

/-- `pushTrues r k` prepends `List.replicate k true` onto `r` in `k + 1` steps. -/
theorem pushTrues_exec (A : Word → Bool) (r k : Nat) (regs : List Word) (hr : r < regs.length) :
    ProgExec A (pushTrues r k) regs
      (regs.set r (List.replicate k true ++ regs.getD r [])) (k + 1) [] := by
  induction k generalizing regs with
  | zero =>
    have hset : regs.set r (List.replicate 0 true ++ regs.getD r []) = regs := by
      apply regs_eq_of_getD (by simp); intro i _; rw [list_getD_set hr]; split <;> simp_all
    rw [hset]; exact ProgExec.skip regs
  | succ k ih =>
    have hp := ProgExec.push (A := A) r true regs
    have hrest := ih (regs.set r (true :: regs.getD r [])) (by simpa using hr)
    rw [list_getD_set_self hr, list_set_set_self] at hrest
    have hseq := ProgExec.seq hp hrest
    rw [show List.replicate k true ++ true :: regs.getD r [] =
        List.replicate (k + 1) true ++ regs.getD r [] by simp [List.replicate_succ', List.append_assoc]] at hseq
    have htime : 1 + (k + 1) = (k + 1) + 1 := by omega
    simpa [pushTrues, htime] using hseq

/-- Add `|rA| * |rB|` bits onto `rDst` (assuming `rDst` receives `|rA|` copies of `rB`),
    preserving `rA`, `rB`, and leaving `rTmpA = []`, `rTmpB = []`. -/
def mulAppend (rA rB rDst rTmpA rTmpB : Nat) : Prog :=
  .seq
    (.whileNonEmpty rA
      (.seq
        (.popBranch rA .skip (.push rTmpA false) (.push rTmpA true))
        (copyAppend rB rDst rTmpB)))
    (revMove rTmpA rA)

/-- `mulAppend` is query-free. -/
theorem mulAppend_queryFree (rA rB rDst rTmpA rTmpB : Nat) :
    (mulAppend rA rB rDst rTmpA rTmpB).IsQueryFree := by
  simp [mulAppend, Prog.IsQueryFree, copyAppend_queryFree, revMove_queryFree]

/-- Exact specification of `mulAppend`: preserves `rA` and `rB`, leaves `rTmpA = []` and
    `rTmpB = []`, and increases `rDst`'s length by `|rA| * |rB|` in
    `≤ (|rA| + 1) * (9 * |rB| + 12)` steps. -/
theorem mulAppend_exec (A : Word → Bool) (rA rB rDst rTmpA rTmpB : Nat)
    (hAB : rA ≠ rB) (hAD : rA ≠ rDst) (hATA : rA ≠ rTmpA) (hATB : rA ≠ rTmpB)
    (hBD : rB ≠ rDst) (hBTA : rB ≠ rTmpA) (hBTB : rB ≠ rTmpB)
    (hDTA : rDst ≠ rTmpA) (hDTB : rDst ≠ rTmpB) (hTATB : rTmpA ≠ rTmpB)
    (regs : List Word)
    (hrA : rA < regs.length) (hrB : rB < regs.length) (hrD : rDst < regs.length)
    (hrTA : rTmpA < regs.length) (hrTB : rTmpB < regs.length)
    (hTA0 : regs.getD rTmpA [] = []) (hTB0 : regs.getD rTmpB [] = []) :
    ∃ wOut t, wOut.length = (regs.getD rA []).length * (regs.getD rB []).length + (regs.getD rDst []).length ∧
      t ≤ ((regs.getD rA []).length + 1) * (9 * (regs.getD rB []).length + 12) ∧
      ProgExec A (mulAppend rA rB rDst rTmpA rTmpB) regs (regs.set rDst wOut) t [] := by
  have hloop : ∀ (wA : Word) (regs : List Word),
      rA < regs.length → rB < regs.length → rDst < regs.length →
      rTmpA < regs.length → rTmpB < regs.length →
      regs.getD rA [] = wA → regs.getD rTmpB [] = [] →
      ∃ wOut t, wOut.length = wA.length * (regs.getD rB []).length + (regs.getD rDst []).length ∧
        t ≤ wA.length * (9 * (regs.getD rB []).length + 6) + 1 ∧
        ProgExec A
          (.whileNonEmpty rA
            (.seq (.popBranch rA .skip (.push rTmpA false) (.push rTmpA true))
              (copyAppend rB rDst rTmpB)))
          regs
          (((regs.set rA []).set rTmpA (wA.reverse ++ regs.getD rTmpA [])).set rDst wOut) t [] := by
    intro wA
    induction wA with
    | nil =>
      intro regs hrA _ hrD hrTA _ hgetA _
      refine ⟨regs.getD rDst [], 1, by simp, by omega, ?_⟩
      have hset : ((regs.set rA []).set rTmpA ([] ++ regs.getD rTmpA [])).set rDst (regs.getD rDst []) = regs := by
        apply regs_eq_of_getD (by simp); intro i _
        rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega), list_getD_set hrA]
        by_cases h1 : i = rDst <;> by_cases h2 : i = rTmpA <;> by_cases h3 : i = rA <;> simp_all
      simp only [List.reverse_nil]; rw [hset]; exact ProgExec.whileEmpty hgetA
    | cons b rest ih =>
      intro regs hrA hrB hrD hrTA hrTB hgetA hTB0
      let r1 := (regs.set rA rest).set rTmpA (b :: regs.getD rTmpA [])
      have hpop : ProgExec A (.popBranch rA .skip (.push rTmpA false) (.push rTmpA true)) regs r1 2 [] := by
        have hTAeq : (regs.set rA rest).getD rTmpA [] = regs.getD rTmpA [] := list_getD_set_ne hATA
        cases b
        · have hp := ProgExec.push (A := A) rTmpA false (regs.set rA rest); rw [hTAeq] at hp
          exact ProgExec.popFalse hgetA hp
        · have hp := ProgExec.push (A := A) rTmpA true (regs.set rA rest); rw [hTAeq] at hp
          exact ProgExec.popTrue hgetA hp
      have hr1_len : r1.length = regs.length := by simp [r1]
      have hr1_B : r1.getD rB [] = regs.getD rB [] := by
        dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hBTA), list_getD_set_ne hAB]
      have hr1_D : r1.getD rDst [] = regs.getD rDst [] := by
        dsimp only [r1]; rw [list_getD_set_ne (Ne.symm hDTA), list_getD_set_ne hAD]
      have hr1_TB : r1.getD rTmpB [] = [] := by
        dsimp only [r1]; rw [list_getD_set_ne hTATB, list_getD_set_ne hATB, hTB0]
      have hcp := copyAppend_exec A rB rDst rTmpB hBD hBTB hDTB r1 (by omega) (by omega) (by omega) hr1_TB
      let r2 := r1.set rDst (r1.getD rB [] ++ r1.getD rDst [])
      have hr2_len : r2.length = regs.length := by simp [r2, r1]
      have hr2_A : r2.getD rA [] = rest := by
        dsimp only [r2, r1]
        rw [list_getD_set_ne (Ne.symm hAD), list_getD_set_ne (Ne.symm hATA), list_getD_set_self hrA]
      have hr2_B : r2.getD rB [] = regs.getD rB [] := by
        dsimp only [r2]; rw [list_getD_set_ne (Ne.symm hBD), hr1_B]
      have hr2_D : r2.getD rDst [] = regs.getD rB [] ++ regs.getD rDst [] := by
        dsimp only [r2]; rw [list_getD_set_self (by omega), hr1_B, hr1_D]
      have hr2_TA : r2.getD rTmpA [] = b :: regs.getD rTmpA [] := by
        dsimp only [r2, r1]; rw [list_getD_set_ne hDTA, list_getD_set_self (by simpa using hrTA)]
      have hr2_TB : r2.getD rTmpB [] = [] := by
        dsimp only [r2]; rw [list_getD_set_ne hDTB, hr1_TB]
      obtain ⟨wOut, t₂, hwOut, ht₂, hex₂⟩ := ih r2 (by omega) (by omega) (by omega) (by omega) (by omega) hr2_A hr2_TB
      have hfinal : ((r2.set rA []).set rTmpA (rest.reverse ++ r2.getD rTmpA [])).set rDst wOut =
          ((regs.set rA []).set rTmpA ((b :: rest).reverse ++ regs.getD rTmpA [])).set rDst wOut := by
        rw [hr2_TA]; apply regs_eq_of_getD (by simp [r2, r1]); intro i _
        by_cases h1 : i = rDst
        · subst h1; rw [list_getD_set_self (by simp [hr2_len]; omega), list_getD_set_self (by simp; omega)]
        · rw [list_getD_set_ne (Ne.symm h1), list_getD_set_ne (Ne.symm h1)]
          by_cases h2 : i = rTmpA
          · subst h2; rw [list_getD_set_self (by simp [hr2_len]; omega), list_getD_set_self (by simp; omega)]
            simp [List.append_assoc]
          · rw [list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h2)]
            by_cases h3 : i = rA
            · subst h3; rw [list_getD_set_self (by omega), list_getD_set_self hrA]
            · rw [list_getD_set_ne (Ne.symm h3), list_getD_set_ne (Ne.symm h3)]
              dsimp only [r2, r1]
              rw [list_getD_set_ne (Ne.symm h1), list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h3)]
      rw [hfinal] at hex₂
      have hstep := ProgExec.whileStep hrA hgetA (ProgExec.seq hpop hcp) hex₂
      refine ⟨wOut, (2 + (9 * (r1.getD rB []).length + 2)) + t₂ + 2, ?_, ?_, by simpa using hstep⟩
      · rw [hr2_B, hr2_D, List.length_append] at hwOut; simp only [List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]; omega
      · rw [hr1_B]; rw [hr2_B] at ht₂; simp only [List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨wOut, t₁, hwOut, ht₁, hex₁⟩ := hloop (regs.getD rA []) regs hrA hrB hrD hrTA hrTB rfl hTB0
  let rMid := ((regs.set rA []).set rTmpA ((regs.getD rA []).reverse ++ regs.getD rTmpA [])).set rDst wOut
  have hrMid_len : rMid.length = regs.length := by simp [rMid]
  have hrMid_TA : rMid.getD rTmpA [] = (regs.getD rA []).reverse := by
    dsimp only [rMid]; rw [list_getD_set_ne hDTA, list_getD_set_self (by simpa using hrTA), hTA0, List.append_nil]
  have hrMid_A : rMid.getD rA [] = [] := by
    dsimp only [rMid]; rw [list_getD_set_ne (Ne.symm hAD), list_getD_set_ne (Ne.symm hATA), list_getD_set_self hrA]
  have hrev := revMove_exec A rTmpA rA (Ne.symm hATA) rMid (by omega) (by omega)
  have hfinal : (rMid.set rTmpA []).set rA ((rMid.getD rTmpA []).reverse ++ rMid.getD rA []) = regs.set rDst wOut := by
    rw [hrMid_TA, hrMid_A, List.reverse_reverse, List.append_nil]
    apply regs_eq_of_getD (by simp [rMid]); intro i _; dsimp only [rMid]
    rw [list_getD_set (by simp; omega), list_getD_set (by simp; omega),
      list_getD_set (by simp; omega), list_getD_set (by simp; omega), list_getD_set hrA, list_getD_set hrD]
    by_cases h1 : i = rA <;> by_cases h2 : i = rTmpA <;> by_cases h3 : i = rDst <;> simp_all
  rw [hfinal, hrMid_TA, List.length_reverse] at hrev
  refine ⟨wOut, t₁ + (4 * (regs.getD rA []).length + 1), hwOut, ?_, by simpa [mulAppend] using ProgExec.seq hex₁ hrev⟩
  have hcalc : (regs.getD rA []).length * (9 * (regs.getD rB []).length + 6) + 1 +
      (4 * (regs.getD rA []).length + 1) ≤ ((regs.getD rA []).length + 1) * (9 * (regs.getD rB []).length + 12) := by
    nlinarith
  omega

/-- Compute a word of exact length `|rBase| ^ d` into `rOut` (assuming `rOut = []` and scratch
    registers `rTmp1, rTmp2, rTmp3 = []`), preserving `rBase` and leaving all scratch empty. -/
def powLenProg (rBase rOut rTmp1 rTmp2 rTmp3 : Nat) : Nat → Prog
  | 0 => .push rOut true
  | d + 1 =>
      .seq (powLenProg rBase rOut rTmp1 rTmp2 rTmp3 d)
        (.seq (revMove rOut rTmp1)
          (.seq (mulAppend rTmp1 rBase rOut rTmp2 rTmp3) (clearReg rTmp1)))

/-- `powLenProg` is query-free. -/
theorem powLenProg_queryFree (rBase rOut rTmp1 rTmp2 rTmp3 d : Nat) :
    (powLenProg rBase rOut rTmp1 rTmp2 rTmp3 d).IsQueryFree := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, revMove_queryFree _ _, mulAppend_queryFree _ _ _ _ _, clearReg_queryFree _⟩

/-- Exact length specification and polynomial step bound for `powLenProg`. -/
theorem powLenProg_exec (A : Word → Bool) (rBase rOut rTmp1 rTmp2 rTmp3 d : Nat)
    (hBO : rBase ≠ rOut) (hB1 : rBase ≠ rTmp1) (hB2 : rBase ≠ rTmp2) (hB3 : rBase ≠ rTmp3)
    (hO1 : rOut ≠ rTmp1) (hO2 : rOut ≠ rTmp2) (hO3 : rOut ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3) :
    ∃ cP dP, ∀ regs,
      rBase < regs.length → rOut < regs.length → rTmp1 < regs.length →
      rTmp2 < regs.length → rTmp3 < regs.length →
      regs.getD rOut [] = [] → regs.getD rTmp1 [] = [] →
      regs.getD rTmp2 [] = [] → regs.getD rTmp3 [] = [] →
      ∃ wOut t, wOut.length = (regs.getD rBase []).length ^ d ∧
        t ≤ polyBound cP dP (regs.getD rBase []).length ∧
        ProgExec A (powLenProg rBase rOut rTmp1 rTmp2 rTmp3 d) regs (regs.set rOut wOut) t [] := by
  induction d with
  | zero =>
    refine ⟨2, 0, fun regs _ _ _ _ _ hO0 _ _ _ => ⟨[true], 1, by simp, by unfold polyBound; omega, ?_⟩⟩
    have hp := ProgExec.push (A := A) rOut true regs; rw [hO0] at hp; exact hp
  | succ d ih =>
    obtain ⟨cP, dP, hih⟩ := ih
    obtain ⟨cM, dM, hM⟩ := polyBound_mul_exists 1 d 22 1
    obtain ⟨cS, dS, hS⟩ := polyBound_add_exists cP dP cM dM
    obtain ⟨cF, dF, hF⟩ := polyBound_add_exists cS dS 10 (d + 1)
    refine ⟨cF, dF, fun regs hrB hrO hr1 hr2 hr3 hO0 h10 h20 h30 => ?_⟩
    obtain ⟨wD, t₁, hwD, ht₁, hex₁⟩ := hih regs hrB hrO hr1 hr2 hr3 hO0 h10 h20 h30
    let r1 := regs.set rOut wD
    have hr1_len : r1.length = regs.length := by simp [r1]
    have hrev := revMove_exec A rOut rTmp1 hO1 r1 (by omega) (by omega)
    let r2 := (r1.set rOut []).set rTmp1 ((r1.getD rOut []).reverse ++ r1.getD rTmp1 [])
    have hr1_O : r1.getD rOut [] = wD := list_getD_set_self hrO
    have hr1_1 : r1.getD rTmp1 [] = [] := by dsimp only [r1]; rw [list_getD_set_ne hO1, h10]
    have hr2_len : r2.length = regs.length := by simp [r2, r1]
    have hr2_1 : r2.getD rTmp1 [] = wD.reverse := by
      dsimp only [r2]; rw [list_getD_set_self (by simp [r1]; omega), hr1_O, hr1_1, List.append_nil]
    have hr2_B : r2.getD rBase [] = regs.getD rBase [] := by
      dsimp only [r2, r1]
      rw [list_getD_set_ne (Ne.symm hB1), list_getD_set_ne (Ne.symm hBO), list_getD_set_ne (Ne.symm hBO)]
    have hr2_O : r2.getD rOut [] = [] := by
      dsimp only [r2]; rw [list_getD_set_ne (Ne.symm hO1), list_getD_set_self (by omega)]
    have hr2_2 : r2.getD rTmp2 [] = [] := by
      dsimp only [r2, r1]; rw [list_getD_set_ne h12, list_getD_set_ne hO2, list_getD_set_ne hO2, h20]
    have hr2_3 : r2.getD rTmp3 [] = [] := by
      dsimp only [r2, r1]; rw [list_getD_set_ne h13, list_getD_set_ne hO3, list_getD_set_ne hO3, h30]
    obtain ⟨wOut, t₂, hwOut, ht₂, hex₂⟩ := mulAppend_exec A rTmp1 rBase rOut rTmp2 rTmp3
      (Ne.symm hB1) (Ne.symm hO1) h12 h13 hBO hB2 hB3 hO2 hO3 h23 r2
      (by omega) (by omega) (by omega) (by omega) (by omega) hr2_2 hr2_3
    let r3 := r2.set rOut wOut
    have hr3_1 : r3.getD rTmp1 [] = wD.reverse := by dsimp only [r3]; rw [list_getD_set_ne hO1, hr2_1]
    have hcl := clearReg_exec A rTmp1 r3 (by simp [r3, r2, r1]; omega)
    have hfinal : r3.set rTmp1 [] = regs.set rOut wOut := by
      apply regs_eq_of_getD (by simp [r3, r2, r1]); intro i _
      by_cases h1 : i = rTmp1
      · subst h1; rw [list_getD_set_self (by simp [r3, r2, r1]; omega), list_getD_set_ne hO1, h10]
      · rw [list_getD_set_ne (Ne.symm h1)]
        by_cases h2 : i = rOut
        · subst h2; dsimp only [r3]; rw [list_getD_set_self (by simp [r2, r1]; omega), list_getD_set_self hrO]
        · dsimp only [r3, r2, r1]
          rw [list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h1),
            list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h2)]
    rw [hfinal] at hcl
    refine ⟨wOut, t₁ + ((4 * (r1.getD rOut []).length + 1) + (t₂ + (4 * (r3.getD rTmp1 []).length + 1))),
      ?_, ?_, ProgExec.seq hex₁ (ProgExec.seq hrev (ProgExec.seq hex₂ hcl))⟩
    · rw [hr2_1, hr2_B, hr2_O, List.length_reverse, List.length_nil, Nat.add_zero, hwD] at hwOut
      simpa [Nat.pow_succ] using hwOut
    · set n := (regs.getD rBase []).length
      have hwD_succ : wD.length + 1 ≤ polyBound 1 d n := by
        rw [hwD]; unfold polyBound; have hp : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d; omega
      have hlin : 9 * n + 12 ≤ polyBound 22 1 n := by unfold polyBound; simp; omega
      have ht₂' : t₂ ≤ polyBound cM dM n := by
        rw [hr2_1, hr2_B, List.length_reverse] at ht₂
        exact Nat.le_trans ht₂ (Nat.le_trans (Nat.mul_le_mul hwD_succ hlin) (hM n))
      have hwd_extra : 4 * wD.length + 1 + (4 * wD.length + 1) ≤ polyBound 10 (d + 1) n := by
        rw [hwD]; unfold polyBound
        have hp : n ^ d ≤ (n + 1) ^ (d + 1) := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ n) d)
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ d))
        omega
      have hsum1 := hS n; have hsum2 := hF n; rw [hr1_O, hr3_1, List.length_reverse]; omega

/-- Repeat `copyAppend rSrc rDst rTmp` `k` times. -/
def repeatCopyAppend (rSrc rDst rTmp : Nat) : Nat → Prog
  | 0 => .skip
  | k + 1 => .seq (copyAppend rSrc rDst rTmp) (repeatCopyAppend rSrc rDst rTmp k)

/-- `repeatCopyAppend` is query-free. -/
theorem repeatCopyAppend_queryFree (rSrc rDst rTmp k : Nat) :
    (repeatCopyAppend rSrc rDst rTmp k).IsQueryFree := by
  induction k with | zero => trivial | succ k ih => exact ⟨copyAppend_queryFree _ _ _, ih⟩

/-- `repeatCopyAppend` increases `rDst`'s length by `k * |rSrc|` in `k * (9 * |rSrc| + 2) + 1` steps. -/
theorem repeatCopyAppend_exec (A : Word → Bool) (rSrc rDst rTmp k : Nat)
    (hsd : rSrc ≠ rDst) (hst : rSrc ≠ rTmp) (hdt : rDst ≠ rTmp)
    (regs : List Word) (hsrc : rSrc < regs.length) (hdst : rDst < regs.length)
    (htmp : rTmp < regs.length) (htmp0 : regs.getD rTmp [] = []) :
    ∃ wOut, wOut.length = k * (regs.getD rSrc []).length + (regs.getD rDst []).length ∧
      ProgExec A (repeatCopyAppend rSrc rDst rTmp k) regs (regs.set rDst wOut)
        (k * (9 * (regs.getD rSrc []).length + 2) + 1) [] := by
  induction k generalizing regs with
  | zero =>
    refine ⟨regs.getD rDst [], by simp, ?_⟩
    have hset : regs.set rDst (regs.getD rDst []) = regs := by
      apply regs_eq_of_getD (by simp); intro i _; rw [list_getD_set hdst]; split <;> simp_all
    rw [hset]; simpa [repeatCopyAppend] using ProgExec.skip (A := A) regs
  | succ k ih =>
    have h1 := copyAppend_exec A rSrc rDst rTmp hsd hst hdt regs hsrc hdst htmp htmp0
    let r1 := regs.set rDst (regs.getD rSrc [] ++ regs.getD rDst [])
    have hr1_src : r1.getD rSrc [] = regs.getD rSrc [] := list_getD_set_ne (Ne.symm hsd)
    have hr1_dst : r1.getD rDst [] = regs.getD rSrc [] ++ regs.getD rDst [] := list_getD_set_self hdst
    have hr1_tmp : r1.getD rTmp [] = [] := by dsimp only [r1]; rw [list_getD_set_ne hdt, htmp0]
    obtain ⟨wOut, hwOut, hex₂⟩ := ih r1 (by simp [r1]; omega) (by simp [r1]; omega) (by simp [r1]; omega) hr1_tmp
    rw [hr1_src, hr1_dst, List.length_append] at hwOut
    rw [hr1_src] at hex₂; dsimp only [r1] at hex₂; rw [list_set_set_self] at hex₂
    have hseq := ProgExec.seq h1 hex₂
    rw [show 9 * (regs.getD rSrc []).length + 2 + (k * (9 * (regs.getD rSrc []).length + 2) + 1) =
        (k + 1) * (9 * (regs.getD rSrc []).length + 2) + 1 by rw [Nat.add_mul, Nat.one_mul]; omega] at hseq
    exact ⟨wOut, by rw [Nat.add_mul, Nat.one_mul]; omega, hseq⟩

/-- Compute a word of exact length `polyBound c d (regs.getD rIn []).length` into `rOut`
    using 6 dedicated initially-empty scratch registers `rBase, rPow, rT1, rT2, rT3`. -/
def polyUnaryProg (c d rIn rOut rBase rPow rT1 rT2 rT3 : Nat) : Prog :=
  .seq (copyAppend rIn rBase rT1)
    (.seq (.push rBase true)
      (.seq (powLenProg rBase rPow rT1 rT2 rT3 d)
        (.seq (repeatCopyAppend rPow rOut rT1 c)
          (.seq (pushTrues rOut c)
            (.seq (clearReg rBase) (clearReg rPow))))))

/-- `polyUnaryProg` is query-free. -/
theorem polyUnaryProg_queryFree (c d rIn rOut rBase rPow rT1 rT2 rT3 : Nat) :
    (polyUnaryProg c d rIn rOut rBase rPow rT1 rT2 rT3).IsQueryFree := by
  exact ⟨copyAppend_queryFree _ _ _, trivial, powLenProg_queryFree _ _ _ _ _ _,
    repeatCopyAppend_queryFree _ _ _ _, pushTrues_queryFree _ _,
    clearReg_queryFree _, clearReg_queryFree _⟩

/-- Exact length specification and polynomial step bound for `polyUnaryProg`:
    sets `rOut` to a word of exact length `polyBound c d |rIn|`, preserving `rIn` and all other
    registers, in `≤ polyBound c' d' |rIn|` steps. -/
theorem polyUnaryProg_exec (A : Word → Bool) (c d rIn rOut rBase rPow rT1 rT2 rT3 : Nat)
    (hIB : rIn ≠ rBase) (hI1 : rIn ≠ rT1)
    (hOB : rOut ≠ rBase) (hOP : rOut ≠ rPow) (hO1 : rOut ≠ rT1) (hO2 : rOut ≠ rT2) (hO3 : rOut ≠ rT3)
    (hBP : rBase ≠ rPow) (hB1 : rBase ≠ rT1) (hB2 : rBase ≠ rT2) (hB3 : rBase ≠ rT3)
    (hP1 : rPow ≠ rT1) (hP2 : rPow ≠ rT2) (hP3 : rPow ≠ rT3)
    (h12 : rT1 ≠ rT2) (h13 : rT1 ≠ rT3) (h23 : rT2 ≠ rT3) :
    ∃ c' d', ∀ regs,
      rIn < regs.length → rOut < regs.length → rBase < regs.length → rPow < regs.length →
      rT1 < regs.length → rT2 < regs.length → rT3 < regs.length →
      regs.getD rOut [] = [] → regs.getD rBase [] = [] → regs.getD rPow [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] → regs.getD rT3 [] = [] →
      ∃ wOut t, wOut.length = polyBound c d (regs.getD rIn []).length ∧
        t ≤ polyBound c' d' (regs.getD rIn []).length ∧
        ProgExec A (polyUnaryProg c d rIn rOut rBase rPow rT1 rT2 rT3) regs
          (regs.set rOut wOut) t [] := by
  obtain ⟨cP, dP, hpow⟩ := powLenProg_exec A rBase rPow rT1 rT2 rT3 d
    hBP hB1 hB2 hB3 hP1 hP2 hP3 h12 h13 h23
  obtain ⟨cP1, dP1, hP1b⟩ := polyBound_comp_exists 1 1 cP dP
  obtain ⟨cLin, dLin, hLin⟩ := polyBound_add_exists cP1 dP1 (10 * c + 20) (max d 1)
  refine ⟨cLin, dLin, fun regs hrI hrO hrB hrP hr1 hr2 hr3 hO0 hB0 hP0 h10 h20 h30 => ?_⟩
  have hcp := copyAppend_exec A rIn rBase rT1 hIB hI1 hB1 regs hrI hrB hr1 h10
  let r1 := regs.set rBase (regs.getD rIn [] ++ regs.getD rBase [])
  have hr1_B : r1.getD rBase [] = regs.getD rIn [] := by
    dsimp only [r1]; rw [list_getD_set_self hrB, hB0, List.append_nil]
  have hpush := ProgExec.push (A := A) rBase true r1
  let r2 := r1.set rBase (true :: r1.getD rBase [])
  have hr2_len : r2.length = regs.length := by simp [r2, r1]
  have hr2_B : r2.getD rBase [] = true :: regs.getD rIn [] := by
    dsimp only [r2]; rw [list_getD_set_self (by simp [r1]; omega), hr1_B]
  have hr2_P : r2.getD rPow [] = [] := by dsimp only [r2, r1]; rw [list_getD_set_ne hBP, list_getD_set_ne hBP, hP0]
  have hr2_1 : r2.getD rT1 [] = [] := by dsimp only [r2, r1]; rw [list_getD_set_ne hB1, list_getD_set_ne hB1, h10]
  have hr2_2 : r2.getD rT2 [] = [] := by dsimp only [r2, r1]; rw [list_getD_set_ne hB2, list_getD_set_ne hB2, h20]
  have hr2_3 : r2.getD rT3 [] = [] := by dsimp only [r2, r1]; rw [list_getD_set_ne hB3, list_getD_set_ne hB3, h30]
  have hr2_O : r2.getD rOut [] = [] := by
    dsimp only [r2, r1]; rw [list_getD_set_ne (Ne.symm hOB), list_getD_set_ne (Ne.symm hOB), hO0]
  obtain ⟨wPow, tPow, hwPow, htPow, hexPow⟩ :=
    hpow r2 (by omega) (by omega) (by omega) (by omega) (by omega) hr2_P hr2_1 hr2_2 hr2_3
  let r3 := r2.set rPow wPow
  have hr3_len : r3.length = regs.length := by simp [r3, hr2_len]
  have hr3_P : r3.getD rPow [] = wPow := list_getD_set_self (by omega)
  have hr3_O : r3.getD rOut [] = [] := by dsimp only [r3]; rw [list_getD_set_ne (Ne.symm hOP), hr2_O]
  have hr3_1 : r3.getD rT1 [] = [] := by dsimp only [r3]; rw [list_getD_set_ne hP1, hr2_1]
  obtain ⟨wRep, hwRep, hexRep⟩ := repeatCopyAppend_exec A rPow rOut rT1 c
    (Ne.symm hOP) hP1 hO1 r3 (by omega) (by omega) (by omega) hr3_1
  let r4 := r3.set rOut wRep
  have hpt := pushTrues_exec A rOut c r4 (by simp [r4, hr3_len]; omega)
  let r5 := r4.set rOut (List.replicate c true ++ r4.getD rOut [])
  have hr4_O : r4.getD rOut [] = wRep := list_getD_set_self (by omega)
  have hr5_B : r5.getD rBase [] = true :: regs.getD rIn [] := by
    dsimp only [r5, r4, r3]; rw [list_getD_set_ne hOB, list_getD_set_ne hOB, list_getD_set_ne (Ne.symm hBP), hr2_B]
  have hclB := clearReg_exec A rBase r5 (by simp [r5, r4, hr3_len]; omega)
  let r6 := r5.set rBase []
  have hr6_P : r6.getD rPow [] = wPow := by
    dsimp only [r6, r5, r4]; rw [list_getD_set_ne hBP, list_getD_set_ne hOP, list_getD_set_ne hOP, hr3_P]
  have hclP := clearReg_exec A rPow r6 (by simp [r6, r5, r4, hr3_len]; omega)
  have hfinal : r6.set rPow [] = regs.set rOut (List.replicate c true ++ wRep) := by
    apply regs_eq_of_getD (by simp [r6, r5, r4, r3, r2, r1]); intro i _
    by_cases h1 : i = rPow
    · subst h1; rw [list_getD_set_self (by simp [r6, r5, r4, r3, r2, r1]; omega), list_getD_set_ne hOP, hP0]
    · rw [list_getD_set_ne (Ne.symm h1)]
      by_cases h2 : i = rBase
      · subst h2; dsimp only [r6]
        rw [list_getD_set_self (by simp [r5, r4, r3, r2, r1]; omega), list_getD_set_ne hOB, hB0]
      · dsimp only [r6]; rw [list_getD_set_ne (Ne.symm h2)]
        by_cases h3 : i = rOut
        · subst h3; dsimp only [r5]
          rw [list_getD_set_self (by simp [r4, r3, r2, r1]; omega), list_getD_set_self hrO, hr4_O]
        · dsimp only [r5, r4, r3, r2, r1]
          rw [list_getD_set_ne (Ne.symm h3), list_getD_set_ne (Ne.symm h3),
            list_getD_set_ne (Ne.symm h1), list_getD_set_ne (Ne.symm h2),
            list_getD_set_ne (Ne.symm h2), list_getD_set_ne (Ne.symm h3)]
  rw [hfinal] at hclP
  have hseq := ProgExec.seq hcp (ProgExec.seq hpush (ProgExec.seq hexPow
    (ProgExec.seq hexRep (ProgExec.seq hpt (ProgExec.seq hclB hclP)))))
  set n := (regs.getD rIn []).length
  have hwPow_eq : wPow.length = (n + 1) ^ d := by rw [hr2_B, List.length_cons] at hwPow; exact hwPow
  have hwRep_eq : wRep.length = c * (n + 1) ^ d := by
    rw [hr3_P, hr3_O, List.length_nil, Nat.add_zero, hwPow_eq] at hwRep; exact hwRep
  refine ⟨List.replicate c true ++ wRep, _, by simp [hwRep_eq, polyBound]; omega, ?_, hseq⟩
  have htPow' : tPow ≤ polyBound cP1 dP1 n := by
    rw [hr2_B, List.length_cons] at htPow
    have hle1 : n + 1 ≤ polyBound 1 1 n := by unfold polyBound; simp
    exact Nat.le_trans htPow (Nat.le_trans (polyBound_mono cP dP hle1) (hP1b n))
  have hpow_le : (n + 1) ^ d ≤ (n + 1) ^ max d 1 := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d 1)
  have hn_le : n + 1 ≤ (n + 1) ^ max d 1 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d 1)
  have h1_le : 1 ≤ (n + 1) ^ max d 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hrest : 9 * n + 2 + 1 + (c * (9 * wPow.length + 2) + 1) + (c + 1) +
      (4 * (n + 1) + 1) + (4 * wPow.length + 1) ≤ polyBound (10 * c + 20) (max d 1) n := by
    rw [hwPow_eq]; unfold polyBound
    have hm1 : c * (9 * (n + 1) ^ d + 2) ≤ (9 * c + 2 * c) * (n + 1) ^ max d 1 := by
      have hinner : 9 * (n + 1) ^ d + 2 ≤ 11 * (n + 1) ^ max d 1 := by omega
      calc c * (9 * (n + 1) ^ d + 2) ≤ c * (11 * (n + 1) ^ max d 1) := Nat.mul_le_mul_left c hinner
        _ = (9 * c + 2 * c) * (n + 1) ^ max d 1 := by ring
    nlinarith
  have hsum := hLin n; rw [hr3_P, hr5_B, hr6_P, List.length_cons]; omega

/-! ### Section 7: Explicit Clocking, Oracle Subroutine Composition, and Hierarchy Theorems -/

/-- Check whether two register lists agree on all registers `0 .. maxR` and the extended list
    keeps `emptyReg` equal to `[]`. -/
def RegsPrefixAgree (maxR emptyReg : Nat) (small big : List Word) : Prop :=
  small.length = maxR + 1 ∧
  emptyReg < big.length ∧
  big.getD emptyReg [] = [] ∧
  ∀ r, r ≤ maxR → big.getD r [] = small.getD r []

/-- Target clamping helper for clocked code starting at `basePC` with stride `2`. -/
def clockedTarget (basePC len timeoutPC k : Nat) : Nat :=
  if k < len then basePC + 2 * k else timeoutPC

/-- Sanitize an instruction of a machine with registers `0 .. maxR` and relocate targets for
    clocked execution starting at `basePC`. -/
def clockedInstr (maxR emptyReg basePC len timeoutPC : Nat) : Instr → Instr
  | .halt b => .halt b
  | .jump n => .jump (clockedTarget basePC len timeoutPC n)
  | .push r b n =>
      if r ≤ maxR then .push r b (clockedTarget basePC len timeoutPC n)
      else .jump (clockedTarget basePC len timeoutPC n)
  | .popBranch r e f t =>
      if r ≤ maxR then
        .popBranch r (clockedTarget basePC len timeoutPC e)
          (clockedTarget basePC len timeoutPC f) (clockedTarget basePC len timeoutPC t)
      else .jump (clockedTarget basePC len timeoutPC e)
  | .query r f t =>
      let r' := if r ≤ maxR then r else emptyReg
      .query r' (clockedTarget basePC len timeoutPC f) (clockedTarget basePC len timeoutPC t)

/-- Build the `2`-instructions-per-step clocked body for `code` starting at `basePC`. -/
def buildClockedBody (maxR rClk emptyReg basePC len timeoutPC : Nat) :
    Nat → List Instr → List Instr
  | _, [] => []
  | idx, instr :: rest =>
      .popBranch rClk timeoutPC (basePC + 2 * idx + 1) (basePC + 2 * idx + 1) ::
      clockedInstr maxR emptyReg basePC len timeoutPC instr ::
      buildClockedBody maxR rClk emptyReg basePC len timeoutPC (idx + 1) rest

private theorem buildClockedBody_length (maxR rClk emptyReg basePC len timeoutPC : Nat) :
    ∀ idx code, (buildClockedBody maxR rClk emptyReg basePC len timeoutPC idx code).length =
      2 * code.length := by
  intro idx code
  induction code generalizing idx with
  | nil => rfl
  | cons _ rest ih => simp [buildClockedBody, ih]; omega

private theorem buildClockedBody_getElem (maxR rClk emptyReg basePC len timeoutPC : Nat) :
    ∀ idx code k (hk : k < code.length),
      (buildClockedBody maxR rClk emptyReg basePC len timeoutPC idx code)[2 * k]? =
        some (.popBranch rClk timeoutPC (basePC + 2 * (idx + k) + 1) (basePC + 2 * (idx + k) + 1)) ∧
      (buildClockedBody maxR rClk emptyReg basePC len timeoutPC idx code)[2 * k + 1]? =
        some (clockedInstr maxR emptyReg basePC len timeoutPC code[k]) := by
  intro idx code
  induction code generalizing idx with
  | nil => intro k hk; simp at hk
  | cons instr rest ih =>
    intro k hk
    cases k with
    | zero => simp [buildClockedBody]
    | succ m =>
      have hm : m < rest.length := by simpa using hk
      have ⟨h1, h2⟩ := ih (idx + 1) m hm
      have heq1 : 2 * (m + 1) = (2 * m) + 2 := by omega
      have heq2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have heq3 : idx + 1 + m = idx + (m + 1) := by omega
      rw [heq3] at h1
      constructor
      · simp only [buildClockedBody, heq1]; exact h1
      · simp only [buildClockedBody, heq2, List.getElem_cons_succ]; exact h2

/-- Explicitly clocked version of `M` with polynomial step budget `polyBound c d |x|`.
    Always halts on every oracle `A` and input `x` in polynomial time, and agrees with `M^A(x)`
    whenever `M^A(x)` halts within `polyBound c d |x|` steps. -/
def clockedMachine (M : OracleMachine) (c d : Nat) : OracleMachine :=
  let rClk := M.numRegs + 1
  let rBase := M.numRegs + 2
  let rPow := M.numRegs + 3
  let rT1 := M.numRegs + 4
  let rT2 := M.numRegs + 5
  let rT3 := M.numRegs + 6
  let rEmpty := M.numRegs + 7
  let pInit := polyUnaryProg c d 0 rClk rBase rPow rT1 rT2 rT3
  let basePC := progCodeLen pInit
  let timeoutPC := basePC + 2 * M.code.length
  { numRegs := rEmpty
    code := compileProg pInit 0 basePC ++
      buildClockedBody M.numRegs rClk rEmpty basePC M.code.length timeoutPC 0 M.code ++
      [.halt false] }

/-- `clockedMachine M c d` preserves `QueryFree`. -/
theorem clockedMachine_queryFree {M : OracleMachine} (hqf : QueryFree M) (c d : Nat) :
    QueryFree (clockedMachine M c d) := by
  intro instr hmem
  unfold clockedMachine at hmem
  dsimp only at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact compileProg_queryFree (polyUnaryProg_queryFree c d ..) 0 _ instr h1
  · have haux : ∀ idx code, (∀ i ∈ code, match i with | .query _ _ _ => False | _ => True) →
        ∀ j ∈ buildClockedBody M.numRegs (M.numRegs + 1) (M.numRegs + 7)
          (progCodeLen (polyUnaryProg c d 0 (M.numRegs + 1) (M.numRegs + 2) (M.numRegs + 3)
            (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6)))
          M.code.length
          (progCodeLen (polyUnaryProg c d 0 (M.numRegs + 1) (M.numRegs + 2) (M.numRegs + 3)
            (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6)) + 2 * M.code.length)
          idx code,
          match j with | .query _ _ _ => False | _ => True := by
      intro idx code hc
      induction code generalizing idx with
      | nil => intro j hj; simp [buildClockedBody] at hj
      | cons hd tl ih =>
        intro j hj
        simp only [buildClockedBody, List.mem_cons] at hj
        rcases hj with rfl | rfl | htl
        · trivial
        · have hhd := hc hd (List.mem_cons_self ..)
          cases hd with
          | halt _ => trivial
          | jump _ => trivial
          | push r _ _ => dsimp only [clockedInstr]; by_cases h : r ≤ M.numRegs <;> simp [h]
          | popBranch r _ _ _ => dsimp only [clockedInstr]; by_cases h : r ≤ M.numRegs <;> simp [h]
          | query _ _ _ => exact False.elim hhd
        · exact ih (idx + 1) (fun i hi => hc i (List.mem_cons_of_mem _ hi)) j htl
    exact haux 0 M.code hqf instr h2
  · subst h3; trivial

private theorem clockedMachine_body_get (M : OracleMachine) (c d : Nat) :
    let cm := clockedMachine M c d
    let rClk := M.numRegs + 1
    let rEmpty := M.numRegs + 7
    let basePC := progCodeLen (polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
      (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6))
    let timeoutPC := basePC + 2 * M.code.length
    cm.code[timeoutPC]? = some (.halt false) ∧
    ∀ k (hk : k < M.code.length),
      cm.code[basePC + 2 * k]? =
        some (.popBranch rClk timeoutPC (basePC + 2 * k + 1) (basePC + 2 * k + 1)) ∧
      cm.code[basePC + 2 * k + 1]? =
        some (clockedInstr M.numRegs rEmpty basePC M.code.length timeoutPC M.code[k]) := by
  dsimp only
  let pInit := polyUnaryProg c d 0 (M.numRegs + 1) (M.numRegs + 2) (M.numRegs + 3)
    (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6)
  let basePC := progCodeLen pInit
  let timeoutPC := basePC + 2 * M.code.length
  let body := buildClockedBody M.numRegs (M.numRegs + 1) (M.numRegs + 7)
    basePC M.code.length timeoutPC 0 M.code
  have hlen1 : (compileProg pInit 0 basePC).length = basePC := compileProg_length pInit 0 basePC
  have hlen2 : body.length = 2 * M.code.length :=
    buildClockedBody_length M.numRegs (M.numRegs + 1) (M.numRegs + 7)
      basePC M.code.length timeoutPC 0 M.code
  have hcode : (clockedMachine M c d).code = (compileProg pInit 0 basePC ++ body) ++ [.halt false] := rfl
  constructor
  · have hge : (compileProg pInit 0 basePC ++ body).length ≤ timeoutPC := by
      simp [hlen1, hlen2, timeoutPC]
    rw [hcode, List.getElem?_append_right hge]
    simp [hlen1, hlen2, timeoutPC]
  · intro k hk
    have ⟨hb1, hb2⟩ := buildClockedBody_getElem M.numRegs (M.numRegs + 1) (M.numRegs + 7)
      basePC M.code.length timeoutPC 0 M.code k hk
    simp only [Nat.zero_add] at hb1
    constructor
    · have hlt1 : basePC + 2 * k < (compileProg pInit 0 basePC ++ body).length := by
        simp [hlen1, hlen2]; omega
      rw [hcode, List.getElem?_append_left hlt1, List.getElem?_append_right (by omega)]
      simpa [hlen1] using hb1
    · have hlt2 : basePC + 2 * k + 1 < (compileProg pInit 0 basePC ++ body).length := by
        simp [hlen1, hlen2]; omega
      rw [hcode, List.getElem?_append_left hlt2, List.getElem?_append_right (by omega)]
      have hidx : basePC + 2 * k + 1 - (compileProg pInit 0 basePC).length = 2 * k + 1 := by omega
      rw [hidx]
      exact hb2

private theorem regsPrefixAgree_set {maxR emptyReg : Nat} {small big : List Word} {r : Nat}
    {w : Word} (h : RegsPrefixAgree maxR emptyReg small big) (hr : r ≤ maxR) (hne : r ≠ emptyReg)
    (hbig : r < big.length) :
    RegsPrefixAgree maxR emptyReg (small.set r w) (big.set r w) := by
  refine ⟨by simp [h.1], by simp [h.2.1], by rw [list_getD_set_ne hne, h.2.2.1], fun r' hr' => ?_⟩
  by_cases hrr : r' = r
  · subst hrr; rw [list_getD_set_self hbig, list_getD_set_self (by have := h.1; omega)]
  · rw [list_getD_set_ne (Ne.symm hrr), list_getD_set_ne (Ne.symm hrr)]; exact h.2.2.2 r' hr'

private theorem clockedMachine_halts_body (M : OracleMachine) (c d : Nat) (A : Word → Bool)
    (k : Nat) (pc : Nat) (regs : List Word) (trRev : Trace) :
    let cm := clockedMachine M c d
    let rClk := M.numRegs + 1
    let basePC := progCodeLen (polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
      (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6))
    let timeoutPC := basePC + 2 * M.code.length
    (regs.getD rClk []).length = k →
    (pc = timeoutPC ∨ ∃ j < M.code.length, pc = basePC + 2 * j) →
    ∃ b tr, runFrom cm A (2 * k + 2) ⟨pc, regs, trRev⟩ = some (b, tr) := by
  have ⟨htimeout, hbody⟩ := clockedMachine_body_get M c d
  dsimp only at htimeout hbody ⊢
  set cm := clockedMachine M c d
  set rClk := M.numRegs + 1
  set rEmpty := M.numRegs + 7
  set basePC := progCodeLen (polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
    (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6))
  set timeoutPC := basePC + 2 * M.code.length
  have htarget : ∀ tgt, clockedTarget basePC M.code.length timeoutPC tgt = timeoutPC ∨
      ∃ j' < M.code.length, clockedTarget basePC M.code.length timeoutPC tgt = basePC + 2 * j' := by
    intro tgt; unfold clockedTarget
    by_cases ht : tgt < M.code.length
    · exact Or.inr ⟨tgt, ht, by simp [ht]⟩
    · exact Or.inl (by simp [ht])
  induction k generalizing pc regs trRev with
  | zero =>
    intro hlen hpc
    have hnil : regs.getD rClk [] = [] := List.eq_nil_of_length_eq_zero hlen
    rcases hpc with rfl | ⟨j, hj, rfl⟩
    · exact ⟨false, trRev.reverse, by simp [runFrom, stepConfig, htimeout]⟩
    · have ⟨hp0, _⟩ := hbody j hj
      have hstep : stepConfig cm A ⟨basePC + 2 * j, regs, trRev⟩ =
          .running ⟨timeoutPC, regs, trRev⟩ := by
        unfold stepConfig; rw [hp0]; dsimp only; rw [hnil]
      refine ⟨false, trRev.reverse, ?_⟩
      change runFrom cm A 2 ⟨basePC + 2 * j, regs, trRev⟩ = some (false, trRev.reverse)
      simp only [runFrom, hstep]
      simp [stepConfig, htimeout]
  | succ m ih =>
    intro hlen hpc
    rcases hpc with rfl | ⟨j, hj, rfl⟩
    · exact ⟨false, trRev.reverse, by simp [runFrom, stepConfig, htimeout]⟩
    · cases hclk : regs.getD rClk [] with
      | nil => rw [hclk] at hlen; simp at hlen
      | cons b rest =>
        rw [hclk, List.length_cons] at hlen
        have ⟨hp0, hp1⟩ := hbody j hj
        have hstep0 : stepConfig cm A ⟨basePC + 2 * j, regs, trRev⟩ =
            .running ⟨basePC + 2 * j + 1, regs.set rClk rest, trRev⟩ := by
          cases b <;> (unfold stepConfig; rw [hp0]; dsimp only; rw [hclk])
        let regs1 := regs.set rClk rest
        have hclk1 : (regs1.getD rClk []).length = m := by
          by_cases hr : rClk < regs.length
          · rw [list_getD_set_self hr]; omega
          · have hnone : regs.getD rClk [] = [] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)]
            rw [hnone] at hclk; cases hclk
        have hstep_eq : 2 * (m + 1) + 2 = ((2 * m + 2) + 1) + 1 := by omega
        rw [hstep_eq]; simp only [runFrom, hstep0]
        cases hinstr : M.code[j] with
        | halt ans =>
          refine ⟨ans, trRev.reverse, ?_⟩
          simp [stepConfig, hp1, hinstr, clockedInstr]
        | jump n =>
          have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
              .running ⟨clockedTarget basePC M.code.length timeoutPC n, regs1, trRev⟩ := by
            simp [stepConfig, hp1, hinstr, clockedInstr]
          obtain ⟨b', tr', hrec⟩ := ih _ regs1 trRev hclk1 (htarget n)
          exact ⟨b', tr', by rw [hs]; exact hrec⟩
        | push r bv n =>
          by_cases hrm : r ≤ M.numRegs
          · have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC n,
                  regs1.set r (bv :: regs1.getD r []), trRev⟩ := by
              simp [stepConfig, hp1, hinstr, clockedInstr, hrm]
            have hclk2 : ((regs1.set r (bv :: regs1.getD r [])).getD rClk []).length = m := by
              rw [list_getD_set_ne (by omega), hclk1]
            obtain ⟨b', tr', hrec⟩ := ih _ _ trRev hclk2 (htarget n)
            exact ⟨b', tr', by rw [hs]; exact hrec⟩
          · have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC n, regs1, trRev⟩ := by
              simp [stepConfig, hp1, hinstr, clockedInstr, hrm]
            obtain ⟨b', tr', hrec⟩ := ih _ regs1 trRev hclk1 (htarget n)
            exact ⟨b', tr', by rw [hs]; exact hrec⟩
        | popBranch r e f t =>
          by_cases hrm : r ≤ M.numRegs
          · cases hrg : regs1.getD r [] with
            | nil =>
              have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                  .running ⟨clockedTarget basePC M.code.length timeoutPC e, regs1, trRev⟩ := by
                unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hrg]
              obtain ⟨b', tr', hrec⟩ := ih _ regs1 trRev hclk1 (htarget e)
              exact ⟨b', tr', by rw [hs]; exact hrec⟩
            | cons bv restR =>
              have hclk2 : ((regs1.set r restR).getD rClk []).length = m := by
                rw [list_getD_set_ne (by omega), hclk1]
              cases bv
              · have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                    .running ⟨clockedTarget basePC M.code.length timeoutPC f,
                      regs1.set r restR, trRev⟩ := by
                  unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hrg]
                obtain ⟨b', tr', hrec⟩ := ih _ _ trRev hclk2 (htarget f)
                exact ⟨b', tr', by rw [hs]; exact hrec⟩
              · have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                    .running ⟨clockedTarget basePC M.code.length timeoutPC t,
                      regs1.set r restR, trRev⟩ := by
                  unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hrg]
                obtain ⟨b', tr', hrec⟩ := ih _ _ trRev hclk2 (htarget t)
                exact ⟨b', tr', by rw [hs]; exact hrec⟩
          · have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC e, regs1, trRev⟩ := by
              simp [stepConfig, hp1, hinstr, clockedInstr, hrm]
            obtain ⟨b', tr', hrec⟩ := ih _ regs1 trRev hclk1 (htarget e)
            exact ⟨b', tr', by rw [hs]; exact hrec⟩
        | query r f t =>
          let r' := if r ≤ M.numRegs then r else rEmpty
          let q := regs1.getD r' []
          let ans := A q
          have hs : stepConfig cm A ⟨basePC + 2 * j + 1, regs1, trRev⟩ =
              .running ⟨if ans then clockedTarget basePC M.code.length timeoutPC t
                else clockedTarget basePC M.code.length timeoutPC f, regs1, (q, ans) :: trRev⟩ := by
            simp [stepConfig, hp1, hinstr, clockedInstr, r', q, ans]
          have hpc' : (if ans then clockedTarget basePC M.code.length timeoutPC t
              else clockedTarget basePC M.code.length timeoutPC f) = timeoutPC ∨
              ∃ j' < M.code.length, (if ans then clockedTarget basePC M.code.length timeoutPC t
              else clockedTarget basePC M.code.length timeoutPC f) = basePC + 2 * j' := by
            cases ans <;> simpa using htarget _
          obtain ⟨b', tr', hrec⟩ := ih _ regs1 ((q, ans) :: trRev) hclk1 hpc'
          exact ⟨b', tr', by rw [hs]; exact hrec⟩

private theorem clockedMachine_sim_body (M : OracleMachine) (c d : Nat) (A : Word → Bool)
    (t : Nat) (cfg : Config) (cRegs : List Word) (ans : Bool) (tr : Trace) :
    let cm := clockedMachine M c d
    let rClk := M.numRegs + 1
    let rEmpty := M.numRegs + 7
    let basePC := progCodeLen (polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
      (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6))
    let timeoutPC := basePC + 2 * M.code.length
    RegsPrefixAgree M.numRegs rEmpty cfg.regs cRegs →
    t ≤ (cRegs.getD rClk []).length →
    runFrom M A t cfg = some (ans, tr) →
    runFrom cm A (2 * t)
      ⟨clockedTarget basePC M.code.length timeoutPC cfg.pc, cRegs, cfg.traceRev⟩ = some (ans, tr) := by
  have ⟨htimeout, hbody⟩ := clockedMachine_body_get M c d
  dsimp only at htimeout hbody ⊢
  set cm := clockedMachine M c d
  set rClk := M.numRegs + 1
  set rEmpty := M.numRegs + 7
  set basePC := progCodeLen (polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
    (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6))
  set timeoutPC := basePC + 2 * M.code.length
  induction t generalizing cfg cRegs with
  | zero => intro _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro hagree hclkLen hrun
    cases hclk : cRegs.getD rClk [] with
    | nil => rw [hclk] at hclkLen; simp at hclkLen
    | cons bClk restClk =>
      rw [hclk, List.length_cons] at hclkLen
      have hclkIn : rClk < cRegs.length := by
        by_contra hnot
        have hnone : cRegs.getD rClk [] = [] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hnot)]
        rw [hnone] at hclk; cases hclk
      by_cases hpc : cfg.pc < M.code.length
      · rw [show clockedTarget basePC M.code.length timeoutPC cfg.pc = basePC + 2 * cfg.pc by simp [clockedTarget, hpc]]
        have ⟨hp0, hp1⟩ := hbody cfg.pc hpc
        have hstep0 : stepConfig cm A ⟨basePC + 2 * cfg.pc, cRegs, cfg.traceRev⟩ =
            .running ⟨basePC + 2 * cfg.pc + 1, cRegs.set rClk restClk, cfg.traceRev⟩ := by
          cases bClk <;> (unfold stepConfig; rw [hp0]; dsimp only; rw [hclk])
        let regs1 := cRegs.set rClk restClk
        have hagree1 : RegsPrefixAgree M.numRegs rEmpty cfg.regs regs1 :=
          ⟨hagree.1, by simp [regs1, hagree.2.1],
            by dsimp only [regs1]; rw [list_getD_set_ne (by omega), hagree.2.2.1],
            fun r hr => by dsimp only [regs1]; rw [list_getD_set_ne (by omega)]; exact hagree.2.2.2 r hr⟩
        have hclk1 : k ≤ (regs1.getD rClk []).length := by
          dsimp only [regs1]; rw [list_getD_set_self hclkIn]; omega
        have hcodeM : M.code[cfg.pc]? = some M.code[cfg.pc] := List.getElem?_eq_getElem hpc
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [runFrom, hstep0]; simp only [runFrom, stepConfig, hcodeM] at hrun
        cases hinstr : M.code[cfg.pc] with
        | halt b =>
          rw [hinstr] at hrun; dsimp only at hrun
          simp only [stepConfig, hp1, hinstr, clockedInstr]; exact hrun
        | jump n =>
          rw [hinstr] at hrun; dsimp only at hrun
          simp only [stepConfig, hp1, hinstr, clockedInstr]
          exact ih ⟨n, cfg.regs, cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
        | push r bv n =>
          rw [hinstr] at hrun; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : regs1.getD r [] = cfg.regs.getD r [] := hagree1.2.2.2 r hrm
            have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC n,
                  regs1.set r (bv :: cfg.regs.getD r []), cfg.traceRev⟩ := by
              unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hget_eq]
            have hagree2 := regsPrefixAgree_set hagree1 hrm (by omega) (by have := hagree1.2.1; omega)
              (w := bv :: cfg.regs.getD r [])
            have hclk2 : k ≤ ((regs1.set r (bv :: cfg.regs.getD r [])).getD rClk []).length := by
              rw [list_getD_set_ne (by omega)]; exact hclk1
            rw [hs1]; exact ih ⟨n, cfg.regs.set r (bv :: cfg.regs.getD r []), cfg.traceRev⟩ _ hagree2 hclk2 hrun
          · rw [List.set_eq_of_length_le (by have := hagree.1; omega)] at hrun
            have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC n, regs1, cfg.traceRev⟩ := by
              simp [stepConfig, hp1, hinstr, clockedInstr, hrm]
            rw [hs1]; exact ih ⟨n, cfg.regs, cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
        | popBranch r e f t =>
          rw [hinstr] at hrun; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : regs1.getD r [] = cfg.regs.getD r [] := hagree1.2.2.2 r hrm
            cases hrg : cfg.regs.getD r [] with
            | nil =>
              rw [hrg] at hrun hget_eq; dsimp only at hrun
              have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                  .running ⟨clockedTarget basePC M.code.length timeoutPC e, regs1, cfg.traceRev⟩ := by
                unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hget_eq]
              rw [hs1]; exact ih ⟨e, cfg.regs, cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
            | cons bv restR =>
              rw [hrg] at hrun hget_eq
              have hagree2 := regsPrefixAgree_set hagree1 hrm (by omega) (by have := hagree1.2.1; omega)
                (w := restR)
              have hclk2 : k ≤ ((regs1.set r restR).getD rClk []).length := by
                rw [list_getD_set_ne (by omega)]; exact hclk1
              cases bv
              · have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                    .running ⟨clockedTarget basePC M.code.length timeoutPC f,
                      regs1.set r restR, cfg.traceRev⟩ := by
                  unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hget_eq]
                rw [hs1]; exact ih ⟨f, cfg.regs.set r restR, cfg.traceRev⟩ _ hagree2 hclk2 hrun
              · have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                    .running ⟨clockedTarget basePC M.code.length timeoutPC t,
                      regs1.set r restR, cfg.traceRev⟩ := by
                  unfold stepConfig; rw [hp1, hinstr]; simp only [clockedInstr, hrm, ↓reduceIte]; rw [hget_eq]
                rw [hs1]; exact ih ⟨t, cfg.regs.set r restR, cfg.traceRev⟩ _ hagree2 hclk2 hrun
          · have hnil : cfg.regs.getD r [] = [] := by
              have hl := hagree.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cfg.regs.length ≤ r)]
            rw [hnil] at hrun; dsimp only at hrun
            have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC e, regs1, cfg.traceRev⟩ := by
              simp [stepConfig, hp1, hinstr, clockedInstr, hrm]
            rw [hs1]; exact ih ⟨e, cfg.regs, cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
        | query r f t =>
          rw [hinstr] at hrun; dsimp only at hrun
          have hq_eq : regs1.getD (if r ≤ M.numRegs then r else rEmpty) [] = cfg.regs.getD r [] := by
            by_cases hrm : r ≤ M.numRegs
            · simp only [hrm, ↓reduceIte]; exact hagree1.2.2.2 r hrm
            · simp only [hrm, ↓reduceIte]
              rw [hagree1.2.2.1]
              have hl := hagree.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cfg.regs.length ≤ r)]
          cases hA : A (cfg.regs.getD r [])
          · have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC f, regs1,
                  (cfg.regs.getD r [], false) :: cfg.traceRev⟩ := by
              unfold stepConfig; rw [hp1, hinstr]; dsimp only [clockedInstr]; rw [hq_eq, hA]; rfl
            rw [hA] at hrun
            rw [hs1]; exact ih ⟨f, cfg.regs, (cfg.regs.getD r [], false) :: cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
          · have hs1 : stepConfig cm A ⟨basePC + 2 * cfg.pc + 1, regs1, cfg.traceRev⟩ =
                .running ⟨clockedTarget basePC M.code.length timeoutPC t, regs1,
                  (cfg.regs.getD r [], true) :: cfg.traceRev⟩ := by
              unfold stepConfig; rw [hp1, hinstr]; dsimp only [clockedInstr]; rw [hq_eq, hA]; rfl
            rw [hA] at hrun
            rw [hs1]; exact ih ⟨t, cfg.regs, (cfg.regs.getD r [], true) :: cfg.traceRev⟩ regs1 hagree1 hclk1 hrun
      · rw [show clockedTarget basePC M.code.length timeoutPC cfg.pc = timeoutPC by simp [clockedTarget, hpc]]
        have hnone : M.code[cfg.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hpc)
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [runFrom, stepConfig, htimeout]
        simp only [runFrom, stepConfig, hnone] at hrun
        exact hrun

private theorem progExec_queryFree_indep {p : Prog} (hq : p.IsQueryFree) (A B : Word → Bool)
    {r₀ r₁ : List Word} {t : Nat} {tr : Trace} (he : ProgExec A p r₀ r₁ t tr) :
    ProgExec B p r₀ r₁ t tr := by
  induction he with
  | skip _ => exact ProgExec.skip _
  | push _ _ _ => exact ProgExec.push ..
  | seq _ _ ih₁ ih₂ => exact ProgExec.seq (ih₁ hq.1) (ih₂ hq.2)
  | popEmpty hr _ ih => exact ProgExec.popEmpty hr (ih hq.1)
  | popFalse hr _ ih => exact ProgExec.popFalse hr (ih hq.2.1)
  | popTrue hr _ ih => exact ProgExec.popTrue hr (ih hq.2.2)
  | whileEmpty hr => exact ProgExec.whileEmpty hr
  | whileStep hr hget _ _ ih₁ ih₂ => exact ProgExec.whileStep hr hget (ih₁ hq) (ih₂ hq)
  | query _ _ => exact False.elim hq

/-- **Clocking Theorem:** For every `M`, `c`, `d`, there exist `c'`, `d'` such that
    `clockedMachine M c d` (1) always halts within `polyBound c' d' |x|` steps on EVERY oracle `A`
    and input `x`, and (2) returns the exact same `(ans, tr)` as `M^A(x)` whenever `M^A(x)` halts
    within `polyBound c d |x|` steps. -/
theorem clockedMachine_spec (M : OracleMachine) (c d : Nat) :
    ∃ c' d',
      (∀ (A : Word → Bool) (x : Word),
        ∃ b tr, runWithTrace (clockedMachine M c d) A x (polyBound c' d' x.length) = some (b, tr)) ∧
      (∀ (A : Word → Bool) (x : Word) (ans : Bool) (tr : Trace),
        runWithTrace M A x (polyBound c d x.length) = some (ans, tr) →
        runWithTrace (clockedMachine M c d) A x (polyBound c' d' x.length) = some (ans, tr)) := by
  let cm := clockedMachine M c d
  let rClk := M.numRegs + 1
  let rEmpty := M.numRegs + 7
  let pInit := polyUnaryProg c d 0 rClk (M.numRegs + 2) (M.numRegs + 3)
    (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6)
  let basePC := progCodeLen pInit
  let timeoutPC := basePC + 2 * M.code.length
  obtain ⟨cInit, dInit, hInit⟩ := polyUnaryProg_exec (fun _ => false) c d 0 rClk (M.numRegs + 2)
    (M.numRegs + 3) (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨cSum, dSum, hSum⟩ := polyBound_add_exists cInit dInit (2 * c + 2) d
  have hinit_all : ∀ (A : Word → Bool) (x : Word),
      ∃ wClk tInit, wClk.length = polyBound c d x.length ∧
        tInit ≤ polyBound cInit dInit x.length ∧
        Reaches cm A (initConfig cm x) ⟨basePC, (initConfig cm x).regs.set rClk wClk, []⟩ tInit ∧
        RegsPrefixAgree M.numRegs rEmpty (initConfig M x).regs
          ((initConfig cm x).regs.set rClk wClk) := by
    intro A x
    have hslice : CodeSlice cm 0 (compileProg pInit 0 basePC) := (codeSlice_self cm).left.left
    have hregs0 : (initConfig cm x).regs.length = rEmpty + 1 := by simp [initConfig, cm, clockedMachine, rEmpty]
    have hget0 : (initConfig cm x).regs.getD 0 [] = x := by simp [initConfig]
    have hget_zero : ∀ r, 1 ≤ r → (initConfig cm x).regs.getD r [] = [] := by
      intro r hr; cases r with
      | zero => omega
      | succ m =>
        simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hm : m < cm.numRegs
        · simp [hm]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    obtain ⟨wClk, tInit, hwClk, htInit, hexF⟩ :=
      hInit (initConfig cm x).regs (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (hget_zero rClk (by omega)) (hget_zero _ (by omega))
        (hget_zero _ (by omega)) (hget_zero _ (by omega)) (hget_zero _ (by omega))
        (hget_zero _ (by omega))
    have hexA := progExec_queryFree_indep (polyUnaryProg_queryFree c d ..) _ A hexF
    refine ⟨wClk, tInit, by rwa [hget0] at hwClk, by rwa [hget0] at htInit,
      compileProg_sound (M := cm) (tr₀ := []) hslice hexA,
      ⟨by simp [initConfig], by simp [hregs0],
        by rw [list_getD_set_ne (by omega)]; exact hget_zero rEmpty (by omega),
        fun r hr => by
          rw [list_getD_set_ne (by omega)]
          cases r with
          | zero => simp [initConfig]
          | succ m =>
            rw [hget_zero (m + 1) (by omega)]
            simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            by_cases hm : m < M.numRegs
            · simp [hm]
            · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl⟩⟩
  have htime_le : ∀ n tInit, tInit ≤ polyBound cInit dInit n →
      tInit + (2 * polyBound c d n + 2) ≤ polyBound cSum dSum n := by
    intro n tInit htInit
    have h2p : 2 * polyBound c d n + 2 ≤ polyBound (2 * c + 2) d n := by
      unfold polyBound; have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _); nlinarith
    have hs := hSum n; omega
  refine ⟨cSum, dSum, fun A x => ?_, fun A x ans tr hrun => ?_⟩
  · obtain ⟨wClk, tInit, hwClk, htInit, hreach, _⟩ := hinit_all A x
    have hregs0 : (initConfig cm x).regs.length = rEmpty + 1 := by simp [initConfig, cm, clockedMachine, rEmpty]
    have hpc_start : basePC = timeoutPC ∨ ∃ j < M.code.length, basePC = basePC + 2 * j := by
      by_cases h0 : 0 < M.code.length
      · exact Or.inr ⟨0, h0, by omega⟩
      · exact Or.inl (by dsimp only [timeoutPC]; omega)
    have hclk_val : (((initConfig cm x).regs.set rClk wClk).getD rClk []).length =
        polyBound c d x.length := by rw [list_getD_set_self (by omega), hwClk]
    obtain ⟨b, tr, hbodyRun⟩ := clockedMachine_halts_body M c d A
      (polyBound c d x.length) basePC ((initConfig cm x).regs.set rClk wClk) [] hclk_val hpc_start
    exact ⟨b, tr, runWithTrace_mono cm A x (htime_le x.length tInit htInit) (hreach.runFrom_of_runFrom hbodyRun)⟩
  · obtain ⟨wClk, tInit, hwClk, htInit, hreach, hagree⟩ := hinit_all A x
    have hregs0 : (initConfig cm x).regs.length = rEmpty + 1 := by simp [initConfig, cm, clockedMachine, rEmpty]
    have hclk_val : polyBound c d x.length ≤
        (((initConfig cm x).regs.set rClk wClk).getD rClk []).length := by
      rw [list_getD_set_self (by omega), hwClk]
    have hsim := clockedMachine_sim_body M c d A (polyBound c d x.length) (initConfig M x)
      ((initConfig cm x).regs.set rClk wClk) ans tr hagree hclk_val hrun
    have hpc0 : clockedTarget basePC M.code.length timeoutPC 0 = basePC := by
      unfold clockedTarget; by_cases h0 : 0 < M.code.length
      · simp [h0]
      · have hlen0 : M.code.length = 0 := by omega
        simp [timeoutPC, hlen0]
    rw [show (initConfig M x).pc = 0 from rfl, hpc0] at hsim
    exact runWithTrace_mono cm A x (by have := htime_le x.length tInit htInit; omega)
      (hreach.runFrom_of_runFrom hsim)

/-! #### Oracle Subroutine Composition (`composeOracle`) -/

/-- Relocate and shift a subroutine instruction of `N` into register slice
    `[baseReg, baseReg + N.numRegs]` and code slice `[subCodePC, subCodePC + N.code.length)`. -/
def shiftSubInstr (maxRN baseReg emptyReg subCodePC lenN exitF exitT : Nat) : Instr → Instr
  | .halt false => .jump exitF
  | .halt true => .jump exitT
  | .jump n => .jump (if n < lenN then subCodePC + n else exitF)
  | .push r b n =>
      let tgt := if n < lenN then subCodePC + n else exitF
      if r ≤ maxRN then .push (baseReg + r) b tgt else .jump tgt
  | .popBranch r e f t =>
      let te := if e < lenN then subCodePC + e else exitF
      let tf := if f < lenN then subCodePC + f else exitF
      let tt := if t < lenN then subCodePC + t else exitF
      if r ≤ maxRN then .popBranch (baseReg + r) te tf tt else .jump te
  | .query r f t =>
      let tf := if f < lenN then subCodePC + f else exitF
      let tt := if t < lenN then subCodePC + t else exitF
      let r' := if r ≤ maxRN then baseReg + r else emptyReg
      .query r' tf tt

/-- Fixed instruction length of every query-subroutine block in `composeOracle M N`. -/
def composeSubLen (N : OracleMachine) : Nat :=
  progCodeLen (copyAppend 0 1 2) + N.code.length +
    progCodeLen (clearRange 0 (N.numRegs + 1)) + progCodeLen (clearRange 0 (N.numRegs + 1))

private theorem progCodeLen_copyAppend (a b c : Nat) :
    progCodeLen (copyAppend a b c) = progCodeLen (copyAppend 0 1 2) := by
  rfl

private theorem progCodeLen_clearRange (base k : Nat) :
    progCodeLen (clearRange base k) = progCodeLen (clearRange 0 k) := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [clearRange, progCodeLen, clearReg, ih]

/-- Build the fixed-length subroutine block for instruction `instr` of `M` anchored at `subPC`. -/
def composeSubBlock (M N : OracleMachine) (subPC : Nat) (instr : Instr) : List Instr :=
  let baseReg := M.numRegs + 1
  let scratchReg := M.numRegs + N.numRegs + 2
  let emptyReg := M.numRegs + N.numRegs + 3
  let copyLen := progCodeLen (copyAppend 0 1 2)
  let clrLen := progCodeLen (clearRange 0 (N.numRegs + 1))
  match instr with
  | .query r f t =>
      let r' := if r ≤ M.numRegs then r else emptyReg
      let nPC := subPC + copyLen
      let clrF := nPC + N.code.length
      let clrT := clrF + clrLen
      compileProg (copyAppend r' baseReg scratchReg) subPC nPC ++
      N.code.map (shiftSubInstr N.numRegs baseReg emptyReg nPC N.code.length clrF clrT) ++
      compileProg (clearRange baseReg (N.numRegs + 1)) clrF (clampPC M.code.length f) ++
      compileProg (clearRange baseReg (N.numRegs + 1)) clrT (clampPC M.code.length t)
  | _ => List.replicate (composeSubLen N) (.halt false)

private theorem composeSubBlock_length (M N : OracleMachine) (subPC : Nat) (instr : Instr) :
    (composeSubBlock M N subPC instr).length = composeSubLen N := by
  cases instr <;> simp [composeSubBlock, composeSubLen, compileProg_length,
    progCodeLen_copyAppend, progCodeLen_clearRange]
  omega

/-- Build the main instruction table of `composeOracle M N` replacing each `query` at index `idx`
    with a jump to its fixed-stride subroutine block `mainLen + idx * composeSubLen N`. -/
def buildMainCompose (M N : OracleMachine) : Nat → List Instr → List Instr
  | _, [] => []
  | idx, instr :: rest =>
      let lenM := M.code.length
      let mainLen := lenM + 1
      let subPC := mainLen + idx * composeSubLen N
      let ci :=
        match instr with
        | .halt b => .halt b
        | .jump n => .jump (clampPC lenM n)
        | .push r b n =>
            if r ≤ M.numRegs then .push r b (clampPC lenM n) else .jump (clampPC lenM n)
        | .popBranch r e f t =>
            if r ≤ M.numRegs then
              .popBranch r (clampPC lenM e) (clampPC lenM f) (clampPC lenM t)
            else .jump (clampPC lenM e)
        | .query _ _ _ => .jump subPC
      ci :: buildMainCompose M N (idx + 1) rest

/-- Build the concatenated subroutine table of `composeOracle M N`. -/
def buildSubsCompose (M N : OracleMachine) : Nat → List Instr → List Instr
  | _, [] => []
  | idx, instr :: rest =>
      let subPC := (M.code.length + 1) + idx * composeSubLen N
      composeSubBlock M N subPC instr ++ buildSubsCompose M N (idx + 1) rest

/-- **Subroutine Oracle Composition (`composeOracle M N`):** runs `M`, answering every oracle query
    `q` by executing `N` on `q` in disjoint registers `[M.numRegs + 1 .. M.numRegs + 1 + N.numRegs]`
    and forwarding `N`'s own oracle queries to the outer oracle `A`. -/
def composeOracle (M N : OracleMachine) : OracleMachine where
  numRegs := M.numRegs + N.numRegs + 3
  code := buildMainCompose M N 0 M.code ++ [.halt false] ++ buildSubsCompose M N 0 M.code

/-- If `N` is query-free, then `composeOracle M N` is query-free. -/
theorem composeOracle_queryFree (M : OracleMachine) {N : OracleMachine} (hqf : QueryFree N) :
    QueryFree (composeOracle M N) := by
  intro instr hmem
  unfold composeOracle at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h1 | h2) | h3
  · have hm : ∀ idx code j, j ∈ buildMainCompose M N idx code →
        match j with | .query _ _ _ => False | _ => True := by
      intro idx code
      induction code generalizing idx with
      | nil => intro j hj; simp [buildMainCompose] at hj
      | cons hd tl ih =>
        intro j hj
        simp only [buildMainCompose, List.mem_cons] at hj
        cases hj with
        | inl heq =>
          subst heq
          cases hd with
          | halt _ => trivial
          | jump _ => trivial
          | push r _ _ => dsimp only; by_cases h : r ≤ M.numRegs <;> simp [h]
          | popBranch r _ _ _ => dsimp only; by_cases h : r ≤ M.numRegs <;> simp [h]
          | query _ _ _ => trivial
        | inr htl => exact ih (idx + 1) j htl
    exact hm 0 M.code instr h1
  · subst h2; trivial
  · have hs : ∀ idx code j, j ∈ buildSubsCompose M N idx code →
        match j with | .query _ _ _ => False | _ => True := by
      intro idx code
      induction code generalizing idx with
      | nil => intro j hj; simp [buildSubsCompose] at hj
      | cons hd tl ih =>
        intro j hj
        simp only [buildSubsCompose, List.mem_append] at hj
        cases hj with
        | inl hblk =>
          cases hd with
          | query r f t =>
            simp only [composeSubBlock, List.mem_append, List.mem_map] at hblk
            rcases hblk with ((ha | hb) | hc) | hd'
            · exact compileProg_queryFree (copyAppend_queryFree ..) _ _ j ha
            · obtain ⟨ni, hni, rfl⟩ := hb
              have hni' := hqf ni hni
              cases ni with
              | halt b => cases b <;> trivial
              | jump _ => trivial
              | push r _ _ => dsimp only [shiftSubInstr]; by_cases h : r ≤ N.numRegs <;> simp [h]
              | popBranch r _ _ _ => dsimp only [shiftSubInstr]; by_cases h : r ≤ N.numRegs <;> simp [h]
              | query _ _ _ => exact False.elim hni'
            · exact compileProg_queryFree (clearRange_queryFree ..) _ _ j hc
            · exact compileProg_queryFree (clearRange_queryFree ..) _ _ j hd'
          | _ =>
            simp only [composeSubBlock, List.mem_replicate] at hblk
            rw [hblk.2]; trivial
        | inr htl => exact ih (idx + 1) j htl
    exact hs 0 M.code instr h3

private theorem buildMainCompose_length (M N : OracleMachine) :
    ∀ idx code, (buildMainCompose M N idx code).length = code.length := by
  intro idx code
  induction code generalizing idx with
  | nil => rfl
  | cons _ rest ih => simp [buildMainCompose, ih]

private theorem buildMainCompose_getElem (M N : OracleMachine) :
    ∀ idx code k (hk : k < code.length),
      (buildMainCompose M N idx code)[k]? =
        some (match code[k] with
          | .halt b => .halt b
          | .jump n => .jump (clampPC M.code.length n)
          | .push r b n =>
              if r ≤ M.numRegs then .push r b (clampPC M.code.length n)
              else .jump (clampPC M.code.length n)
          | .popBranch r e f t =>
              if r ≤ M.numRegs then
                .popBranch r (clampPC M.code.length e) (clampPC M.code.length f)
                  (clampPC M.code.length t)
              else .jump (clampPC M.code.length e)
          | .query _ _ _ => .jump ((M.code.length + 1) + (idx + k) * composeSubLen N)) := by
  intro idx code
  induction code generalizing idx with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    intro k hk
    cases k with
    | zero => simp [buildMainCompose]
    | succ m =>
      have hm : m < tl.length := by simpa using hk
      have hrec := ih (idx + 1) m hm
      have hidx : idx + 1 + m = idx + (m + 1) := by omega
      rw [hidx] at hrec
      simpa [buildMainCompose] using hrec

private theorem buildSubsCompose_slice (M N : OracleMachine) :
    ∀ idx code k (hk : k < code.length) i, i < composeSubLen N →
      (buildSubsCompose M N idx code)[k * composeSubLen N + i]? =
        (composeSubBlock M N ((M.code.length + 1) + (idx + k) * composeSubLen N) code[k])[i]? := by
  intro idx code
  induction code generalizing idx with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    intro k hk i hi
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, buildSubsCompose, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [composeSubBlock_length]; exact hi)]
    | succ m =>
      have hm : m < tl.length := by simpa using hk
      have hrec := ih (idx + 1) m hm i hi
      simp only [buildSubsCompose, List.getElem_cons_succ]
      have hlen : (composeSubBlock M N ((M.code.length + 1) + idx * composeSubLen N) hd).length =
          composeSubLen N := composeSubBlock_length M N _ hd
      have hge : composeSubLen N ≤ (m + 1) * composeSubLen N + i := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_append_right (by omega)]
      have hsub : (m + 1) * composeSubLen N + i -
          (composeSubBlock M N ((M.code.length + 1) + idx * composeSubLen N) hd).length =
          m * composeSubLen N + i := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      have hidx : idx + 1 + m = idx + (m + 1) := by omega
      rw [hidx] at hrec
      exact hrec

/-- Invariant relating `N`'s configuration to the shifted register slice inside `composeOracle M N`. -/
def SubRegsAgree (M N : OracleMachine) (nRegs cRegs : List Word) : Prop :=
  nRegs.length = N.numRegs + 1 ∧
  cRegs.length = M.numRegs + N.numRegs + 4 ∧
  cRegs.getD (M.numRegs + N.numRegs + 3) [] = [] ∧
  ∀ r, r ≤ N.numRegs → cRegs.getD (M.numRegs + 1 + r) [] = nRegs.getD r []

private theorem subRegsAgree_set (M N : OracleMachine) {nRegs cRegs : List Word} {r : Nat}
    {w : Word} (h : SubRegsAgree M N nRegs cRegs) (hr : r ≤ N.numRegs) :
    SubRegsAgree M N (nRegs.set r w) (cRegs.set (M.numRegs + 1 + r) w) := by
  refine ⟨by simp [h.1], by simp [h.2.1],
    by rw [list_getD_set_ne (by omega), h.2.2.1], fun r' hr' => ?_⟩
  by_cases hrr : r' = r
  · subst hrr
    rw [list_getD_set_self (by have := h.2.1; omega), list_getD_set_self (by have := h.1; omega)]
  · rw [list_getD_set_ne (by omega), list_getD_set_ne (Ne.symm hrr)]; exact h.2.2.2 r' hr'

private theorem shiftSub_sim (M N : OracleMachine) (A : Word → Bool) (subPC exitF exitT : Nat)
    (C : OracleMachine)
    (hslice : CodeSlice C subPC
      (N.code.map (shiftSubInstr N.numRegs (M.numRegs + 1) (M.numRegs + N.numRegs + 3)
        subPC N.code.length exitF exitT))) :
    ∀ t nCfg cRegs tr₀ ans tr,
      SubRegsAgree M N nCfg.regs cRegs →
      runFrom N A t nCfg = some (ans, tr) →
      ∃ cRegs' trOut t',
        t' ≤ t ∧
        cRegs'.length = cRegs.length ∧
        (∀ r, r ≤ M.numRegs → cRegs'.getD r [] = cRegs.getD r []) ∧
        cRegs'.getD (M.numRegs + N.numRegs + 2) [] = cRegs.getD (M.numRegs + N.numRegs + 2) [] ∧
        cRegs'.getD (M.numRegs + N.numRegs + 3) [] = [] ∧
        totalBits cRegs' ≤ totalBits cRegs + t ∧
        Reaches C A
          ⟨if nCfg.pc < N.code.length then subPC + nCfg.pc else exitF, cRegs, tr₀⟩
          ⟨if ans then exitT else exitF, cRegs', trOut⟩ t' := by
  let baseReg := M.numRegs + 1
  let emptyReg := M.numRegs + N.numRegs + 3
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro nCfg cRegs tr₀ ans tr hagree hrun
    by_cases hpc : nCfg.pc < N.code.length
    · have hgetN : N.code[nCfg.pc]? = some N.code[nCfg.pc] := List.getElem?_eq_getElem hpc
      have hgetC : C.code[subPC + nCfg.pc]? =
          some (shiftSubInstr N.numRegs baseReg emptyReg subPC N.code.length exitF exitT
            N.code[nCfg.pc]) := by
        have hlt : nCfg.pc < (N.code.map (shiftSubInstr N.numRegs baseReg emptyReg subPC
            N.code.length exitF exitT)).length := by simpa using hpc
        simpa [hpc] using hslice nCfg.pc hlt
      simp only [hpc, ↓reduceIte]
      simp only [runFrom, stepConfig, hgetN] at hrun
      cases hinstr : N.code[nCfg.pc] with
      | halt b =>
        rw [hinstr] at hrun; dsimp only at hrun; injection hrun with hp
        have hb : b = ans := (Prod.mk.inj hp).1; subst hb
        have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
            .running ⟨if b then exitT else exitF, cRegs, tr₀⟩ := by
          cases b <;> simp [stepConfig, hgetC, hinstr, shiftSubInstr]
        exact ⟨cRegs, tr₀, 1, by omega, rfl, fun _ _ => rfl, rfl, hagree.2.2.1,
          Nat.le_add_right _ _, Reaches.step hstep (Reaches.refl _)⟩
      | jump n =>
        rw [hinstr] at hrun; dsimp only at hrun
        have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
            .running ⟨if n < N.code.length then subPC + n else exitF, cRegs, tr₀⟩ := by
          simp [stepConfig, hgetC, hinstr, shiftSubInstr]
        obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
          ih ⟨n, nCfg.regs, nCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
        exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega,
          Reaches.step hstep hreach⟩
      | push r bv n =>
        rw [hinstr] at hrun; dsimp only at hrun
        by_cases hrm : r ≤ N.numRegs
        · have hget_eq : cRegs.getD (baseReg + r) [] = nCfg.regs.getD r [] := hagree.2.2.2 r hrm
          let cRegs1 := cRegs.set (baseReg + r) (bv :: nCfg.regs.getD r [])
          have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
              .running ⟨if n < N.code.length then subPC + n else exitF, cRegs1, tr₀⟩ := by
            unfold stepConfig; rw [hgetC, hinstr]; simp only [shiftSubInstr, hrm, ↓reduceIte]
            rw [hget_eq]
          have hagree1 := subRegsAgree_set M N hagree hrm (w := bv :: nCfg.regs.getD r [])
          have hbits1 : totalBits cRegs1 ≤ totalBits cRegs + 1 := by
            dsimp only [cRegs1]; rw [← hget_eq]; exact totalBits_set_push cRegs (baseReg + r) bv
          obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
            ih _ cRegs1 tr₀ ans tr hagree1 hrun
          exact ⟨cR', trO, t' + 1, by omega, by simpa [cRegs1] using hlen',
            fun r₀ hr₀ => by rw [hpre r₀ hr₀]; exact list_getD_set_ne (by omega),
            by rw [hsc]; exact list_getD_set_ne (by omega), hemp, by omega, Reaches.step hstep hreach⟩
        · rw [List.set_eq_of_length_le (by have := hagree.1; omega)] at hrun
          have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
              .running ⟨if n < N.code.length then subPC + n else exitF, cRegs, tr₀⟩ := by
            simp [stepConfig, hgetC, hinstr, shiftSubInstr, hrm]
          obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
            ih ⟨n, nCfg.regs, nCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
          exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega,
            Reaches.step hstep hreach⟩
      | popBranch r e f t =>
        rw [hinstr] at hrun; dsimp only at hrun
        by_cases hrm : r ≤ N.numRegs
        · have hget_eq : cRegs.getD (baseReg + r) [] = nCfg.regs.getD r [] := hagree.2.2.2 r hrm
          cases hrg : nCfg.regs.getD r [] with
          | nil =>
            rw [hrg] at hrun hget_eq
            have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
                .running ⟨if e < N.code.length then subPC + e else exitF, cRegs, tr₀⟩ := by
              unfold stepConfig; rw [hgetC, hinstr]; simp only [shiftSubInstr, hrm, ↓reduceIte]; rw [hget_eq]
            obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
              ih ⟨e, nCfg.regs, nCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
            exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega,
              Reaches.step hstep hreach⟩
          | cons bv restR =>
            rw [hrg] at hrun hget_eq
            let cRegs1 := cRegs.set (baseReg + r) restR
            have hagree1 := subRegsAgree_set M N hagree hrm (w := restR)
            have hbits1 : totalBits cRegs1 ≤ totalBits cRegs :=
              totalBits_set_pop cRegs (baseReg + r) hget_eq
            cases bv
            · have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
                  .running ⟨if f < N.code.length then subPC + f else exitF, cRegs1, tr₀⟩ := by
                unfold stepConfig; rw [hgetC, hinstr]; simp only [shiftSubInstr, hrm, ↓reduceIte]; rw [hget_eq]
              obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
                ih ⟨f, nCfg.regs.set r restR, nCfg.traceRev⟩ cRegs1 tr₀ ans tr hagree1 hrun
              exact ⟨cR', trO, t' + 1, by omega, by simpa [cRegs1] using hlen',
                fun r₀ hr₀ => by rw [hpre r₀ hr₀]; exact list_getD_set_ne (by omega),
                by rw [hsc]; exact list_getD_set_ne (by omega), hemp, by omega, Reaches.step hstep hreach⟩
            · have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
                  .running ⟨if t < N.code.length then subPC + t else exitF, cRegs1, tr₀⟩ := by
                unfold stepConfig; rw [hgetC, hinstr]; simp only [shiftSubInstr, hrm, ↓reduceIte]; rw [hget_eq]
              obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
                ih ⟨t, nCfg.regs.set r restR, nCfg.traceRev⟩ cRegs1 tr₀ ans tr hagree1 hrun
              exact ⟨cR', trO, t' + 1, by omega, by simpa [cRegs1] using hlen',
                fun r₀ hr₀ => by rw [hpre r₀ hr₀]; exact list_getD_set_ne (by omega),
                by rw [hsc]; exact list_getD_set_ne (by omega), hemp, by omega, Reaches.step hstep hreach⟩
        · have hnil : nCfg.regs.getD r [] = [] := by
            have hl := hagree.1
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : nCfg.regs.length ≤ r)]
          rw [hnil] at hrun
          have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
              .running ⟨if e < N.code.length then subPC + e else exitF, cRegs, tr₀⟩ := by
            simp [stepConfig, hgetC, hinstr, shiftSubInstr, hrm]
          obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
            ih ⟨e, nCfg.regs, nCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
          exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega,
            Reaches.step hstep hreach⟩
      | query r f t =>
        rw [hinstr] at hrun; dsimp only at hrun
        have hq_eq : cRegs.getD (if r ≤ N.numRegs then baseReg + r else emptyReg) [] =
            nCfg.regs.getD r [] := by
          by_cases hrm : r ≤ N.numRegs
          · simp only [hrm, ↓reduceIte]; exact hagree.2.2.2 r hrm
          · simp only [hrm, ↓reduceIte]
            rw [hagree.2.2.1]
            have hl := hagree.1
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : nCfg.regs.length ≤ r)]
        cases hA : A (nCfg.regs.getD r [])
        · have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
              .running ⟨if f < N.code.length then subPC + f else exitF, cRegs,
                (nCfg.regs.getD r [], false) :: tr₀⟩ := by
            unfold stepConfig; rw [hgetC, hinstr]; dsimp only [shiftSubInstr]; rw [hq_eq, hA]; rfl
          rw [hA] at hrun
          obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
            ih ⟨f, nCfg.regs, (nCfg.regs.getD r [], false) :: nCfg.traceRev⟩ cRegs
              ((nCfg.regs.getD r [], false) :: tr₀) ans tr hagree hrun
          exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega, Reaches.step hstep hreach⟩
        · have hstep : stepConfig C A ⟨subPC + nCfg.pc, cRegs, tr₀⟩ =
              .running ⟨if t < N.code.length then subPC + t else exitF, cRegs,
                (nCfg.regs.getD r [], true) :: tr₀⟩ := by
            unfold stepConfig; rw [hgetC, hinstr]; dsimp only [shiftSubInstr]; rw [hq_eq, hA]; rfl
          rw [hA] at hrun
          obtain ⟨cR', trO, t', ht', hlen', hpre, hsc, hemp, hbits, hreach⟩ :=
            ih ⟨t, nCfg.regs, (nCfg.regs.getD r [], true) :: nCfg.traceRev⟩ cRegs
              ((nCfg.regs.getD r [], true) :: tr₀) ans tr hagree hrun
          exact ⟨cR', trO, t' + 1, by omega, hlen', hpre, hsc, hemp, by omega, Reaches.step hstep hreach⟩
    · have hnone : N.code[nCfg.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hpc)
      simp only [hpc, ↓reduceIte]
      simp [runFrom, stepConfig, hnone] at hrun
      have hans : ans = false := hrun.1; subst hans
      exact ⟨cRegs, tr₀, 0, Nat.zero_le _, rfl, fun _ _ => rfl, rfl, hagree.2.2.1,
        Nat.le_add_right _ _, Reaches.refl _⟩

/-- Invariant for outer machine `M` inside `composeOracle M N`: registers `0..M.numRegs` match `M`
    and all registers `> M.numRegs` are empty `[]`. -/
def ComposeOuterAgree (M N : OracleMachine) (mRegs cRegs : List Word) : Prop :=
  mRegs.length = M.numRegs + 1 ∧
  cRegs.length = M.numRegs + N.numRegs + 4 ∧
  (∀ r, r ≤ M.numRegs → cRegs.getD r [] = mRegs.getD r []) ∧
  (∀ r, M.numRegs < r → cRegs.getD r [] = [])

private theorem composeOuterAgree_set (M N : OracleMachine) {mRegs cRegs : List Word} {r : Nat}
    {w : Word} (h : ComposeOuterAgree M N mRegs cRegs) (hr : r ≤ M.numRegs) :
    ComposeOuterAgree M N (mRegs.set r w) (cRegs.set r w) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun r' hr' => ?_,
    fun r' hr' => by rw [list_getD_set_ne (by omega)]; exact h.2.2.2 r' hr'⟩
  by_cases hrr : r' = r
  · subst hrr
    rw [list_getD_set_self (by have := h.2.1; omega), list_getD_set_self (by have := h.1; omega)]
  · rw [list_getD_set_ne (Ne.symm hrr), list_getD_set_ne (Ne.symm hrr)]; exact h.2.2.1 r' hr'

private theorem composeOuterAgree_totalBits (M N : OracleMachine) {mRegs cRegs : List Word}
    (h : ComposeOuterAgree M N mRegs cRegs) : totalBits cRegs = totalBits mRegs := by
  have haux : ∀ (l₁ l₂ : List Word), l₁.length ≤ l₂.length →
      (∀ r, r < l₁.length → l₂.getD r [] = l₁.getD r []) →
      (∀ r, l₁.length ≤ r → l₂.getD r [] = []) →
      totalBits l₂ = totalBits l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hzero
      have hnil_bits : ∀ l : List Word, (∀ w ∈ l, w = []) → totalBits l = 0 := by
        intro l hall
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          have hhd : hd = [] := hall hd (List.mem_cons_self ..); subst hhd
          simp only [totalBits, List.map_cons, List.sum_cons, List.length_nil, Nat.zero_add]
          exact ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))
      exact hnil_bits l₂ fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        simpa [List.getD_eq_getElem?_getD, hi] using hzero i (Nat.zero_le i)
    | cons a as ih =>
      intro l₂ hle heq hzero
      cases l₂ with
      | nil => simp at hle
      | cons b bs =>
        have hab : b = a := by simpa using heq 0 (Nat.succ_pos _)
        subst hab
        simp only [totalBits, List.map_cons, List.sum_cons]
        have htl := ih bs (by simpa using hle)
          (fun r hr => by simpa using heq (r + 1) (Nat.succ_lt_succ hr))
          (fun r hr => by simpa using hzero (r + 1) (Nat.succ_le_succ hr))
        simp only [totalBits] at htl; omega
  exact haux mRegs cRegs (by have := h.1; have := h.2.1; omega)
    (fun r hr => h.2.2.1 r (by have := h.1; omega))
    (fun r hr => h.2.2.2 r (by have := h.1; omega))

/-- **Subroutine Composition Theorem (`composeOracle_sim`):**
    Suppose `N` with oracle `A` computes `B q` on every query `q` within `bound q.length` steps
    (for a monotone `bound : Nat → Nat`). If `M^B(x)` halts in `tM` steps with answer `ans`, then
    `(composeOracle M N)^A(x)` halts with the exact same answer `ans` within
    `tM * (18 * (x.length + tM) + 5 * bound (x.length + tM) + 2 * N.numRegs + 20) + 1` steps. -/
theorem composeOracle_sim (M N : OracleMachine) (A B : Word → Bool) (bound : Nat → Nat)
    (hmono : ∀ n₁ n₂, n₁ ≤ n₂ → bound n₁ ≤ bound n₂)
    (hN : ∀ q, ∃ tN, tN ≤ bound q.length ∧ AcceptsIn N A q tN (B q))
    (x : Word) {tM : Nat} {ans : Bool} (hM : AcceptsIn M B x tM ans) :
    AcceptsIn (composeOracle M N) A x
      (tM * (18 * (x.length + tM) + 5 * bound (x.length + tM) + 2 * N.numRegs + 20) + 1) ans := by
  let C := composeOracle M N
  let baseReg := M.numRegs + 1
  let scratchReg := M.numRegs + N.numRegs + 2
  let emptyReg := M.numRegs + N.numRegs + 3
  let mainLen := M.code.length + 1
  have hmainLen : (buildMainCompose M N 0 M.code).length = M.code.length :=
    buildMainCompose_length M N 0 M.code
  have hhaltF : C.code[M.code.length]? = some (.halt false) := by
    unfold C composeOracle
    rw [List.getElem?_append_left (by simp [hmainLen]), List.getElem?_append_right (by omega)]
    simp [hmainLen]
  have hmain_get : ∀ k (hk : k < M.code.length), C.code[k]? = (buildMainCompose M N 0 M.code)[k]? := by
    intro k hk; unfold C composeOracle
    rw [List.getElem?_append_left (by simp [hmainLen]; omega), List.getElem?_append_left (by omega)]
  have hsub_slice : ∀ k (hk : k < M.code.length),
      CodeSlice C (mainLen + k * composeSubLen N)
        (composeSubBlock M N (mainLen + k * composeSubLen N) M.code[k]) := by
    intro k hk i hi
    have hi' : i < composeSubLen N := by rwa [composeSubBlock_length] at hi
    unfold C composeOracle
    rw [List.getElem?_append_right (by simp [hmainLen, mainLen]; omega)]
    have hidx : mainLen + k * composeSubLen N + i -
        (buildMainCompose M N 0 M.code ++ [Instr.halt false]).length = k * composeSubLen N + i := by
      simp [hmainLen, mainLen]; omega
    rw [hidx]
    have hs := buildSubsCompose_slice M N 0 M.code k hk i hi'
    simp only [Nat.zero_add] at hs; rw [hs, List.getElem?_eq_getElem hi]
  have hbud_step : ∀ k U tb₁, tb₁ + k ≤ U →
      k * (18 * (tb₁ + k) + 5 * bound (tb₁ + k) + 2 * N.numRegs + 20) + 1 + 1 ≤
      (k + 1) * (18 * U + 5 * bound U + 2 * N.numRegs + 20) + 1 := by
    intro k U tb₁ hle
    have hbm := hmono _ _ hle
    have hmul := Nat.mul_le_mul_left k (show 18 * (tb₁ + k) + 5 * bound (tb₁ + k) +
      2 * N.numRegs + 20 ≤ 18 * U + 5 * bound U + 2 * N.numRegs + 20 by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hsim : ∀ t mCfg cRegs tr₀ ans tr,
      ComposeOuterAgree M N mCfg.regs cRegs →
      runFrom M B t mCfg = some (ans, tr) →
      ∃ trOut,
        runFrom C A
          (t * (18 * (totalBits mCfg.regs + t) + 5 * bound (totalBits mCfg.regs + t) +
            2 * N.numRegs + 20) + 1)
          ⟨clampPC M.code.length mCfg.pc, cRegs, tr₀⟩ = some (ans, trOut) := by
    intro t
    induction t with
    | zero => intro _ _ _ _ _ _ h; simp [runFrom] at h
    | succ k ih =>
      intro mCfg cRegs tr₀ ans tr hagree hrun
      set U := totalBits mCfg.regs + (k + 1)
      set stepCost := 18 * U + 5 * bound U + 2 * N.numRegs + 20
      by_cases hpc : mCfg.pc < M.code.length
      · rw [show clampPC M.code.length mCfg.pc = mCfg.pc by simp [clampPC, hpc]]
        have hgetM : M.code[mCfg.pc]? = some M.code[mCfg.pc] := List.getElem?_eq_getElem hpc
        have hgetC := (hmain_get mCfg.pc hpc).trans (buildMainCompose_getElem M N 0 M.code mCfg.pc hpc)
        simp only [Nat.zero_add] at hgetC
        simp only [runFrom, stepConfig, hgetM] at hrun
        cases hinstr : M.code[mCfg.pc] with
        | halt b =>
          rw [hinstr] at hrun hgetC; dsimp only at hrun
          injection hrun with hp; have hb : b = ans := (Prod.mk.inj hp).1; subst hb
          refine ⟨tr₀.reverse, runFrom_mono C A (Nat.le_add_left 1 _) ?_⟩
          simp [runFrom, stepConfig, hgetC]
        | jump n =>
          rw [hinstr] at hrun hgetC; dsimp only at hrun
          have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
              .running ⟨clampPC M.code.length n, cRegs, tr₀⟩ := by simp [stepConfig, hgetC]
          obtain ⟨trOut, hrec⟩ := ih ⟨n, mCfg.regs, mCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
          exact ⟨trOut, runFrom_mono C A (hbud_step k U (totalBits mCfg.regs) (by omega))
            (by simp only [runFrom, hstep]; exact hrec)⟩
        | push r bv n =>
          rw [hinstr] at hrun hgetC; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : cRegs.getD r [] = mCfg.regs.getD r [] := hagree.2.2.1 r hrm
            let mRegs1 := mCfg.regs.set r (bv :: mCfg.regs.getD r [])
            let cRegs1 := cRegs.set r (bv :: mCfg.regs.getD r [])
            have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                .running ⟨clampPC M.code.length n, cRegs1, tr₀⟩ := by
              unfold stepConfig; rw [hgetC]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
            have htb1 : totalBits mRegs1 ≤ totalBits mCfg.regs + 1 := totalBits_set_push mCfg.regs r bv
            obtain ⟨trOut, hrec⟩ := ih ⟨n, mRegs1, mCfg.traceRev⟩ cRegs1 tr₀ ans tr
              (composeOuterAgree_set M N hagree hrm) hrun
            exact ⟨trOut, runFrom_mono C A (hbud_step k U (totalBits mRegs1) (by omega))
              (by simp only [runFrom, hstep]; exact hrec)⟩
          · rw [List.set_eq_of_length_le (by have := hagree.1; omega)] at hrun
            have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                .running ⟨clampPC M.code.length n, cRegs, tr₀⟩ := by simp [stepConfig, hgetC, hrm]
            obtain ⟨trOut, hrec⟩ := ih ⟨n, mCfg.regs, mCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
            exact ⟨trOut, runFrom_mono C A (hbud_step k U (totalBits mCfg.regs) (by omega))
              (by simp only [runFrom, hstep]; exact hrec)⟩
        | popBranch r e f t =>
          rw [hinstr] at hrun hgetC; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : cRegs.getD r [] = mCfg.regs.getD r [] := hagree.2.2.1 r hrm
            cases hrg : mCfg.regs.getD r [] with
            | nil =>
              rw [hrg] at hrun hget_eq
              have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                  .running ⟨clampPC M.code.length e, cRegs, tr₀⟩ := by
                unfold stepConfig; rw [hgetC]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
              obtain ⟨trOut, hrec⟩ := ih ⟨e, mCfg.regs, mCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
              exact ⟨trOut, runFrom_mono C A (hbud_step k U (totalBits mCfg.regs) (by omega))
                (by simp only [runFrom, hstep]; exact hrec)⟩
            | cons bv restR =>
              rw [hrg] at hrun hget_eq
              have htb1 : totalBits (mCfg.regs.set r restR) ≤ totalBits mCfg.regs :=
                totalBits_set_pop mCfg.regs r hrg
              cases bv
              · have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                    .running ⟨clampPC M.code.length f, cRegs.set r restR, tr₀⟩ := by
                  unfold stepConfig; rw [hgetC]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
                obtain ⟨trOut, hrec⟩ := ih ⟨f, mCfg.regs.set r restR, mCfg.traceRev⟩
                  (cRegs.set r restR) tr₀ ans tr (composeOuterAgree_set M N hagree hrm) hrun
                exact ⟨trOut, runFrom_mono C A
                  (hbud_step k U (totalBits (mCfg.regs.set r restR)) (by omega))
                  (by simp only [runFrom, hstep]; exact hrec)⟩
              · have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                    .running ⟨clampPC M.code.length t, cRegs.set r restR, tr₀⟩ := by
                  unfold stepConfig; rw [hgetC]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
                obtain ⟨trOut, hrec⟩ := ih ⟨t, mCfg.regs.set r restR, mCfg.traceRev⟩
                  (cRegs.set r restR) tr₀ ans tr (composeOuterAgree_set M N hagree hrm) hrun
                exact ⟨trOut, runFrom_mono C A
                  (hbud_step k U (totalBits (mCfg.regs.set r restR)) (by omega))
                  (by simp only [runFrom, hstep]; exact hrec)⟩
          · have hnil : mCfg.regs.getD r [] = [] := by
              have hl := hagree.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mCfg.regs.length ≤ r)]
            rw [hnil] at hrun
            have hstep : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ =
                .running ⟨clampPC M.code.length e, cRegs, tr₀⟩ := by simp [stepConfig, hgetC, hrm]
            obtain ⟨trOut, hrec⟩ := ih ⟨e, mCfg.regs, mCfg.traceRev⟩ cRegs tr₀ ans tr hagree hrun
            exact ⟨trOut, runFrom_mono C A (hbud_step k U (totalBits mCfg.regs) (by omega))
              (by simp only [runFrom, hstep]; exact hrec)⟩
        | query r f t =>
          rw [hinstr] at hrun hgetC; dsimp only at hrun
          let subPC := mainLen + mCfg.pc * composeSubLen N
          let r' := if r ≤ M.numRegs then r else emptyReg
          let copyLen := progCodeLen (copyAppend 0 1 2)
          let clrLen := progCodeLen (clearRange 0 (N.numRegs + 1))
          let nPC := subPC + copyLen
          let clrF := nPC + N.code.length
          let clrT := clrF + clrLen
          have hstepJ : stepConfig C A ⟨mCfg.pc, cRegs, tr₀⟩ = .running ⟨subPC, cRegs, tr₀⟩ := by
            simp [stepConfig, hgetC, subPC, mainLen]
          have hblkSlice := hsub_slice mCfg.pc hpc; rw [hinstr] at hblkSlice
          dsimp only [composeSubBlock] at hblkSlice
          have hsCopy := hblkSlice.left.left.left
          have hsN : CodeSlice C nPC
              (N.code.map (shiftSubInstr N.numRegs baseReg emptyReg nPC N.code.length clrF clrT)) := by
            simpa [compileProg_length, progCodeLen_copyAppend, nPC, copyLen] using hblkSlice.left.left.right
          have hsClrF : CodeSlice C clrF
              (compileProg (clearRange baseReg (N.numRegs + 1)) clrF (clampPC M.code.length f)) := by
            have h1 := hblkSlice.left.right
            simp only [List.length_append, compileProg_length, progCodeLen_copyAppend, List.length_map] at h1
            have heq : subPC + (copyLen + N.code.length) = clrF := by omega
            rwa [heq] at h1
          have hsClrT : CodeSlice C clrT
              (compileProg (clearRange baseReg (N.numRegs + 1)) clrT (clampPC M.code.length t)) := by
            have h1 := hblkSlice.right
            simp only [List.length_append, compileProg_length, progCodeLen_copyAppend,
              progCodeLen_clearRange, List.length_map] at h1
            have heq : subPC + (copyLen + N.code.length + clrLen) = clrT := by omega
            rwa [heq] at h1
          have hq_eq : cRegs.getD r' [] = mCfg.regs.getD r [] := by
            by_cases hrm : r ≤ M.numRegs
            · simp only [r', hrm, ↓reduceIte]; exact hagree.2.2.1 r hrm
            · simp only [r', hrm, ↓reduceIte]
              rw [hagree.2.2.2 emptyReg (by omega)]
              have hl := hagree.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mCfg.regs.length ≤ r)]
          have hcopyExec := copyAppend_exec A r' baseReg scratchReg (by dsimp only [r']; split <;> omega)
            (by dsimp only [r']; split <;> omega) (by omega) cRegs
            (by have := hagree.2.1; dsimp only [r']; split <;> omega) (by have := hagree.2.1; omega)
            (by have := hagree.2.1; omega) (hagree.2.2.2 scratchReg (by omega))
          let q := mCfg.regs.getD r []
          let cRegs1 := cRegs.set baseReg (q ++ [])
          rw [show cRegs.set baseReg (cRegs.getD r' [] ++ cRegs.getD baseReg []) = cRegs1 by
            rw [hq_eq, hagree.2.2.2 baseReg (by omega)], hq_eq] at hcopyExec
          have hreachCopy : Reaches C A ⟨subPC, cRegs, tr₀⟩ ⟨nPC, cRegs1, tr₀⟩ (9 * q.length + 2) :=
            compileProg_sound (M := C) (tr₀ := tr₀) hsCopy hcopyExec
          obtain ⟨tN, htN, trN, hNrun⟩ := hN q
          have hsubAg : SubRegsAgree M N (initConfig N q).regs cRegs1 := by
            refine ⟨by simp [initConfig], by simp [cRegs1, hagree.2.1],
              by dsimp only [cRegs1]; rw [list_getD_set_ne (by omega)]; exact hagree.2.2.2 emptyReg (by omega),
              fun ri hri => ?_⟩
            cases ri with
            | zero =>
              dsimp only [cRegs1]; rw [Nat.add_zero, list_getD_set_self (by have := hagree.2.1; omega)]
              simp [initConfig]
            | succ m =>
              dsimp only [cRegs1]
              rw [list_getD_set_ne (by omega), hagree.2.2.2 (baseReg + (m + 1)) (by omega)]
              simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              by_cases hm : m < N.numRegs
              · simp [hm]
              · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
          obtain ⟨cRegs2, tr2, tN', htN', hlen2, hpre2, hsc2, hemp2, hbits2, hreachN⟩ :=
            shiftSub_sim M N A nPC clrF clrT C hsN tN (initConfig N q) cRegs1 tr₀ (B q) trN hsubAg hNrun
          have hreachN' : Reaches C A ⟨nPC, cRegs1, tr₀⟩
              ⟨if B q then clrT else clrF, cRegs2, tr2⟩ tN' := by
            by_cases h0 : 0 < N.code.length
            · simpa [initConfig, h0] using hreachN
            · have hN0 : N.code = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hBf : B q = false := by
                cases tN with
                | zero => simp [runWithTrace, runFrom] at hNrun
                | succ t' => simp [runWithTrace, runFrom, stepConfig, hN0] at hNrun; exact hNrun.1
              have hclrEq : clrF = nPC := by dsimp only [clrF]; omega
              simpa [initConfig, h0, hBf, hclrEq] using hreachN
          obtain ⟨tClr, htClr, hclrExec⟩ := clearRange_exec A baseReg (N.numRegs + 1) cRegs2
            (by rw [hlen2]; simp [cRegs1, hagree.2.1]; omega)
          let cRegs3 := zeroRangeRegs cRegs2 baseReg (N.numRegs + 1)
          have hagree3 : ComposeOuterAgree M N mCfg.regs cRegs3 := by
            refine ⟨hagree.1, by dsimp only [cRegs3]; rw [zeroRangeRegs_length, hlen2]; simp [cRegs1, hagree.2.1],
              fun ri hri => ?_, fun ri hri => ?_⟩
            · dsimp only [cRegs3]
              rw [zeroRangeRegs_getD cRegs2 baseReg (N.numRegs + 1) ri
                (by rw [hlen2]; simp [cRegs1, hagree.2.1]; omega)]
              have hnot : ¬ (baseReg ≤ ri ∧ ri < baseReg + (N.numRegs + 1)) := by omega
              simp only [hnot, ↓reduceIte]; rw [hpre2 ri hri]; dsimp only [cRegs1]
              rw [list_getD_set_ne (by omega)]; exact hagree.2.2.1 ri hri
            · dsimp only [cRegs3]
              rw [zeroRangeRegs_getD cRegs2 baseReg (N.numRegs + 1) ri
                (by rw [hlen2]; simp [cRegs1, hagree.2.1]; omega)]
              by_cases hin : baseReg ≤ ri ∧ ri < baseReg + (N.numRegs + 1)
              · simp [hin]
              · simp only [hin, ↓reduceIte]
                by_cases hsc_eq : ri = scratchReg
                · subst hsc_eq; rw [hsc2]; dsimp only [cRegs1]
                  rw [list_getD_set_ne (by omega)]; exact hagree.2.2.2 scratchReg (by omega)
                · by_cases hemp_eq : ri = emptyReg
                  · subst hemp_eq; exact hemp2
                  · have hge : cRegs2.length ≤ ri := by rw [hlen2]; simp [cRegs1, hagree.2.1]; omega
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          have hreachClr : Reaches C A ⟨if B q then clrT else clrF, cRegs2, tr2⟩
              ⟨clampPC M.code.length (if B q then t else f), cRegs3, tr2⟩ tClr := by
            cases hBq : B q <;> simpa [hBq] using
              compileProg_sound (M := C) (tr₀ := tr2) (by first | exact hsClrF | exact hsClrT) hclrExec
          have hreachAll : Reaches C A ⟨mCfg.pc, cRegs, tr₀⟩
              ⟨clampPC M.code.length (if B q then t else f), cRegs3, tr2⟩
              (1 + (9 * q.length + 2) + tN' + tClr) := by
            have h1 := Reaches.step hstepJ (hreachCopy.trans (hreachN'.trans hreachClr))
            have htm : 9 * q.length + 2 + (tN' + tClr) + 1 = 1 + (9 * q.length + 2) + tN' + tClr := by omega
            simpa [htm] using h1
          obtain ⟨trOut, hrec⟩ :=
            ih ⟨if B q then t else f, mCfg.regs, (q, B q) :: mCfg.traceRev⟩ cRegs3 tr2 ans tr
              hagree3 hrun
          have hq_le : q.length ≤ totalBits mCfg.regs := getD_length_le_totalBits mCfg.regs r
          have hbits_c : totalBits cRegs = totalBits mCfg.regs := composeOuterAgree_totalBits M N hagree
          have hbits1 : totalBits cRegs1 ≤ totalBits cRegs + q.length := by
            dsimp only [cRegs1]; rw [show q.length = (q ++ []).length by simp]
            exact totalBits_set_le cRegs baseReg (q ++ [])
          have hbound_q : bound q.length ≤ bound U := hmono _ _ (by omega)
          have hbm : bound (totalBits mCfg.regs + k) ≤ bound U := hmono _ _ (by omega)
          have hmul := Nat.mul_le_mul_left k (show 18 * (totalBits mCfg.regs + k) +
            5 * bound (totalBits mCfg.regs + k) + 2 * N.numRegs + 20 ≤ stepCost by omega)
          have hbud : (1 + (9 * q.length + 2) + tN' + tClr) +
              (k * (18 * (totalBits mCfg.regs + k) + 5 * bound (totalBits mCfg.regs + k) +
                2 * N.numRegs + 20) + 1) ≤ (k + 1) * stepCost + 1 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨trOut, runFrom_mono C A hbud (hreachAll.runFrom_of_runFrom hrec)⟩
      · rw [show clampPC M.code.length mCfg.pc = M.code.length by simp [clampPC, hpc]]
        have hnone : M.code[mCfg.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hpc)
        simp [runFrom, stepConfig, hnone] at hrun
        have hans : ans = false := hrun.1; subst hans
        refine ⟨tr₀.reverse, runFrom_mono C A (Nat.le_add_left 1 _) ?_⟩
        simp [runFrom, stepConfig, hhaltF]
  obtain ⟨trM, hMrun⟩ := hM
  have hagree0 : ComposeOuterAgree M N (initConfig M x).regs (initConfig C x).regs := by
    refine ⟨by simp [initConfig], by simp [initConfig, C, composeOracle], fun r _ => ?_, fun r hr => ?_⟩
    · cases r with
      | zero => simp [initConfig]
      | succ m =>
        simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases h1 : m < C.numRegs <;> by_cases h2 : m < M.numRegs <;> simp [h1, h2]
    · cases r with
      | zero => omega
      | succ m =>
        simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases h1 : m < C.numRegs <;> simp [h1]
  have hcl0 : clampPC M.code.length 0 = 0 := by unfold clampPC; split <;> omega
  obtain ⟨trOut, hres⟩ := hsim tM (initConfig M x) (initConfig C x).regs [] ans trM hagree0 hMrun
  rw [totalBits_initConfig] at hres
  have hcfg0 : (⟨clampPC M.code.length (initConfig M x).pc, (initConfig C x).regs, []⟩ : Config) =
      initConfig C x := by simp [initConfig, hcl0]
  rw [hcfg0] at hres
  exact ⟨trOut, hres⟩

/-- Helper lemma: polynomial-time composition bound for `composeOracle_sim`. -/
theorem composeOracle_poly_bound (cM dM cN dN kN : Nat) :
    ∃ c d, ∀ n,
      polyBound cM dM n *
        (18 * (n + polyBound cM dM n) + 5 * polyBound cN dN (n + polyBound cM dM n) +
          2 * kN + 20) + 1 ≤ polyBound c d n := by
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists 1 1 cM dM
  obtain ⟨c2, d2, h2⟩ := polyBound_comp_exists c1 d1 cN dN
  obtain ⟨c3, d3, h3⟩ := polyBound_add_exists (18 * c1 + 2 * kN + 21) d1 (5 * c2) d2
  obtain ⟨c4, d4, h4⟩ := polyBound_mul_exists cM dM c3 d3
  obtain ⟨c5, d5, h5⟩ := polyBound_add_exists c4 d4 1 0
  refine ⟨c5, d5, fun n => ?_⟩
  have hn : n ≤ polyBound 1 1 n := by unfold polyBound; simp; omega
  have hsum_le : n + polyBound cM dM n ≤ polyBound c1 d1 n :=
    Nat.le_trans (Nat.add_le_add_right hn _) (h1 n)
  have hb_le : polyBound cN dN (n + polyBound cM dM n) ≤ polyBound c2 d2 n :=
    Nat.le_trans (polyBound_mono cN dN hsum_le) (h2 n)
  have hinner : 18 * (n + polyBound cM dM n) + 5 * polyBound cN dN (n + polyBound cM dM n) +
      2 * kN + 20 ≤ polyBound c3 d3 n := by
    have h18 : 18 * (n + polyBound cM dM n) + 2 * kN + 20 ≤
        polyBound (18 * c1 + 2 * kN + 21) d1 n := by
      have hp1 : 18 * polyBound c1 d1 n + 2 * kN + 20 ≤
          polyBound (18 * c1 + 2 * kN + 21) d1 n := by
        unfold polyBound; have hpow : 1 ≤ (n + 1) ^ d1 := Nat.one_le_pow d1 _ (Nat.succ_pos _); nlinarith
      omega
    have h5 : 5 * polyBound cN dN (n + polyBound cM dM n) ≤ polyBound (5 * c2) d2 n := by
      have h5b : 5 * polyBound c2 d2 n = polyBound (5 * c2) d2 n := by unfold polyBound; ring
      omega
    have hs := h3 n; omega
  have hprod : polyBound cM dM n *
      (18 * (n + polyBound cM dM n) + 5 * polyBound cN dN (n + polyBound cM dM n) +
        2 * kN + 20) ≤ polyBound c4 d4 n :=
    Nat.le_trans (Nat.mul_le_mul_left _ hinner) (h4 n)
  have h1le : 1 ≤ polyBound 1 0 n := by unfold polyBound; simp
  have hs5 := h5 n; omega

/-- Polynomial-time Turing reducibility `≤_T^p` is transitive. -/
theorem turingPolyRed_trans {L K H : Word → Bool}
    (hLK : TuringPolyRed L K) (hKH : TuringPolyRed K H) : TuringPolyRed L H := by
  obtain ⟨M, cM, dM, hM⟩ := hLK
  obtain ⟨N, cN, dN, hN⟩ := hKH
  obtain ⟨c, d, hpoly⟩ := composeOracle_poly_bound cM dM cN dN N.numRegs
  refine ⟨composeOracle M N, c, d, fun x => ?_⟩
  obtain ⟨tr, htr⟩ := composeOracle_sim M N H K (polyBound cN dN)
    (fun _ _ h => polyBound_mono cN dN h) (fun q => ⟨polyBound cN dN q.length, le_refl _, hN q⟩) x (hM x)
  exact ⟨tr, runWithTrace_mono _ H x (hpoly x.length) htr⟩

/-- **Trivial-Oracle Collapse (`H ∈ P → P_help(H) = P`):** A polynomial-time helper oracle grants
    no extra power beyond `P`. -/
theorem inPHelp_eq_inP_of_inP {H : Word → Bool} (hH : InP H) (L : Word → Bool) :
    InPHelp H L ↔ InP L := by
  constructor
  · intro hL
    obtain ⟨M, cM, dM, _, hM⟩ := hL
    obtain ⟨N, cN, dN, hqfN, hN⟩ := hH
    obtain ⟨c, d, hpoly⟩ := composeOracle_poly_bound cM dM cN dN N.numRegs
    refine ⟨composeOracle M N, c, d, composeOracle_queryFree M hqfN, fun x => ?_⟩
    obtain ⟨tr, htr⟩ := composeOracle_sim M N (fun _ => false) H (polyBound cN dN)
      (fun _ _ h => polyBound_mono cN dN h) (fun q => ⟨polyBound cN dN q.length, le_refl _, hN q⟩) x (hM x)
    exact ⟨tr, runWithTrace_mono _ (fun _ => false) x (hpoly x.length) htr⟩
  · exact inP_subset_inPHelp H

private theorem compose_clocked_robust {M N : OracleMachine} {L : Word → Bool} {cN dN : Nat}
    (hrobM : IsRobust M L) :
    IsRobust (composeOracle M (clockedMachine N cN dN)) L := by
  obtain ⟨cC, dC, hhaltsC, _⟩ := clockedMachine_spec N cN dN
  let N' := clockedMachine N cN dN
  intro A x
  let BA : Word → Bool := fun q =>
    match runWithTrace N' A q (polyBound cC dC q.length) with
    | some (b, _) => b
    | none => false
  have hBA : ∀ q, ∃ tN, tN ≤ polyBound cC dC q.length ∧ AcceptsIn N' A q tN (BA q) := by
    intro q
    obtain ⟨b, tr, hb⟩ := hhaltsC A q
    refine ⟨polyBound cC dC q.length, le_refl _, tr, ?_⟩
    have hEq : BA q = b := by dsimp only [BA, N']; rw [hb]
    rwa [hEq]
  obtain ⟨tM, htM⟩ := hrobM BA x
  exact ⟨_, composeOracle_sim M N' A BA (polyBound cC dC)
    (fun _ _ h => polyBound_mono cC dC h) hBA x htM⟩

/-- **Monotonicity of Two-Sided Helping (`H ≤_T^p H' → P_help(H) ⊆ P_help(H')`):**
    If `H` is polynomial-time Turing reducible to `H'`, then every language helped by `H`
    is also helped by `H'`. -/
theorem inPHelp_mono_turing {H H' : Word → Bool} (hred : TuringPolyRed H H')
    {L : Word → Bool} (hL : InPHelp H L) : InPHelp H' L := by
  obtain ⟨M, cM, dM, hrobM, hfastM⟩ := hL
  obtain ⟨N, cN, dN, hN⟩ := hred
  obtain ⟨cC, dC, _, hsimC⟩ := clockedMachine_spec N cN dN
  let N' := clockedMachine N cN dN
  obtain ⟨c, d, hpoly⟩ := composeOracle_poly_bound cM dM cC dC N'.numRegs
  refine ⟨composeOracle M N', c, d, compose_clocked_robust hrobM, fun x => ?_⟩
  have hNH : ∀ q, ∃ tN, tN ≤ polyBound cC dC q.length ∧ AcceptsIn N' H' q tN (H q) := by
    intro q; obtain ⟨tr, htr⟩ := hN q
    exact ⟨polyBound cC dC q.length, le_refl _, tr, hsimC H' q (H q) tr htr⟩
  obtain ⟨tr, htr⟩ := composeOracle_sim M N' H' H (polyBound cC dC)
    (fun _ _ h => polyBound_mono cC dC h) hNH x (hfastM x)
  exact ⟨tr, runWithTrace_mono _ H' x (hpoly x.length) htr⟩

/-- **Monotonicity of One-Sided Helping (`H ≤_T^p H' → P_{1-help}(H) ⊆ P_{1-help}(H')`):**
    If `H` is polynomial-time Turing reducible to `H'`, then every language 1-helped by `H`
    is also 1-helped by `H'`. -/
theorem inP1Help_mono_turing {H H' : Word → Bool} (hred : TuringPolyRed H H')
    {L : Word → Bool} (hL : InP1Help H L) : InP1Help H' L := by
  obtain ⟨M, cM, dM, hrobM, hfastM⟩ := hL
  obtain ⟨N, cN, dN, hN⟩ := hred
  obtain ⟨cC, dC, _, hsimC⟩ := clockedMachine_spec N cN dN
  let N' := clockedMachine N cN dN
  obtain ⟨c, d, hpoly⟩ := composeOracle_poly_bound cM dM cC dC N'.numRegs
  refine ⟨composeOracle M N', c, d, compose_clocked_robust hrobM, fun x hx => ?_⟩
  have hNH : ∀ q, ∃ tN, tN ≤ polyBound cC dC q.length ∧ AcceptsIn N' H' q tN (H q) := by
    intro q; obtain ⟨tr, htr⟩ := hN q
    exact ⟨polyBound cC dC q.length, le_refl _, tr, hsimC H' q (H q) tr htr⟩
  obtain ⟨tr, htr⟩ := composeOracle_sim M N' H' H (polyBound cC dC)
    (fun _ _ h => polyBound_mono cC dC h) hNH x (hfastM x hx)
  exact ⟨tr, runWithTrace_mono _ H' x (hpoly x.length) htr⟩

end Schoning85
