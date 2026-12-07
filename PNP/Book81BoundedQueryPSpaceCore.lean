/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Query Polynomial-Space Oracle Machines: Core Model (Book 1981)

This module defines the concrete, finite-syntax oracle register machine model (`BQMachine`) used
throughout our five-module development around Ronald V. Book, *"Bounded query machines: On `NP` and
`PSPACE`"*, *Theoretical Computer Science* **15**(1):27–39 (July 1981),
`doi:10.1016/0304-3975(81)90061-x`.

## Design and Non-Vacuity

Every machine `M : BQMachine` is a finite list of elementary bit-register instructions (`Instr`)
over a fixed register count `M.numRegs`. No arbitrary Lean functions appear inside `BQMachine`;
in particular `BQMachine` is explicitly `Countable` (`bqmachine_countable`), every deterministic
run is computable (`runDetFuel`), and every resource measure is charged operationally:

1. **Time (`dt` of `StepOutcome.step1`):** every step charges at least `1`, and word primitives
   (`copy`, `eq`, `pair`, `unpair`, `incFixed`) charge linearly in operand bit-lengths.
2. **Space (`Cfg.space`):** the exact sum of bit-lengths of all working registers. Every step
   obeys `c'.space ≤ c.space + dt`, so a run of total time `T` never exceeds space `|x| + T`.
3. **Oracle queries (`query`):** each `query` instruction queries `A (getReg c.regs qReg)`,
   whose query word therefore has bit-length at most `c.space`, and charges `+1` to the query
   transcript length.

## Main Definitions and Results

* **Self-delimiting pairing & binary counter (`pairWord`, `unpairWord`, `incFixedBits`):**
  exact lengths, injectivity, and two-sided round trips between width-`n` words and `k < 2 ^ n`.
* **Operational semantics (`step`, `runDetFuel`, `NondetSteps`):**
  deterministic fueled execution returning `(ans, time, peakSpace, transcript)` and
  nondeterministic space-bounded path semantics with explicit transcripts, oracle-agreement
  lemmas, and uniqueness of deterministic runs.
* **Structured compiler (`SProg`, `compile`):**
  combinators (`seq`, `ifEmpty`, `ifHead`, `whileNonEmpty`, `whileTrue`, `queryBranch`,
  `nondetBranch`, `subCall`) compiling into flat `List Instr` blocks, with `DetReach` execution
  lemmas and the big-step evaluator `evalSProg` (its soundness is proved in the next module).
* **Complexity classes:** concrete `InP`, `InNP`, `InCoNP`, `InDPBQ` (`PQUERY(A)`), `InNPBQ`
  (`NPQUERY(A)`), `InCoNPBQ` (`co-NPQUERY(A)`), `InNPSPACE`, and `InPSPACE`, together with
  basic inclusions (`P(A) ⊆ PQUERY(A) ⊆ NPQUERY(A) ⊆ NPSPACE(A)`, `PQUERY(A) ⊆ PSPACE(A)`,
  `PQUERY(A) = co-PQUERY(A)`, `PSPACE(A) = co-PSPACE(A)`, `PSPACE(A) ⊆ NPSPACE(A)`,
  `PQUERY(∅) = PSPACE(∅)`, `NPQUERY(∅) = NPSPACE(∅)`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Book81BoundedQueryPSpaceCore

/-! ## Section 1: Words, Oracles, Pairing, and Fixed-Width Binary Counter -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean oracle mapping binary words to Boolean answers. -/
abbrev Oracle := Word → Bool

/-- The empty oracle answering `false` on every query word. -/
def emptyOracle : Oracle := fun _ => false

/-- Polynomial upper-bound predicate: `f n ≤ c * (n + 1) ^ k` for all `n`. -/
def PolyBound (f : Nat → Nat) : Prop := ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ k

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (c : Nat) : PolyBound (fun _ => c) := ⟨c, 0, fun _ => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) := ⟨1, 1, fun n => by simp⟩

/-- Pointwise upper-bound closure of `PolyBound`. -/
theorem polyBound_mono {f g : Nat → Nat} (hg : PolyBound g) (hfg : ∀ n, f n ≤ g n) : PolyBound f := by
  obtain ⟨c, k, hk⟩ := hg; exact ⟨c, k, fun n => le_trans (hfg n) (hk n)⟩

/-- Sum closure of `PolyBound`. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n + g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf; obtain ⟨c₂, k₂, h₂⟩ := hg; refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
  have hpos : 1 ≤ n + 1 := Nat.succ_pos n
  have hp₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right hpos (le_max_left _ _)
  have hp₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right hpos (le_max_right _ _)
  calc f n + g n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left c₁ hp₁) (Nat.mul_le_mul_left c₂ hp₂)
    _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring

/-- Product closure of `PolyBound`. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n * g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf; obtain ⟨c₂, k₂, h₂⟩ := hg; refine ⟨c₁ * c₂, k₁ + k₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Composition closure of `PolyBound`. -/
theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f (g n)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf; obtain ⟨c₂, k₂, h₂⟩ := hg; refine ⟨c₁ * (c₂ + 1) ^ k₁, k₂ * k₁, fun n => ?_⟩
  have hpos : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hg1 : g n + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    calc g n + 1 ≤ c₂ * (n + 1) ^ k₂ + 1 := Nat.add_le_add_right (h₂ n) 1
      _ ≤ c₂ * (n + 1) ^ k₂ + 1 * (n + 1) ^ k₂ := by simp [hpos]
      _ = (c₂ + 1) * (n + 1) ^ k₂ := by ring
  calc f (g n) ≤ c₁ * (g n + 1) ^ k₁ := h₁ (g n)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hg1 k₁)
    _ = c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₂ * k₁) := by rw [mul_pow, ← pow_mul]; ring

/-- Self-delimiting unary encoding of `n`: `n` copies of `true` followed by `false`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parses a leading `unary n` prefix, returning `some (n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law for `parseUnary` on `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢; rw [ih]; rfl

/-- Soundness of `parseUnary`: decoding `some (n, rest)` determines the input uniquely. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n with
  | nil => cases h
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h; obtain ⟨⟨m, r⟩, hm, hp⟩ := h
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hrec := ih hm; simp only [unary, List.replicate_succ, List.cons_append]
          exact congrArg (true :: ·) hrec

/-- Self-delimiting binary pairing `pairWord x w := unary |x| ++ x ++ w`. -/
def pairWord (x w : Word) : Word := unary x.length ++ x ++ w

/-- Inverse decoder for `pairWord`. -/
def unpairWord (xs : Word) : Option (Word × Word) := (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Exact bit-length of `pairWord x w`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp [pairWord]; omega

/-- Round-trip law: `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_unary_append]; simp

/-- Soundness of `unpairWord`: `unpairWord xs = some (x, w)` implies `xs = pairWord x w`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) : xs = pairWord x w := by
  unfold unpairWord at h; obtain ⟨⟨n, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have ht : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
  rw [parseUnary_sound hp, pairWord, ht, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord`. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word} (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have h' := congrArg unpairWord h; simpa using h'

/-- Length bound for components extracted by `unpairWord`. -/
theorem unpairWord_length_sum {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    2 * x.length + w.length + 1 = xs.length := by
  rw [unpairWord_sound h, pairWord_length]

/-- Little-endian binary value of a word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Little-endian `n`-bit encoding of a natural number `k`. -/
def natToBits : Nat → Nat → Word
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: natToBits n (k / 2)

/-- Length of `natToBits n k` is `n`. -/
@[simp] theorem natToBits_length (n k : Nat) : (natToBits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [bitsToNat, List.length_cons, pow_succ]; cases b <;> simp <;> omega

/-- `bitsToNat` inverts `natToBits n` on `k < 2 ^ n`. -/
theorem bitsToNat_natToBits (n k : Nat) (hk : k < 2 ^ n) : bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero => simp only [pow_zero] at hk; simp [natToBits, bitsToNat]; omega
  | succ n ih =>
      simp only [pow_succ] at hk
      have hk2 : k / 2 < 2 ^ n := by omega
      simp only [natToBits, bitsToNat, ih (k / 2) hk2]
      by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

/-- `natToBits` inverts `bitsToNat` on words of fixed length. -/
theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, bitsToNat, natToBits]
      cases b with
      | false =>
          have h1 : (0 + 2 * bitsToNat bs) % 2 = 0 := by omega
          have h2 : (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp [h1, h2, ih]
      | true =>
          have h1 : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
          have h2 : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp [h1, h2, ih]

/-- Little-endian value of the all-`false` word is `0`. -/
@[simp] theorem bitsToNat_replicate_false (n : Nat) :
    bitsToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNat, ih]

/-- Fixed-width little-endian binary incrementer returning `(nextWord, carryOut)`. -/
def incFixedBits : Word → Word × Bool
  | [] => ([], true)
  | false :: bs => (true :: bs, false)
  | true :: bs =>
      let p := incFixedBits bs
      (false :: p.1, p.2)

/-- `incFixedBits` preserves word length. -/
@[simp] theorem incFixedBits_length (w : Word) : (incFixedBits w).1.length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [incFixedBits]
      | true => simp [incFixedBits, ih]

/-- Arithmetic specification of `incFixedBits`: `bitsToNat w + 1 = bitsToNat w' + carry * 2^|w|`. -/
theorem incFixedBits_arith (w : Word) : bitsToNat w + 1 =
      bitsToNat (incFixedBits w).1 + (if (incFixedBits w).2 then 2 ^ w.length else 0) := by
  induction w with
  | nil => simp [incFixedBits, bitsToNat]
  | cons b bs ih =>
      cases b with
      | false => simp [incFixedBits, bitsToNat]; omega
      | true =>
          simp only [incFixedBits, bitsToNat, List.length_cons, pow_succ]
          cases h : (incFixedBits bs).2 <;> simp [h] at ih ⊢ <;> omega

/-- Overflow condition for `incFixedBits`: `carry = true` iff `bitsToNat w + 1 = 2 ^ w.length`. -/
theorem incFixedBits_carry_iff (w : Word) : (incFixedBits w).2 = true ↔ bitsToNat w + 1 = 2 ^ w.length := by
  have ha := incFixedBits_arith w; have hlt1 := bitsToNat_lt w; have hlt2 := bitsToNat_lt (incFixedBits w).1
  rw [incFixedBits_length] at hlt2; cases h : (incFixedBits w).2 <;> simp [h] at ha ⊢ <;> omega

/-- Non-overflowing increment advances `bitsToNat` by `1`. -/
theorem incFixedBits_val_of_false {w : Word} (h : (incFixedBits w).2 = false) :
    bitsToNat (incFixedBits w).1 = bitsToNat w + 1 := by
  have ha := incFixedBits_arith w; simp [h] at ha; omega

/-- Encoding of `natToBits n 0` is `List.replicate n false`. -/
theorem natToBits_zero (n : Nat) : natToBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToBits, List.replicate_succ, ih]

/-- Overflowing increment wraps to `List.replicate w.length false`. -/
theorem incFixedBits_val_of_true {w : Word} (h : (incFixedBits w).2 = true) :
    (incFixedBits w).1 = List.replicate w.length false := by
  have ha := incFixedBits_arith w; have hlt := bitsToNat_lt w; simp [h] at ha
  have hz : bitsToNat (incFixedBits w).1 = 0 := by omega
  have h1 := natToBits_bitsToNat (incFixedBits w).1; rw [incFixedBits_length, hz, natToBits_zero] at h1; exact h1.symm

/-- `incFixedBits` steps `natToBits n k` to `natToBits n (k + 1)` while `k + 1 < 2 ^ n`. -/
theorem incFixedBits_natToBits_lt (n k : Nat) (hk : k + 1 < 2 ^ n) :
    incFixedBits (natToBits n k) = (natToBits n (k + 1), false) := by
  have hk0 : k < 2 ^ n := by omega
  have hc : (incFixedBits (natToBits n k)).2 = false := by
    cases h : (incFixedBits (natToBits n k)).2 with
    | false => rfl
    | true =>
        have heq := (incFixedBits_carry_iff _).mp h; rw [natToBits_length, bitsToNat_natToBits n k hk0] at heq; omega
  have hv := incFixedBits_val_of_false hc; rw [bitsToNat_natToBits n k hk0] at hv
  have hw : (incFixedBits (natToBits n k)).1 = natToBits n (k + 1) := by
    have h1 := natToBits_bitsToNat (incFixedBits (natToBits n k)).1
    rw [incFixedBits_length, natToBits_length, hv] at h1; exact h1.symm
  exact Prod.ext hw hc

/-- `incFixedBits` overflows on `natToBits n (2 ^ n - 1)`. -/
theorem incFixedBits_natToBits_max (n : Nat) :
    incFixedBits (natToBits n (2 ^ n - 1)) = (List.replicate n false, true) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hc : (incFixedBits (natToBits n (2 ^ n - 1))).2 = true := by
    rw [incFixedBits_carry_iff, natToBits_length, bitsToNat_natToBits n (2 ^ n - 1) (by omega)]; omega
  have hw := incFixedBits_val_of_true hc; rw [natToBits_length] at hw; exact Prod.ext hw hc

/-! ## Section 2: Concrete Finite-Syntax Oracle Register Machine (`BQMachine`) -/

/-- Elementary instructions of a concrete bit-register oracle machine. -/
inductive Instr where
  -- Prepend bit `b` onto register `r`.
  | push (r : Nat) (b : Bool)
  -- Pop the head bit of `src` (if non-empty) and prepend it onto `dst`.
  | pop (src dst : Nat)
  -- Drop the head bit of register `r` (if non-empty).
  | drop (r : Nat)
  -- Clear register `r` to `[]`.
  | clear (r : Nat)
  -- Copy register `src` into register `dst`.
  | copy (src dst : Nat)
  -- Set `dst` to `[get r1 == get r2]`.
  | eq (r1 r2 dst : Nat)
  -- Set `dst` to `pairWord (get r1) (get r2)`.
  | pair (r1 r2 dst : Nat)
  -- Unpack `unpairWord (get src)` into `(d1, d2)` with status `[true]` / `[false]` in `ok`.
  | unpair (src d1 d2 ok : Nat)
  -- Increment fixed-width binary counter `r` in place and store carry `[c]` in `ovf`.
  | incFixed (r ovf : Nat)
  -- Jump to `target` if register `r` is empty, else advance to `pc + 1`.
  | jz (r target : Nat)
  -- Jump to `target` if register `r` begins with `true`, else advance to `pc + 1`.
  | jtrue (r target : Nat)
  -- Unconditional jump to `target`.
  | jmp (target : Nat)
  -- Query oracle `A` on `get qReg`; jump to `targetTrue` on `true`, else `pc + 1`.
  | query (qReg targetTrue : Nat)
  -- Nondeterministic branch to either `pc + 1` or `targetTrue`.
  | nondet (targetTrue : Nat)
  -- Halt execution and return Boolean output `ans`.
  | halt (ans : Bool)
  deriving DecidableEq, Repr

/-- Predicate identifying the nondeterministic branching instruction. -/
def Instr.isNondet : Instr → Bool
  | .nondet _ => true
  | _ => false

/-- All register indices referenced by `i` are strictly below `R`. -/
def Instr.regsBelow (R : Nat) : Instr → Prop
  | .push r _ => r < R
  | .pop s d => s < R ∧ d < R
  | .drop r => r < R
  | .clear r => r < R
  | .copy s d => s < R ∧ d < R
  | .eq r1 r2 d => r1 < R ∧ r2 < R ∧ d < R
  | .pair r1 r2 d => r1 < R ∧ r2 < R ∧ d < R
  | .unpair s d1 d2 ok => s < R ∧ d1 < R ∧ d2 < R ∧ ok < R
  | .incFixed r ovf => r < R ∧ ovf < R
  | .jz r _ => r < R
  | .jtrue r _ => r < R
  | .jmp _ => True
  | .query q _ => q < R
  | .nondet _ => True
  | .halt _ => True

/-- Monotonicity of `Instr.regsBelow` in the register bound. -/
theorem Instr.regsBelow_mono {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) {i : Instr} (h : i.regsBelow R₁) : i.regsBelow R₂ := by
  cases i <;> simp [Instr.regsBelow] at h ⊢ <;> omega

/-- All jump targets referenced by `i` are at most `L`. -/
def Instr.jumpsLe (L : Nat) : Instr → Prop
  | .jz _ t => t ≤ L
  | .jtrue _ t => t ≤ L
  | .jmp t => t ≤ L
  | .query _ t => t ≤ L
  | .nondet t => t ≤ L
  | _ => True

/-- Monotonicity of `Instr.jumpsLe` in the code-length bound. -/
theorem Instr.jumpsLe_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {i : Instr} (h : i.jumpsLe L₁) : i.jumpsLe L₂ := by
  cases i <;> simp [Instr.jumpsLe] at h ⊢ <;> omega

/-- Encoding of `Instr` into a 5-tuple of naturals, establishing countability. -/
def Instr.toCode : Instr → Nat × Nat × Nat × Nat × Nat
  | .push r b => (0, r, if b then 1 else 0, 0, 0)
  | .pop s d => (1, s, d, 0, 0)
  | .drop r => (2, r, 0, 0, 0)
  | .clear r => (3, r, 0, 0, 0)
  | .copy s d => (4, s, d, 0, 0)
  | .eq r1 r2 d => (5, r1, r2, d, 0)
  | .pair r1 r2 d => (6, r1, r2, d, 0)
  | .unpair s d1 d2 ok => (7, s, d1, d2, ok)
  | .incFixed r ovf => (8, r, ovf, 0, 0)
  | .jz r t => (9, r, t, 0, 0)
  | .jtrue r t => (10, r, t, 0, 0)
  | .jmp t => (11, t, 0, 0, 0)
  | .query q t => (12, q, t, 0, 0)
  | .nondet t => (13, t, 0, 0, 0)
  | .halt b => (14, if b then 1 else 0, 0, 0, 0)

/-- Injectivity of `Instr.toCode`. -/
theorem Instr.toCode_injective : Function.Injective Instr.toCode := by
  intro a b h; cases a <;> cases b <;> simp [Instr.toCode] at h
  · rcases h with ⟨rfl, hb⟩
    rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> simp at hb <;> rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · subst h; rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · subst h; rfl
  · rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> simp at h <;> rfl

/-- `Instr` is countable. -/
instance : Countable Instr := Function.Injective.countable Instr.toCode_injective

/-- Concrete finite-syntax oracle register machine. -/
structure BQMachine where
  -- Number of working registers (register `0` receives the input word).
  numRegs : Nat
  -- Finite instruction listing indexed by `pc`.
  code : List Instr
  deriving DecidableEq, Repr

/-- `BQMachine` is countable (explicit non-vacuity: only countably many machines exist). -/
instance bqmachine_countable : Countable BQMachine := by
  refine Function.Injective.countable (f := fun M : BQMachine => (M.numRegs, M.code)) ?_; intro a b h
  cases a; cases b; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

/-- A `BQMachine` is deterministic when no `nondet` instruction appears in its code. -/
def BQMachine.IsDet (M : BQMachine) : Prop := ∀ i ∈ M.code, i.isNondet = false

/-- Decidability of `BQMachine.IsDet`. -/
instance (M : BQMachine) : Decidable M.IsDet := by
  unfold BQMachine.IsDet
  infer_instance

/-- A `BQMachine` is well-formed when it has at least one register, all register indices
lie below `M.numRegs`, and all jump targets lie in `0 .. M.code.length`. -/
def BQMachine.WellFormed (M : BQMachine) : Prop := 1 ≤ M.numRegs ∧ (∀ i ∈ M.code, i.regsBelow M.numRegs) ∧
  (∀ i ∈ M.code, i.jumpsLe M.code.length)

/-- Concrete machine configuration: program counter `pc` and register bank `regs`. -/
structure Cfg where
  -- Current instruction index.
  pc : Nat
  -- Current bitstring contents of all registers.
  regs : List Word
  deriving DecidableEq, Repr

/-- Read register `r` from a register list (defaulting to `[]` if out of range). -/
def getReg (regs : List Word) (r : Nat) : Word := regs.getD r []

/-- Write word `w` into register `r` (no-op if `r ≥ regs.length`). -/
def setReg (regs : List Word) (r : Nat) (w : Word) : List Word := regs.set r w

/-- Total number of bits stored across all registers. -/
def regsSpace (regs : List Word) : Nat := (regs.map List.length).sum

/-- Total working bit-space of configuration `c`. -/
def Cfg.space (c : Cfg) : Nat := regsSpace c.regs

/-- `setReg` preserves the number of registers. -/
@[simp] theorem setReg_length (regs : List Word) (r : Nat) (w : Word) :
    (setReg regs r w).length = regs.length := List.length_set

/-- Reading back the register just written by `setReg` returns `w` when `r < regs.length`. -/
theorem getReg_setReg_self {regs : List Word} {r : Nat} (hr : r < regs.length) (w : Word) :
    getReg (setReg regs r w) r = w := by
  simp [getReg, setReg, List.getD_eq_getElem?_getD, hr]

/-- Reading a different register after `setReg` returns its previous value. -/
theorem getReg_setReg_ne {regs : List Word} {r r' : Nat} (hne : r ≠ r') (w : Word) :
    getReg (setReg regs r w) r' = getReg regs r' := by
  simp [getReg, setReg, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- Every individual register's length is at most `regsSpace regs`. -/
theorem getReg_length_le_regsSpace (regs : List Word) (r : Nat) : (getReg regs r).length ≤ regsSpace regs := by
  induction regs generalizing r with
  | nil => simp [getReg, regsSpace]
  | cons x xs ih =>
      cases r with
      | zero => simp [getReg, regsSpace]
      | succ r =>
          simp only [getReg, List.getD_cons_succ, regsSpace, List.map_cons, List.sum_cons]; have h := ih r
          simp only [getReg, regsSpace] at h; omega

/-- Exact space upper bound for `setReg`: writing `w` adds at most `w.length`. -/
theorem regsSpace_setReg_le (regs : List Word) (r : Nat) (w : Word) :
    regsSpace (setReg regs r w) ≤ regsSpace regs + w.length := by
  induction regs generalizing r with
  | nil => simp [setReg, regsSpace]
  | cons x xs ih =>
      cases r with
      | zero => simp only [setReg, List.set_cons_zero, regsSpace, List.map_cons, List.sum_cons]; omega
      | succ r =>
          simp only [setReg, List.set_cons_succ, regsSpace, List.map_cons, List.sum_cons]; have h := ih r
          simp only [setReg, regsSpace] at h; omega

/-- Writing a word no longer than the previous content cannot increase `regsSpace`. -/
theorem regsSpace_setReg_le_of_le (regs : List Word) (r : Nat) (w : Word) (hle : w.length ≤ (getReg regs r).length) :
    regsSpace (setReg regs r w) ≤ regsSpace regs := by
  induction regs generalizing r with
  | nil => simp [setReg, regsSpace]
  | cons x xs ih =>
      cases r with
      | zero =>
          simp only [getReg, List.getD_cons_zero] at hle
          simp only [setReg, List.set_cons_zero, regsSpace, List.map_cons, List.sum_cons]; omega
      | succ r =>
          simp only [getReg, List.getD_cons_succ] at hle
          simp only [setReg, List.set_cons_succ, regsSpace, List.map_cons, List.sum_cons]; have h := ih r hle
          simp only [setReg, regsSpace] at h; omega

/-- Prepending a single bit onto register `d` increases `regsSpace` by at most `1`. -/
theorem regsSpace_push_le (regs : List Word) (d : Nat) (b : Bool) :
    regsSpace (setReg regs d (b :: getReg regs d)) ≤ regsSpace regs + 1 := by
  induction regs generalizing d with
  | nil => simp [setReg, regsSpace]
  | cons y ys ih =>
      cases d with
      | zero => simp [setReg, getReg, regsSpace]; omega
      | succ d =>
          simp only [setReg, getReg, List.getD_cons_succ, List.set_cons_succ, regsSpace, List.map_cons, List.sum_cons]
          have h := ih d; simp only [setReg, getReg, regsSpace] at h; omega

/-- Dropping the head bit of a non-empty in-range register decreases `regsSpace` by `1`. -/
theorem regsSpace_pop_drop (regs : List Word) (src : Nat) (b : Bool) (rest : Word)
    (hsrc : getReg regs src = b :: rest) (hlt : src < regs.length) :
    regsSpace (setReg regs src rest) + 1 = regsSpace regs := by
  induction regs generalizing src with
  | nil => cases hlt
  | cons x xs ih =>
      cases src with
      | zero => simp only [getReg, List.getD_cons_zero] at hsrc; subst hsrc; simp [setReg, regsSpace]; omega
      | succ s =>
          simp only [getReg, List.getD_cons_succ] at hsrc; simp only [List.length_cons] at hlt
          have hrec := ih s hsrc (by omega)
          simp only [setReg, List.set_cons_succ, regsSpace, List.map_cons, List.sum_cons]
          simp only [setReg, regsSpace] at hrec; omega

/-- Popping a bit from `src` to `dst` never increases total space. -/
theorem regsSpace_pop_le (regs : List Word) (src dst : Nat) (b : Bool) (rest : Word)
    (hsrc : getReg regs src = b :: rest) :
    regsSpace (setReg (setReg regs src rest) dst (b :: getReg (setReg regs src rest) dst)) ≤
      regsSpace regs := by
  by_cases hlt : src < regs.length
  · have hdrop := regsSpace_pop_drop regs src b rest hsrc hlt
    have hadd := regsSpace_push_le (setReg regs src rest) dst b; omega
  · exfalso; have hge : regs.length ≤ src := Nat.not_lt.mp hlt
    simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hsrc

/-- Initial register bank with `x` in register `0` and all remaining registers empty. -/
def initRegs (numRegs : Nat) (x : Word) : List Word := setReg (List.replicate numRegs []) 0 x

/-- `initRegs numRegs x` has length `numRegs`. -/
@[simp] theorem initRegs_length (numRegs : Nat) (x : Word) :
    (initRegs numRegs x).length = numRegs := by
  simp [initRegs]

/-- `regsSpace (initRegs numRegs x) ≤ x.length`. -/
theorem regsSpace_initRegs_le (numRegs : Nat) (x : Word) : regsSpace (initRegs numRegs x) ≤ x.length := by
  have hz : regsSpace (List.replicate numRegs []) = 0 := by
    induction numRegs with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, regsSpace, ih]
  have h := regsSpace_setReg_le (List.replicate numRegs []) 0 x; rw [hz, Nat.zero_add] at h; exact h

/-- When `1 ≤ numRegs`, register `0` of `initRegs numRegs x` holds `x`. -/
theorem getReg_initRegs_zero {numRegs : Nat} (h : 1 ≤ numRegs) (x : Word) : getReg (initRegs numRegs x) 0 = x := by
  exact getReg_setReg_self (by simp; omega) x

/-- Any nonzero register of `initRegs numRegs x` is empty. -/
theorem getReg_initRegs_succ (numRegs : Nat) (x : Word) (r : Nat) : getReg (initRegs numRegs x) (r + 1) = [] := by
  rw [initRegs, getReg_setReg_ne (by omega)]
  by_cases hr : r + 1 < numRegs
  · simp [getReg, List.getD_eq_getElem?_getD, hr]
  · have hge : (List.replicate numRegs ([] : Word)).length ≤ r + 1 := by simp; omega
    simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- Initial configuration of machine `M` on input `x`. -/
def BQMachine.initCfg (M : BQMachine) (x : Word) : Cfg := ⟨0, initRegs M.numRegs x⟩

/-- Initial configuration space is at most `x.length`. -/
theorem BQMachine.initCfg_space_le (M : BQMachine) (x : Word) : (M.initCfg x).space ≤ x.length :=
  regsSpace_initRegs_le M.numRegs x

/-- Single-step execution outcome of an instruction. -/
inductive StepOutcome where
  -- Machine halts with Boolean answer `ans`.
  | halt (ans : Bool)
  -- Deterministic transition to `next` costing `dt` time steps and optional query `(w, b)`.
  | step1 (next : Cfg) (dt : Nat) (qOpt : Option (Word × Bool))
  -- Nondeterministic binary branch to `c1` or `c2` costing `dt` time steps.
  | branch (c1 c2 : Cfg) (dt : Nat)
  deriving DecidableEq, Repr

/-- Execute one instruction `i` at configuration `c` with oracle `A`. -/
def execInstr (i : Instr) (A : Oracle) (c : Cfg) : StepOutcome := match i with
  | .push r b => .step1 ⟨c.pc + 1, setReg c.regs r (b :: getReg c.regs r)⟩ 1 none
  | .pop src dst =>
      match getReg c.regs src with
      | [] => .step1 ⟨c.pc + 1, c.regs⟩ 1 none
      | b :: rest =>
          let r1 := setReg c.regs src rest; let r2 := setReg r1 dst (b :: getReg r1 dst)
          .step1 ⟨c.pc + 1, r2⟩ 1 none
  | .drop r => .step1 ⟨c.pc + 1, setReg c.regs r (getReg c.regs r).tail⟩ 1 none
  | .clear r => .step1 ⟨c.pc + 1, setReg c.regs r []⟩ 1 none
  | .copy src dst =>
      let w := getReg c.regs src
      .step1 ⟨c.pc + 1, setReg c.regs dst w⟩ (w.length + 1) none
  | .eq r1 r2 dst =>
      let w1 := getReg c.regs r1; let w2 := getReg c.regs r2
      .step1 ⟨c.pc + 1, setReg c.regs dst [w1 == w2]⟩ (w1.length + w2.length + 1) none
  | .pair r1 r2 dst =>
      let w1 := getReg c.regs r1; let w2 := getReg c.regs r2
      .step1 ⟨c.pc + 1, setReg c.regs dst (pairWord w1 w2)⟩
        (2 * w1.length + w2.length + 2) none
  | .unpair src d1 d2 ok =>
      let w := getReg c.regs src
      match unpairWord w with
      | none => .step1 ⟨c.pc + 1, setReg c.regs ok [false]⟩ (w.length + 2) none
      | some (a, b) =>
          let r1 := setReg c.regs d1 a; let r2 := setReg r1 d2 b; let r3 := setReg r2 ok [true]
          .step1 ⟨c.pc + 1, r3⟩ (w.length + 2) none
  | .incFixed r ovf =>
      let w := getReg c.regs r; let p := incFixedBits w; let r1 := setReg c.regs r p.1; let r2 := setReg r1 ovf [p.2]
      .step1 ⟨c.pc + 1, r2⟩ (w.length + 2) none
  | .jz r tgt =>
      let nextPc := if (getReg c.regs r).isEmpty then tgt else c.pc + 1
      .step1 ⟨nextPc, c.regs⟩ 1 none
  | .jtrue r tgt =>
      let nextPc := match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1
      .step1 ⟨nextPc, c.regs⟩ 1 none
  | .jmp tgt => .step1 ⟨tgt, c.regs⟩ 1 none
  | .query qReg tgt =>
      let w := getReg c.regs qReg; let b := A w
      .step1 ⟨if b then tgt else c.pc + 1, c.regs⟩ 1 (some (w, b))
  | .nondet tgt => .branch ⟨c.pc + 1, c.regs⟩ ⟨tgt, c.regs⟩ 1
  | .halt ans => .halt ans

/-- Single step of machine `M` at configuration `c` with oracle `A`.
Falling past the end of `M.code` halts with `false`. -/
def BQMachine.step (M : BQMachine) (A : Oracle) (c : Cfg) : StepOutcome := match M.code[c.pc]? with
  | none => .halt false
  | some i => execInstr i A c

/-- Register count is preserved by `step1`. -/
theorem execInstr_step1_regs_length {i : Instr} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (h : execInstr i A c = .step1 c' dt qOpt) :
    c'.regs.length = c.regs.length := by
  cases i <;> simp [execInstr] at h
  · rcases h with ⟨rfl, _, _⟩; simp
  · split at h <;> simp at h <;> rcases h with ⟨rfl, _, _⟩ <;> simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · split at h <;> simp at h <;> rcases h with ⟨rfl, _, _⟩ <;> simp
  · rcases h with ⟨rfl, _, _⟩; simp
  · rcases h with ⟨rfl, _, _⟩; rfl
  · rcases h with ⟨rfl, _, _⟩; rfl
  · rcases h with ⟨rfl, _, _⟩; rfl
  · rcases h with ⟨rfl, _, _⟩; rfl

/-- Program-counter bound preservation under `step1` when `c.pc < L` and `i.jumpsLe L`. -/
theorem execInstr_step1_pc_le {i : Instr} {L : Nat} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (hpc : c.pc < L) (hj : i.jumpsLe L)
    (h : execInstr i A c = .step1 c' dt qOpt) :
    c'.pc ≤ L := by
  cases i <;> simp [execInstr, Instr.jumpsLe] at hj h
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · split at h <;> simp at h <;> rcases h with ⟨rfl, _, _⟩ <;> dsimp <;> omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · split at h <;> simp at h <;> rcases h with ⟨rfl, _, _⟩ <;> dsimp <;> omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; omega
  · rcases h with ⟨rfl, _, _⟩; dsimp; split_ifs <;> omega
  · rcases h with ⟨rfl, _, _⟩; dsimp
    cases getReg c.regs _ with
    | nil => simp; omega
    | cons b _ => cases b <;> simp <;> omega
  · rcases h with ⟨rfl, _, _⟩; exact hj
  · rcases h with ⟨rfl, _, _⟩; dsimp; split_ifs <;> omega

/-- Fundamental resource law: every `step1` satisfies `1 ≤ dt`, `c'.space ≤ c.space + dt`,
and any issued query `(w, b)` satisfies `w.length ≤ c.space ∧ A w = b`. -/
theorem execInstr_step1_bounds {i : Instr} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (h : execInstr i A c = .step1 c' dt qOpt) :
    1 ≤ dt ∧ c'.space ≤ c.space + dt ∧
      (∀ p, qOpt = some p → p.1.length ≤ c.space ∧ A p.1 = p.2) := by
  cases i with
  | push r b =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, regsSpace_push_le c.regs r b, by simp⟩
  | pop src dst =>
      simp only [execInstr] at h; split at h
      · simp only [StepOutcome.step1.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨le_rfl, Nat.le_succ _, by simp⟩
      · rename_i b rest hsrc; simp only [StepOutcome.step1.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨le_rfl, le_trans (regsSpace_pop_le c.regs src dst b rest hsrc) (Nat.le_succ _), by simp⟩
  | drop r =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hle : (getReg c.regs r).tail.length ≤ (getReg c.regs r).length := by cases getReg c.regs r <;> simp
      exact ⟨le_rfl, le_trans (regsSpace_setReg_le_of_le c.regs r _ hle) (Nat.le_succ _), by simp⟩
  | clear r =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, le_trans (regsSpace_setReg_le_of_le c.regs r [] (by simp)) (Nat.le_succ _), by simp⟩
  | copy src dst =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, ?_, by simp⟩; have h1 := regsSpace_setReg_le c.regs dst (getReg c.regs src)
      show regsSpace (setReg c.regs dst (getReg c.regs src)) ≤ regsSpace c.regs + ((getReg c.regs src).length + 1)
      omega
  | eq r1 r2 dst =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, ?_, by simp⟩; have h1 := regsSpace_setReg_le c.regs dst [getReg c.regs r1 == getReg c.regs r2]
      simp only [List.length_singleton] at h1; dsimp [Cfg.space]; omega
  | pair r1 r2 dst =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, ?_, by simp⟩
      have h1 := regsSpace_setReg_le c.regs dst (pairWord (getReg c.regs r1) (getReg c.regs r2))
      rw [pairWord_length] at h1; dsimp [Cfg.space]; omega
  | unpair src d1 d2 ok =>
      simp only [execInstr] at h; split at h
      · simp only [StepOutcome.step1.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨by omega, ?_, by simp⟩; have h1 := regsSpace_setReg_le c.regs ok [false]
        simp only [List.length_singleton] at h1; dsimp [Cfg.space]; omega
      · rename_i a b hunp; simp only [StepOutcome.step1.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨by omega, ?_, by simp⟩; have hsum := unpairWord_length_sum hunp
        have h1 := regsSpace_setReg_le c.regs d1 a; have h2 := regsSpace_setReg_le (setReg c.regs d1 a) d2 b
        have h3 := regsSpace_setReg_le (setReg (setReg c.regs d1 a) d2 b) ok [true]
        simp only [List.length_singleton] at h3; dsimp [Cfg.space]; omega
  | incFixed r ovf =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, ?_, by simp⟩
      have hlen : (incFixedBits (getReg c.regs r)).1.length ≤ (getReg c.regs r).length := by simp
      have h1 := regsSpace_setReg_le_of_le c.regs r _ hlen
      have h2 := regsSpace_setReg_le (setReg c.regs r (incFixedBits (getReg c.regs r)).1) ovf
        [(incFixedBits (getReg c.regs r)).2]
      simp only [List.length_singleton] at h2; dsimp [Cfg.space]; omega
  | jz r tgt =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, Nat.le_succ _, by simp⟩
  | jtrue r tgt =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, Nat.le_succ _, by simp⟩
  | jmp tgt =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, Nat.le_succ _, by simp⟩
  | query qReg tgt =>
      simp only [execInstr, StepOutcome.step1.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨le_rfl, Nat.le_succ _, ?_⟩; intro p hp; cases hp; exact ⟨getReg_length_le_regsSpace c.regs qReg, rfl⟩
  | nondet tgt => simp [execInstr] at h
  | halt ans => simp [execInstr] at h

/-- A deterministic machine never produces a `.branch` outcome. -/
theorem BQMachine.step_ne_branch_of_isDet {M : BQMachine} (hDet : M.IsDet) (A : Oracle) (c : Cfg)
    {c1 c2 : Cfg} {dt : Nat} : M.step A c ≠ .branch c1 c2 dt := by
  unfold BQMachine.step
  cases h : M.code[c.pc]? with
  | none => simp
  | some i =>
      have hi : i.isNondet = false := hDet i (List.mem_of_getElem? h)
      cases i <;> simp [Instr.isNondet, execInstr] at hi ⊢
      · split <;> simp
      · split <;> simp

/-- Single-step oracle agreement when `M.step A₁ c = .step1 c' dt qOpt`. -/
theorem BQMachine.step1_oracle_congr {M : BQMachine} {A₁ A₂ : Oracle} {c c' : Cfg}
    {dt : Nat} {qOpt : Option (Word × Bool)}
    (hstep : M.step A₁ c = .step1 c' dt qOpt)
    (hA : ∀ p, qOpt = some p → A₂ p.1 = p.2) :
    M.step A₂ c = .step1 c' dt qOpt := by
  unfold BQMachine.step at hstep ⊢
  cases hc : M.code[c.pc]? with
  | none => rw [hc] at hstep; cases hstep
  | some i =>
      rw [hc] at hstep
      cases i with
      | query qReg tgt =>
          simp only [execInstr, StepOutcome.step1.injEq] at hstep ⊢
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have hq := hA (getReg c.regs qReg, A₁ (getReg c.regs qReg)) rfl; simp [hq]
      | _ => exact hstep

/-! ## Section 3: Deterministic Fueled Runs and Nondeterministic Space-Bounded Paths -/

/-- Result of a completed deterministic run: `(output, totalTime, peakSpace, queryTranscript)`. -/
structure DetResult where
  -- Boolean halt answer.
  ans : Bool
  -- Total charged time steps.
  time : Nat
  -- Peak bit-space across all visited configurations.
  peakSpace : Nat
  -- Sequence of `(queryWord, oracleAnswer)` pairs issued during the run.
  transcript : List (Word × Bool)
  deriving DecidableEq, Repr

/-- Prepend an optional query-answer entry onto a transcript. -/
def optCons (qOpt : Option (Word × Bool)) (tr : List (Word × Bool)) : List (Word × Bool) := match qOpt with
  | none => tr
  | some p => p :: tr

/-- `optCons none tr = tr`. -/
@[simp] theorem optCons_none (tr : List (Word × Bool)) : optCons none tr = tr := rfl

/-- `optCons (some p) tr = p :: tr`. -/
@[simp] theorem optCons_some (p : Word × Bool) (tr : List (Word × Bool)) : optCons (some p) tr = p :: tr := rfl

/-- `optCons` commutes with list append. -/
@[simp] theorem optCons_append (qOpt : Option (Word × Bool)) (tr₁ tr₂ : List (Word × Bool)) :
    optCons qOpt tr₁ ++ tr₂ = optCons qOpt (tr₁ ++ tr₂) := by
  cases qOpt <;> rfl

/-- Length of `optCons qOpt tr` is at most `tr.length + 1`. -/
theorem optCons_length_le (qOpt : Option (Word × Bool)) (tr : List (Word × Bool)) :
    (optCons qOpt tr).length ≤ tr.length + 1 := by
  cases qOpt <;> simp

/-- Computable fueled runner for deterministic `BQMachine`s starting from configuration `c`. -/
def runDetFuel (M : BQMachine) (A : Oracle) : Nat → Cfg → Option DetResult
  | 0, _ => none
  | fuel + 1, c =>
      match M.step A c with
      | .halt ans => some ⟨ans, 1, c.space, []⟩
      | .step1 c' dt qOpt =>
          (runDetFuel M A fuel c').map fun r =>
            ⟨r.ans, dt + r.time, max c.space r.peakSpace, optCons qOpt r.transcript⟩
      | .branch _ _ _ => none

/-- Monotonicity of `runDetFuel` in `fuel`. -/
theorem runDetFuel_mono {M : BQMachine} {A : Oracle} {f₁ f₂ : Nat} {c : Cfg} {r : DetResult}
    (hf : f₁ ≤ f₂) (hr : runDetFuel M A f₁ c = some r) :
    runDetFuel M A f₂ c = some r := by
  induction f₁ generalizing f₂ c r with
  | zero => cases hr
  | succ f₁ ih =>
      cases f₂ with
      | zero => omega
      | succ f₂ =>
          cases hstep : M.step A c with
          | halt ans => simp only [runDetFuel, hstep] at hr ⊢; exact hr
          | branch c1 c2 dt => simp only [runDetFuel, hstep] at hr; cases hr
          | step1 c' dt qOpt =>
              simp only [runDetFuel, hstep] at hr ⊢; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
              rw [ih (Nat.le_of_succ_le_succ hf) hr']; rfl

/-- Uniqueness of completed deterministic runs regardless of fuel. -/
theorem runDetFuel_unique {M : BQMachine} {A : Oracle} {f₁ f₂ : Nat} {c : Cfg} {r₁ r₂ : DetResult}
    (h₁ : runDetFuel M A f₁ c = some r₁) (h₂ : runDetFuel M A f₂ c = some r₂) :
    r₁ = r₂ := by
  rcases le_total f₁ f₂ with h | h
  · have h₁' := runDetFuel_mono h h₁; rw [h₁'] at h₂; exact Option.some.inj h₂
  · have h₂' := runDetFuel_mono h h₂; rw [h₂'] at h₁; exact (Option.some.inj h₁).symm

/-- Resource bounds along any completed deterministic run:
`c.space ≤ peakSpace ≤ c.space + time`, `transcript.length ≤ time`, and every transcript entry
is sound and has length `≤ peakSpace`. -/
theorem runDetFuel_bounds {M : BQMachine} {A : Oracle} {fuel : Nat} {c : Cfg} {r : DetResult}
    (hr : runDetFuel M A fuel c = some r) :
    c.space ≤ r.peakSpace ∧
    r.peakSpace ≤ c.space + r.time ∧
    r.transcript.length ≤ r.time ∧
    (∀ p ∈ r.transcript, p.1.length ≤ r.peakSpace ∧ A p.1 = p.2) := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step A c with
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr
          exact ⟨le_rfl, Nat.le_succ _, Nat.zero_le _, by simp⟩
      | branch c1 c2 dt => simp only [runDetFuel, hstep] at hr; cases hr
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          obtain ⟨hc'le, hsp, htr, hsound⟩ := ih hr'; unfold BQMachine.step at hstep
          cases hi : M.code[c.pc]? with
          | none => rw [hi] at hstep; cases hstep
          | some i =>
              rw [hi] at hstep; obtain ⟨hdt, hsp1, hq⟩ := execInstr_step1_bounds hstep
              refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
              · dsimp; exact max_le (Nat.le_add_right _ _) (by omega)
              · dsimp; have hql := optCons_length_le qOpt r'.transcript; omega
              · intro p hp
                cases qOpt with
                | none => obtain ⟨hl, ha⟩ := hsound p hp; exact ⟨le_trans hl (le_max_right _ _), ha⟩
                | some q =>
                    simp only [optCons_some, List.mem_cons] at hp
                    rcases hp with rfl | hp
                    · obtain ⟨hl, ha⟩ := hq p rfl; exact ⟨le_trans hl (le_max_left _ _), ha⟩
                    · obtain ⟨hl, ha⟩ := hsound p hp; exact ⟨le_trans hl (le_max_right _ _), ha⟩

/-- Halting steps are oracle-independent. -/
theorem BQMachine.step_halt_oracle_congr {M : BQMachine} {A₁ A₂ : Oracle} {c : Cfg} {b : Bool}
    (h : M.step A₁ c = .halt b) : M.step A₂ c = .halt b := by
  unfold BQMachine.step at h ⊢
  cases hc : M.code[c.pc]? with
  | none => rw [hc] at h; exact h
  | some i =>
      rw [hc] at h; cases i <;> simp [execInstr] at h ⊢
      · split at h <;> cases h
      · split at h <;> cases h
      · exact h

/-- Oracle invariance for completed deterministic runs: any oracle agreeing with `A₁` on the
recorded transcript produces the exact same `DetResult`. -/
theorem runDetFuel_oracle_congr {M : BQMachine} {A₁ A₂ : Oracle} {fuel : Nat} {c : Cfg} {r : DetResult}
    (hr : runDetFuel M A₁ fuel c = some r)
    (hA : ∀ p ∈ r.transcript, A₂ p.1 = p.2) :
    runDetFuel M A₂ fuel c = some r := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step A₁ c with
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; have hstep2 := BQMachine.step_halt_oracle_congr (A₂ := A₂) hstep
          simp only [runDetFuel, hstep2]; exact hr
      | branch c1 c2 dt => simp only [runDetFuel, hstep] at hr; cases hr
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          have hstep2 : M.step A₂ c = .step1 c' dt qOpt := by
            refine BQMachine.step1_oracle_congr hstep ?_; intro p hp; exact hA p (by simp [hp])
          have hrec : runDetFuel M A₂ fuel c' = some r' := by
            refine ih hr' ?_; intro p hp; refine hA p ?_; cases qOpt <;> simp [hp]
          simp only [runDetFuel, hstep2, hrec, Option.map_some]

/-- Deterministic machine `M` halts on `x` with oracle `A` outputting `b` within time `T`. -/
def DetHaltsTime (M : BQMachine) (A : Oracle) (x : Word) (T : Nat) (b : Bool) : Prop := ∃ fuel : Nat, ∃ r : DetResult,
    runDetFuel M A fuel (M.initCfg x) = some r ∧
    r.ans = b ∧ r.time ≤ T

/-- Deterministic machine `M` halts on `x` with oracle `A` outputting `b` within space `S`
and query count `Q` (unrestricted time). -/
def DetHaltsSpaceQ (M : BQMachine) (A : Oracle) (x : Word) (S Q : Nat) (b : Bool) : Prop :=
  ∃ fuel : Nat, ∃ r : DetResult,
    runDetFuel M A fuel (M.initCfg x) = some r ∧
    r.ans = b ∧ r.peakSpace ≤ S ∧ r.transcript.length ≤ Q

/-- Deterministic machine `M` halts on `x` with oracle `A` outputting `b` within space `S`
(unrestricted time and query count). -/
def DetHaltsSpace (M : BQMachine) (A : Oracle) (x : Word) (S : Nat) (b : Bool) : Prop :=
  ∃ fuel : Nat, ∃ r : DetResult,
    runDetFuel M A fuel (M.initCfg x) = some r ∧
    r.ans = b ∧ r.peakSpace ≤ S

/-- Nondeterministic `n`-step computation path staying within space `S` and recording
its exact oracle query transcript `tr`. -/
inductive NondetSteps (M : BQMachine) (A : Oracle) (S : Nat) :
    Nat → Cfg → Cfg → List (Word × Bool) → Prop where
  | refl {c : Cfg} (hc : c.space ≤ S) : NondetSteps M A S 0 c c []
  | step1 {n : Nat} {c c' cEnd : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
      {tr : List (Word × Bool)}
      (hc : c.space ≤ S)
      (hstep : M.step A c = .step1 c' dt qOpt)
      (hrest : NondetSteps M A S n c' cEnd tr) :
      NondetSteps M A S (n + 1) c cEnd (optCons qOpt tr)
  | branchLeft {n : Nat} {c c1 c2 cEnd : Cfg} {dt : Nat} {tr : List (Word × Bool)}
      (hc : c.space ≤ S)
      (hstep : M.step A c = .branch c1 c2 dt)
      (hrest : NondetSteps M A S n c1 cEnd tr) :
      NondetSteps M A S (n + 1) c cEnd tr
  | branchRight {n : Nat} {c c1 c2 cEnd : Cfg} {dt : Nat} {tr : List (Word × Bool)}
      (hc : c.space ≤ S)
      (hstep : M.step A c = .branch c1 c2 dt)
      (hrest : NondetSteps M A S n c2 cEnd tr) :
      NondetSteps M A S (n + 1) c cEnd tr

/-- Transitivity of `NondetSteps`. -/
theorem NondetSteps.trans {M : BQMachine} {A : Oracle} {S n₁ n₂ : Nat} {c₁ c₂ c₃ : Cfg} {tr₁ tr₂ : List (Word × Bool)}
    (h₁ : NondetSteps M A S n₁ c₁ c₂ tr₁)
    (h₂ : NondetSteps M A S n₂ c₂ c₃ tr₂) :
    NondetSteps M A S (n₁ + n₂) c₁ c₃ (tr₁ ++ tr₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step1 hc hstep _ ih => rw [Nat.succ_add, optCons_append]; exact NondetSteps.step1 hc hstep (ih h₂)
  | branchLeft hc hstep _ ih => rw [Nat.succ_add]; exact NondetSteps.branchLeft hc hstep (ih h₂)
  | branchRight hc hstep _ ih => rw [Nat.succ_add]; exact NondetSteps.branchRight hc hstep (ih h₂)

/-- Monotonicity of `NondetSteps` in the space bound `S`. -/
theorem NondetSteps.mono_space {M : BQMachine} {A : Oracle} {S₁ S₂ n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (hS : S₁ ≤ S₂) (h : NondetSteps M A S₁ n c₁ c₂ tr) :
    NondetSteps M A S₂ n c₁ c₂ tr := by
  induction h with
  | refl hc => exact .refl (le_trans hc hS)
  | step1 hc hstep _ ih => exact .step1 (le_trans hc hS) hstep ih
  | branchLeft hc hstep _ ih => exact .branchLeft (le_trans hc hS) hstep ih
  | branchRight hc hstep _ ih => exact .branchRight (le_trans hc hS) hstep ih

/-- Endpoint space bound of `NondetSteps`. -/
theorem NondetSteps.end_space_le {M : BQMachine} {A : Oracle} {S n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M A S n c₁ c₂ tr) : c₂.space ≤ S := by
  induction h with
  | refl hc => exact hc
  | step1 _ _ _ ih => exact ih
  | branchLeft _ _ _ ih => exact ih
  | branchRight _ _ _ ih => exact ih

/-- Every entry in a `NondetSteps` transcript has query length `≤ S` and matches `A`. -/
theorem NondetSteps.transcript_sound {M : BQMachine} {A : Oracle} {S n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M A S n c₁ c₂ tr) :
    ∀ p ∈ tr, p.1.length ≤ S ∧ A p.1 = p.2 := by
  induction h with
  | refl _ => simp
  | @step1 n c c' cEnd dt qOpt tr hc hstep _ ih =>
      intro p hp
      cases qOpt with
      | none => exact ih p hp
      | some q =>
          simp only [optCons_some, List.mem_cons] at hp
          rcases hp with rfl | hp
          · unfold BQMachine.step at hstep
            cases hi : M.code[c.pc]? with
            | none => rw [hi] at hstep; cases hstep
            | some i =>
                rw [hi] at hstep; obtain ⟨_, _, hq⟩ := execInstr_step1_bounds hstep; obtain ⟨hl, ha⟩ := hq p rfl
                exact ⟨le_trans hl hc, ha⟩
          · exact ih p hp
  | branchLeft _ _ _ ih => exact ih
  | branchRight _ _ _ ih => exact ih

/-- Oracle invariance for `NondetSteps`: any oracle agreeing with `A₁` on `tr` preserves the path. -/
theorem NondetSteps.oracle_congr {M : BQMachine} {A₁ A₂ : Oracle} {S n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M A₁ S n c₁ c₂ tr)
    (hA : ∀ p ∈ tr, A₂ p.1 = p.2) :
    NondetSteps M A₂ S n c₁ c₂ tr := by
  induction h with
  | refl hc => exact .refl hc
  | @step1 n c c' cEnd dt qOpt tr hc hstep _ ih =>
      have hstep2 : M.step A₂ c = .step1 c' dt qOpt := by
        refine BQMachine.step1_oracle_congr hstep ?_; intro p hp; exact hA p (by simp [hp])
      refine .step1 hc hstep2 (ih ?_); intro p hp; refine hA p ?_; cases qOpt <;> simp [hp]
  | @branchLeft n c c1 c2 cEnd dt tr hc hstep _ ih =>
      have hstep2 : M.step A₂ c = .branch c1 c2 dt := by
        unfold BQMachine.step at hstep ⊢
        cases hi : M.code[c.pc]? with
        | none => rw [hi] at hstep; cases hstep
        | some i =>
            rw [hi] at hstep; cases i <;> simp [execInstr] at hstep ⊢
            · split at hstep <;> cases hstep
            · split at hstep <;> cases hstep
            · exact hstep
      exact .branchLeft hc hstep2 (ih hA)
  | @branchRight n c c1 c2 cEnd dt tr hc hstep _ ih =>
      have hstep2 : M.step A₂ c = .branch c1 c2 dt := by
        unfold BQMachine.step at hstep ⊢
        cases hi : M.code[c.pc]? with
        | none => rw [hi] at hstep; cases hstep
        | some i =>
            rw [hi] at hstep; cases i <;> simp [execInstr] at hstep ⊢
            · split at hstep <;> cases hstep
            · split at hstep <;> cases hstep
            · exact hstep
      exact .branchRight hc hstep2 (ih hA)

/-- Nondeterministic acceptance within space `S` and query budget `Q`. -/
def NondetAccepts (M : BQMachine) (A : Oracle) (x : Word) (S Q : Nat) : Prop :=
  ∃ n cEnd tr, NondetSteps M A S n (M.initCfg x) cEnd tr ∧ M.step A cEnd = .halt true ∧ tr.length ≤ Q

/-- Nondeterministic acceptance within space `S` (unrestricted query count). -/
def NondetAcceptsSpace (M : BQMachine) (A : Oracle) (x : Word) (S : Nat) : Prop :=
  ∃ n cEnd tr, NondetSteps M A S n (M.initCfg x) cEnd tr ∧ M.step A cEnd = .halt true

/-- Every completed deterministic run yields a `NondetSteps` path to its halting configuration. -/
theorem nondetSteps_of_runDetFuel {M : BQMachine} {A : Oracle} {fuel : Nat} {c : Cfg}
    {r : DetResult} (hr : runDetFuel M A fuel c = some r) :
    ∃ n cEnd, NondetSteps M A r.peakSpace n c cEnd r.transcript ∧
      M.step A cEnd = .halt r.ans := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step A c with
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr; exact ⟨0, c, .refl le_rfl, hstep⟩
      | branch c1 c2 dt => simp only [runDetFuel, hstep] at hr; cases hr
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          obtain ⟨n, cEnd, hpath, hhalt⟩ := ih hr'
          exact ⟨n + 1, cEnd, .step1 (le_max_left _ _) hstep (hpath.mono_space (le_max_right _ _)), hhalt⟩

/-- On a deterministic machine, any `NondetSteps` path from `c` has transcript length bounded by
the completed `runDetFuel` transcript length. -/
theorem det_nondetSteps_transcript_le {M : BQMachine} {A : Oracle} {S n fuel : Nat}
    {c cEnd : Cfg} {tr : List (Word × Bool)} {r : DetResult}
    (hDet : M.IsDet)
    (hpath : NondetSteps M A S n c cEnd tr)
    (hr : runDetFuel M A fuel c = some r) :
    tr.length ≤ r.transcript.length := by
  induction hpath generalizing fuel r with
  | refl _ => exact Nat.zero_le _
  | @step1 n c c' cEnd dt qOpt tr _ hstep _ ih =>
      cases fuel with
      | zero => cases hr
      | succ fuel =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          have hrec := ih hr'; cases qOpt <;> simp <;> omega
  | branchLeft _ hstep _ _ => exact absurd hstep (M.step_ne_branch_of_isDet hDet A _)
  | branchRight _ hstep _ _ => exact absurd hstep (M.step_ne_branch_of_isDet hDet A _)

/-- On a deterministic machine, any `NondetSteps` path to a halting state must agree with
`runDetFuel`. -/
theorem det_nondetSteps_unique {M : BQMachine} {A : Oracle} {S n fuel : Nat}
    {c cEnd : Cfg} {tr : List (Word × Bool)} {b : Bool} {r : DetResult}
    (hDet : M.IsDet)
    (hpath : NondetSteps M A S n c cEnd tr)
    (hhalt : M.step A cEnd = .halt b)
    (hr : runDetFuel M A fuel c = some r) :
    b = r.ans := by
  induction hpath generalizing fuel r with
  | refl _ =>
      cases fuel with
      | zero => cases hr
      | succ fuel => simp only [runDetFuel, hhalt, Option.some.injEq] at hr; subst hr; rfl
  | @step1 n c c' cEnd dt qOpt tr _ hstep _ ih =>
      cases fuel with
      | zero => cases hr
      | succ fuel =>
          simp only [runDetFuel, hstep, Option.map_eq_some_iff] at hr; obtain ⟨r', hr', rfl⟩ := hr; dsimp only
          exact ih hhalt hr'
  | branchLeft _ hstep _ _ => exact absurd hstep (M.step_ne_branch_of_isDet hDet A _)
  | branchRight _ hstep _ _ => exact absurd hstep (M.step_ne_branch_of_isDet hDet A _)

/-- On a deterministic machine halting with `b` in space `≤ S` and queries `≤ Q`,
`NondetAccepts M A x S Q` holds iff `b = true`. -/
theorem detHaltsSpaceQ_iff_nondetAccepts {M : BQMachine} {A : Oracle} {x : Word} {S Q : Nat}
    {b : Bool} (hDet : M.IsDet) (h : DetHaltsSpaceQ M A x S Q b) :
    NondetAccepts M A x S Q ↔ b = true := by
  obtain ⟨fuel, r, hr, rfl, hsp, hq⟩ := h; constructor
  · intro ⟨n, cEnd, tr, hpath, hhalt, _⟩; exact (det_nondetSteps_unique hDet hpath hhalt hr).symm
  · intro hb; obtain ⟨n, cEnd, hpath, hhalt⟩ := nondetSteps_of_runDetFuel hr; rw [hb] at hhalt
    exact ⟨n, cEnd, r.transcript, hpath.mono_space hsp, hhalt, hq⟩

/-- On a deterministic machine halting with `b` in space `≤ S`, `NondetAcceptsSpace M A x S`
holds iff `b = true`. -/
theorem detHaltsSpace_iff_nondetAcceptsSpace {M : BQMachine} {A : Oracle} {x : Word} {S : Nat}
    {b : Bool} (hDet : M.IsDet) (h : DetHaltsSpace M A x S b) :
    NondetAcceptsSpace M A x S ↔ b = true := by
  obtain ⟨fuel, r, hr, rfl, hsp⟩ := h; constructor
  · intro ⟨n, cEnd, tr, hpath, hhalt⟩; exact (det_nondetSteps_unique hDet hpath hhalt hr).symm
  · intro hb; obtain ⟨n, cEnd, hpath, hhalt⟩ := nondetSteps_of_runDetFuel hr; rw [hb] at hhalt
    exact ⟨n, cEnd, r.transcript, hpath.mono_space hsp, hhalt⟩

/-! ## Section 4: Structured Combinator Compiler (`SProg` → `List Instr`) -/

/-- Relocate a single instruction by shifting register indices `+ regOff` and jump targets
`+ pcOff`. -/
def relocInstr (regOff pcOff : Nat) : Instr → Instr
  | .push r b => .push (r + regOff) b
  | .pop s d => .pop (s + regOff) (d + regOff)
  | .drop r => .drop (r + regOff)
  | .clear r => .clear (r + regOff)
  | .copy s d => .copy (s + regOff) (d + regOff)
  | .eq r1 r2 d => .eq (r1 + regOff) (r2 + regOff) (d + regOff)
  | .pair r1 r2 d => .pair (r1 + regOff) (r2 + regOff) (d + regOff)
  | .unpair s d1 d2 ok => .unpair (s + regOff) (d1 + regOff) (d2 + regOff) (ok + regOff)
  | .incFixed r ovf => .incFixed (r + regOff) (ovf + regOff)
  | .jz r t => .jz (r + regOff) (t + pcOff)
  | .jtrue r t => .jtrue (r + regOff) (t + pcOff)
  | .jmp t => .jmp (t + pcOff)
  | .query q t => .query (q + regOff) (t + pcOff)
  | .nondet t => .nondet (t + pcOff)
  | .halt b => .halt b

/-- Relocate a subroutine instruction, redirecting `halt true` to `onTrue` and `halt false`
to `onFalse`. -/
def relocSubInstr (regOff pcOff onTrue onFalse : Nat) : Instr → Instr
  | .halt true => .jmp onTrue
  | .halt false => .jmp onFalse
  | i => relocInstr regOff pcOff i

/-- Emit instructions clearing registers `baseReg, baseReg + 1, ..., baseReg + k - 1`. -/
def clearRangeCode (baseReg : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => .clear (baseReg + k) :: clearRangeCode baseReg k

/-- Length of `clearRangeCode baseReg k` is `k`. -/
@[simp] theorem clearRangeCode_length (baseReg k : Nat) :
    (clearRangeCode baseReg k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [clearRangeCode, ih]

/-- Structured combinator AST compiling cleanly into contiguous `List Instr` blocks. -/
inductive SProg where
  -- No-op block.
  | skip
  -- Single primitive instruction.
  | instr (i : Instr)
  -- Sequential composition `p1; p2`.
  | seq (p1 p2 : SProg)
  -- Branch on `getReg regs r == []`.
  | ifEmpty (r : Nat) (pEmpty pNonEmpty : SProg)
  -- Branch on `getReg regs r` starting with `true`.
  | ifHead (r : Nat) (pTrue pFalse : SProg)
  -- Loop `body` while `getReg regs r ≠ []`.
  | whileNonEmpty (r : Nat) (body : SProg)
  -- Loop `body` while `getReg regs r` starts with `true`.
  | whileTrue (r : Nat) (body : SProg)
  -- Query oracle on `qReg` and branch to `pTrue` or `pFalse`.
  | queryBranch (qReg : Nat) (pTrue pFalse : SProg)
  -- Nondeterministic choice between `p1` and `p2`.
  | nondetBranch (p1 p2 : SProg)
  -- Inline call to deterministic `sub` using isolated frame `[baseReg, baseReg + sub.numRegs)`,
  -- passing `argReg` into callee register `0`, returning `[ans]` into `retReg`, and clearing
  -- callee registers on exit.
  | subCall (sub : BQMachine) (baseReg argReg retReg : Nat)

/-- Compile a structured program `p` placed starting at instruction offset `off`. -/
def compile (off : Nat) : SProg → List Instr
  | .skip => []
  | .instr i => [i]
  | .seq p1 p2 =>
      let c1 := compile off p1
      c1 ++ compile (off + c1.length) p2
  | .ifEmpty r pE pNE =>
      let cNE := compile (off + 1) pNE; let eOff := off + 1 + cNE.length + 1; let cE := compile eOff pE
      let endOff := eOff + cE.length
      [.jz r eOff] ++ cNE ++ [.jmp endOff] ++ cE
  | .ifHead r pT pF =>
      let cF := compile (off + 1) pF; let tOff := off + 1 + cF.length + 1; let cT := compile tOff pT
      let endOff := tOff + cT.length
      [.jtrue r tOff] ++ cF ++ [.jmp endOff] ++ cT
  | .whileNonEmpty r body =>
      let cB := compile (off + 1) body; let endOff := off + 1 + cB.length + 1
      [.jz r endOff] ++ cB ++ [.jmp off]
  | .whileTrue r body =>
      let cB := compile (off + 2) body; let endOff := off + 2 + cB.length + 1
      [.jtrue r (off + 2), .jmp endOff] ++ cB ++ [.jmp off]
  | .queryBranch qReg pT pF =>
      let cF := compile (off + 1) pF; let tOff := off + 1 + cF.length + 1; let cT := compile tOff pT
      let endOff := tOff + cT.length
      [.query qReg tOff] ++ cF ++ [.jmp endOff] ++ cT
  | .nondetBranch p1 p2 =>
      let c1 := compile (off + 1) p1; let off2 := off + 1 + c1.length + 1; let c2 := compile off2 p2
      let endOff := off2 + c2.length
      [.nondet off2] ++ c1 ++ [.jmp endOff] ++ c2
  | .subCall sub baseReg argReg retReg =>
      let preClear := clearRangeCode baseReg sub.numRegs; let prologue := preClear ++ [.copy argReg baseReg]
      let bodyStart := off + prologue.length; let onTrue := bodyStart + sub.code.length + 1
      let postClear := clearRangeCode baseReg sub.numRegs
      let trueBlk := postClear ++ [.clear retReg, .push retReg true]; let onFalse := onTrue + trueBlk.length + 1
      let falseBlk := postClear ++ [.clear retReg, .push retReg false]; let exitOff := onFalse + falseBlk.length
      let body := sub.code.map (relocSubInstr baseReg bodyStart onTrue onFalse)
      prologue ++ body ++ [.jmp onFalse] ++ trueBlk ++ [.jmp exitOff] ++ falseBlk

/-- Predicate checking that an `SProg` uses no `nondet` instructions. -/
def SProg.IsDet : SProg → Prop
  | .skip => True
  | .instr i => i.isNondet = false
  | .seq p1 p2 => p1.IsDet ∧ p2.IsDet
  | .ifEmpty _ pE pNE => pE.IsDet ∧ pNE.IsDet
  | .ifHead _ pT pF => pT.IsDet ∧ pF.IsDet
  | .whileNonEmpty _ b => b.IsDet
  | .whileTrue _ b => b.IsDet
  | .queryBranch _ pT pF => pT.IsDet ∧ pF.IsDet
  | .nondetBranch _ _ => False
  | .subCall sub _ _ _ => sub.IsDet

/-- Predicate checking that every register index in `p` is below `R` and every `instr` has no
raw jump targets (structured control handles all jumps). -/
def SProg.WellScoped (R : Nat) : SProg → Prop
  | .skip => True
  | .instr i => i.regsBelow R ∧ i.jumpsLe 0
  | .seq p1 p2 => p1.WellScoped R ∧ p2.WellScoped R
  | .ifEmpty r pE pNE => r < R ∧ pE.WellScoped R ∧ pNE.WellScoped R
  | .ifHead r pT pF => r < R ∧ pT.WellScoped R ∧ pF.WellScoped R
  | .whileNonEmpty r b => r < R ∧ b.WellScoped R
  | .whileTrue r b => r < R ∧ b.WellScoped R
  | .queryBranch qReg pT pF => qReg < R ∧ pT.WellScoped R ∧ pF.WellScoped R
  | .nondetBranch p1 p2 => p1.WellScoped R ∧ p2.WellScoped R
  | .subCall sub baseReg argReg retReg => sub.WellFormed ∧ baseReg + sub.numRegs ≤ R ∧ argReg < R ∧ retReg < R

/-- `clearRangeCode` contains no `nondet` instructions. -/
theorem clearRangeCode_isDet (baseReg k : Nat) : ∀ i ∈ clearRangeCode baseReg k, i.isNondet = false := by
  induction k with
  | zero => simp [clearRangeCode]
  | succ k ih =>
      intro i hi; simp only [clearRangeCode, List.mem_cons] at hi
      rcases hi with rfl | hi
      · rfl
      · exact ih i hi

/-- `clearRangeCode` only references registers `< R` when `baseReg + k ≤ R`. -/
theorem clearRangeCode_regsBelow {R baseReg k : Nat} (h : baseReg + k ≤ R) :
    ∀ i ∈ clearRangeCode baseReg k, i.regsBelow R := by
  induction k with
  | zero => simp [clearRangeCode]
  | succ k ih =>
      intro i hi; simp only [clearRangeCode, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [Instr.regsBelow]; omega
      · exact ih (by omega) i hi

/-- `clearRangeCode` has no jumps. -/
theorem clearRangeCode_jumpsLe (L baseReg k : Nat) : ∀ i ∈ clearRangeCode baseReg k, i.jumpsLe L := by
  induction k with
  | zero => simp [clearRangeCode]
  | succ k ih =>
      intro i hi; simp only [clearRangeCode, List.mem_cons] at hi
      rcases hi with rfl | hi
      · trivial
      · exact ih i hi

/-- `relocSubInstr` preserves non-nondeterminism. -/
theorem relocSubInstr_isNondet (regOff pcOff onT onF : Nat) (i : Instr) (hi : i.isNondet = false) :
    (relocSubInstr regOff pcOff onT onF i).isNondet = false := by
  cases i <;> simp [Instr.isNondet, relocSubInstr, relocInstr] at hi ⊢
  rename_i b; cases b <;> rfl

/-- `relocSubInstr` preserves `regsBelow` with shifted bound. -/
theorem relocSubInstr_regsBelow {R regOff pcOff onT onF : Nat} {i : Instr} (hi : i.regsBelow R) :
    (relocSubInstr regOff pcOff onT onF i).regsBelow (R + regOff) := by
  cases i <;> simp [Instr.regsBelow, relocSubInstr, relocInstr] at hi ⊢ <;> try omega
  rename_i b; cases b <;> trivial

/-- `relocSubInstr` preserves `jumpsLe` when `onT, onF ≤ L_out` and `L_sub + pcOff ≤ L_out`. -/
theorem relocSubInstr_jumpsLe {L_sub L_out regOff pcOff onT onF : Nat} {i : Instr}
    (hi : i.jumpsLe L_sub) (h1 : L_sub + pcOff ≤ L_out) (h2 : onT ≤ L_out) (h3 : onF ≤ L_out) :
    (relocSubInstr regOff pcOff onT onF i).jumpsLe L_out := by
  cases i <;> simp [Instr.jumpsLe, relocSubInstr, relocInstr] at hi ⊢ <;> try omega
  rename_i b; cases b <;> simp [Instr.jumpsLe] <;> omega

/-- Compiling a deterministic `SProg` yields a deterministic instruction list. -/
theorem compile_isDet (off : Nat) (p : SProg) (hp : p.IsDet) : ∀ i ∈ compile off p, i.isNondet = false := by
  induction p generalizing off with
  | skip => simp [compile]
  | instr i => intro j hj; simp only [compile, List.mem_singleton] at hj; subst hj; exact hp
  | seq p1 p2 ih1 ih2 =>
      intro j hj; simp only [compile, List.mem_append] at hj
      rcases hj with hj | hj
      · exact ih1 off hp.1 j hj
      · exact ih2 _ hp.2 j hj
  | ifEmpty r pE pNE ihE ihNE =>
      intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
      rcases hj with ((rfl | hj) | rfl) | hj
      · rfl
      · exact ihNE _ hp.2 j hj
      · rfl
      · exact ihE _ hp.1 j hj
  | ifHead r pT pF ihT ihF =>
      intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
      rcases hj with ((rfl | hj) | rfl) | hj
      · rfl
      · exact ihF _ hp.2 j hj
      · rfl
      · exact ihT _ hp.1 j hj
  | whileNonEmpty r body ihB =>
      intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
      rcases hj with (rfl | hj) | rfl
      · rfl
      · exact ihB _ hp j hj
      · rfl
  | whileTrue r body ihB =>
      intro j hj; simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with ((rfl | rfl) | hj) | rfl
      · rfl
      · rfl
      · exact ihB _ hp j hj
      · rfl
  | queryBranch qReg pT pF ihT ihF =>
      intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
      rcases hj with ((rfl | hj) | rfl) | hj
      · rfl
      · exact ihF _ hp.2 j hj
      · rfl
      · exact ihT _ hp.1 j hj
  | nondetBranch _ _ => exact False.elim hp
  | subCall sub baseReg argReg retReg =>
      intro j hj; simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hj
      rcases hj with
        (((((hj | rfl) | ⟨i, hi, rfl⟩) | rfl) | (hj | rfl | rfl)) | rfl) | (hj | rfl | rfl)
      · exact clearRangeCode_isDet baseReg sub.numRegs j hj
      · rfl
      · exact relocSubInstr_isNondet _ _ _ _ i (hp i hi)
      · rfl
      · exact clearRangeCode_isDet baseReg sub.numRegs j hj
      · rfl
      · rfl
      · rfl
      · exact clearRangeCode_isDet baseReg sub.numRegs j hj
      · rfl
      · rfl

/-- Compiling a `WellScoped R` `SProg` yields instructions with `regsBelow R` and
`jumpsLe (off + (compile off p).length)`. -/
theorem compile_wellScoped (R off : Nat) (p : SProg) (hp : p.WellScoped R) : (∀ i ∈ compile off p, i.regsBelow R) ∧
    (∀ i ∈ compile off p, i.jumpsLe (off + (compile off p).length)) := by
  induction p generalizing off with
  | skip => simp [compile]
  | instr i =>
      refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_singleton] at hj; subst hj; exact hp.1
      · intro j hj; simp only [compile, List.mem_singleton] at hj; subst hj
        exact Instr.jumpsLe_mono (Nat.zero_le _) hp.2
  | seq p1 p2 ih1 ih2 =>
      obtain ⟨hr1, hj1⟩ := ih1 off hp.1; obtain ⟨hr2, hj2⟩ := ih2 (off + (compile off p1).length) hp.2
      refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append] at hj
        rcases hj with hj | hj
        · exact hr1 j hj
        · exact hr2 j hj
      · intro j hj; simp only [compile, List.mem_append, List.length_append] at hj ⊢
        rcases hj with hj | hj
        · exact Instr.jumpsLe_mono (by omega) (hj1 j hj)
        · exact Instr.jumpsLe_mono (by omega) (hj2 j hj)
  | ifEmpty r pE pNE ihE ihNE =>
      obtain ⟨hr, hE, hNE⟩ := hp; obtain ⟨hrNE, hjNE⟩ := ihNE (off + 1) hNE
      obtain ⟨hrE, hjE⟩ := ihE (off + 1 + (compile (off + 1) pNE).length + 1) hE; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
        rcases hj with ((rfl | hj) | rfl) | hj
        · exact hr
        · exact hrNE j hj
        · trivial
        · exact hrE j hj
      · intro j hj
        simp only [compile, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hj ⊢
        rcases hj with ((rfl | hj) | rfl) | hj
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjNE j hj)
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjE j hj)
  | ifHead r pT pF ihT ihF =>
      obtain ⟨hr, hT, hF⟩ := hp; obtain ⟨hrF, hjF⟩ := ihF (off + 1) hF
      obtain ⟨hrT, hjT⟩ := ihT (off + 1 + (compile (off + 1) pF).length + 1) hT; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
        rcases hj with ((rfl | hj) | rfl) | hj
        · exact hr
        · exact hrF j hj
        · trivial
        · exact hrT j hj
      · intro j hj
        simp only [compile, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hj ⊢
        rcases hj with ((rfl | hj) | rfl) | hj
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjF j hj)
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjT j hj)
  | whileNonEmpty r body ihB =>
      obtain ⟨hr, hB⟩ := hp; obtain ⟨hrB, hjB⟩ := ihB (off + 1) hB; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
        rcases hj with (rfl | hj) | rfl
        · exact hr
        · exact hrB j hj
        · trivial
      · intro j hj
        simp only [compile, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hj ⊢
        rcases hj with (rfl | hj) | rfl
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjB j hj)
        · simp [Instr.jumpsLe]
  | whileTrue r body ihB =>
      obtain ⟨hr, hB⟩ := hp; obtain ⟨hrB, hjB⟩ := ihB (off + 2) hB; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with ((rfl | rfl) | hj) | rfl
        · exact hr
        · trivial
        · exact hrB j hj
        · trivial
      · intro j hj
        simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.length_append, List.length_cons, List.length_nil] at hj ⊢
        rcases hj with ((rfl | rfl) | hj) | rfl
        · simp [Instr.jumpsLe]; omega
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjB j hj)
        · simp [Instr.jumpsLe]
  | queryBranch qReg pT pF ihT ihF =>
      obtain ⟨hr, hT, hF⟩ := hp; obtain ⟨hrF, hjF⟩ := ihF (off + 1) hF
      obtain ⟨hrT, hjT⟩ := ihT (off + 1 + (compile (off + 1) pF).length + 1) hT; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
        rcases hj with ((rfl | hj) | rfl) | hj
        · exact hr
        · exact hrF j hj
        · trivial
        · exact hrT j hj
      · intro j hj
        simp only [compile, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hj ⊢
        rcases hj with ((rfl | hj) | rfl) | hj
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjF j hj)
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hjT j hj)
  | nondetBranch p1 p2 ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hp; obtain ⟨hr1, hj1⟩ := ih1 (off + 1) h1
      obtain ⟨hr2, hj2⟩ := ih2 (off + 1 + (compile (off + 1) p1).length + 1) h2; refine ⟨?_, ?_⟩
      · intro j hj; simp only [compile, List.mem_append, List.mem_singleton] at hj
        rcases hj with ((rfl | hj) | rfl) | hj
        · trivial
        · exact hr1 j hj
        · trivial
        · exact hr2 j hj
      · intro j hj
        simp only [compile, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hj ⊢
        rcases hj with ((rfl | hj) | rfl) | hj
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hj1 j hj)
        · simp [Instr.jumpsLe]; omega
        · exact Instr.jumpsLe_mono (by omega) (hj2 j hj)
  | subCall sub baseReg argReg retReg =>
      obtain ⟨⟨hsub1, hsubR, hsubJ⟩, hfit, harg, hret⟩ := hp; refine ⟨?_, ?_⟩
      · intro j hj
        simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hj
        rcases hj with
          (((((hj | rfl) | ⟨i, hi, rfl⟩) | rfl) | (hj | rfl | rfl)) | rfl) | (hj | rfl | rfl)
        · exact clearRangeCode_regsBelow hfit j hj
        · simp [Instr.regsBelow]; omega
        · exact Instr.regsBelow_mono (by omega) (relocSubInstr_regsBelow (hsubR i hi))
        · trivial
        · exact clearRangeCode_regsBelow hfit j hj
        · exact hret
        · exact hret
        · trivial
        · exact clearRangeCode_regsBelow hfit j hj
        · exact hret
        · exact hret
      · intro j hj
        simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.length_append, List.length_cons, List.length_nil, List.length_map,
          clearRangeCode_length] at hj ⊢
        rcases hj with
          (((((hj | rfl) | ⟨i, hi, rfl⟩) | rfl) | (hj | rfl | rfl)) | rfl) | (hj | rfl | rfl)
        · exact clearRangeCode_jumpsLe _ baseReg sub.numRegs j hj
        · trivial
        · exact relocSubInstr_jumpsLe (hsubJ i hi) (by omega) (by omega) (by omega)
        · simp [Instr.jumpsLe]; omega
        · exact clearRangeCode_jumpsLe _ baseReg sub.numRegs j hj
        · trivial
        · trivial
        · simp [Instr.jumpsLe]; omega
        · exact clearRangeCode_jumpsLe _ baseReg sub.numRegs j hj
        · trivial
        · trivial

/-- Package an `SProg` into a full `BQMachine` with `numRegs` registers. -/
def compileMachine (numRegs : Nat) (p : SProg) : BQMachine := ⟨numRegs, compile 0 p⟩

/-- `compileMachine` preserves determinism. -/
theorem compileMachine_isDet (numRegs : Nat) (p : SProg) (hp : p.IsDet) : (compileMachine numRegs p).IsDet :=
  compile_isDet 0 p hp

/-- `compileMachine` produces a `WellFormed` machine when `1 ≤ numRegs` and `p.WellScoped numRegs`. -/
theorem compileMachine_wellFormed {numRegs : Nat} (h1 : 1 ≤ numRegs) {p : SProg} (hp : p.WellScoped numRegs) :
    (compileMachine numRegs p).WellFormed := by
  obtain ⟨hr, hj⟩ := compile_wellScoped numRegs 0 p hp; refine ⟨h1, hr, ?_⟩; simpa [compileMachine] using hj

/-! ### Compositional Block Execution Lemmas (`DetReach`) -/

/-- Deterministic multi-step execution from `c₁` to `c₂` with exact time `t`, peak space `s`,
and query transcript `tr` (not crossing a halting step). -/
inductive DetReach (M : BQMachine) (A : Oracle) :
    Cfg → Cfg → Nat → Nat → List (Word × Bool) → Prop where
  | refl (c : Cfg) : DetReach M A c c 0 c.space []
  | step {c c' cEnd : Cfg} {dt t s : Nat} {qOpt : Option (Word × Bool)}
      {tr : List (Word × Bool)}
      (hstep : M.step A c = .step1 c' dt qOpt)
      (hrest : DetReach M A c' cEnd t s tr) :
      DetReach M A c cEnd (dt + t) (max c.space s) (optCons qOpt tr)

/-- Transitivity of `DetReach`. -/
theorem DetReach.trans {M : BQMachine} {A : Oracle} {c₁ c₂ c₃ : Cfg}
    {t₁ t₂ s₁ s₂ : Nat} {tr₁ tr₂ : List (Word × Bool)}
    (h₁ : DetReach M A c₁ c₂ t₁ s₁ tr₁)
    (h₂ : DetReach M A c₂ c₃ t₂ s₂ tr₂) :
    DetReach M A c₁ c₃ (t₁ + t₂) (max s₁ s₂) (tr₁ ++ tr₂) := by
  induction h₁ with
  | refl c =>
      have hc : c.space ≤ s₂ := by
        cases h₂ with
        | refl _ => exact le_rfl
        | step _ _ => exact le_max_left _ _
      simpa [Nat.max_eq_right hc] using h₂
  | step hstep _ ih => rw [Nat.add_assoc, max_assoc, optCons_append]; exact DetReach.step hstep (ih h₂)

/-- Lift any `DetReach` directly into a `NondetSteps` path with space bound `s`. -/
theorem DetReach.toNondetSteps {M : BQMachine} {A : Oracle} {c₁ c₂ : Cfg}
    {t s : Nat} {tr : List (Word × Bool)} (h : DetReach M A c₁ c₂ t s tr) :
    ∃ n, NondetSteps M A s n c₁ c₂ tr := by
  induction h with
  | refl c => exact ⟨0, .refl le_rfl⟩
  | step hstep _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step1 (le_max_left _ _) hstep (hn.mono_space (le_max_right _ _))⟩

/-- Convert a `DetReach` ending at a halting state into a completed `runDetFuel` call. -/
theorem runDetFuel_of_detReach_halt {M : BQMachine} {A : Oracle} {c cEnd : Cfg}
    {t s : Nat} {tr : List (Word × Bool)} {b : Bool}
    (h : DetReach M A c cEnd t s tr) (hhalt : M.step A cEnd = .halt b) :
    ∃ fuel, runDetFuel M A fuel c = some ⟨b, t + 1, s, tr⟩ := by
  induction h with
  | refl c => exact ⟨1, by simp [runDetFuel, hhalt]⟩
  | step hstep _ ih =>
      obtain ⟨fuel, hf⟩ := ih hhalt; refine ⟨fuel + 1, ?_⟩
      simp only [runDetFuel, hstep, hf, Option.map_some, Nat.add_assoc]

/-- Extract `DetReach` from a completed `runDetFuel` call. -/
theorem detReach_of_runDetFuel {M : BQMachine} {A : Oracle} {fuel : Nat} {c : Cfg}
    {r : DetResult} (hr : runDetFuel M A fuel c = some r) :
    ∃ cEnd, DetReach M A c cEnd (r.time - 1) r.peakSpace r.transcript ∧
      M.step A cEnd = .halt r.ans ∧ 1 ≤ r.time := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step A c with
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr; exact ⟨c, .refl c, hstep, le_rfl⟩
      | branch _ _ _ => simp only [runDetFuel, hstep] at hr; cases hr
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          obtain ⟨cEnd, hreach, hhalt, ht1⟩ := ih hr'
          have hsub : dt + r'.time - 1 = dt + (r'.time - 1) := by omega
          refine ⟨cEnd, ?_, hhalt, by dsimp; omega⟩; dsimp; rw [hsub]; exact .step hstep hreach

/-- Single-step lemma when `M.code[c.pc]? = some i`. -/
theorem DetReach.single {M : BQMachine} {A : Oracle} {c c' : Cfg} {i : Instr} {dt : Nat} {qOpt : Option (Word × Bool)}
    (hcode : M.code[c.pc]? = some i)
    (hexec : execInstr i A c = .step1 c' dt qOpt) :
    DetReach M A c c' dt (max c.space c'.space) (optCons qOpt []) := by
  have hstep : M.step A c = .step1 c' dt qOpt := by simp [BQMachine.step, hcode, hexec]
  have h := DetReach.step hstep (.refl c'); simpa using h

/-- Predicate asserting that block `blk` is embedded at slice `[off, off + blk.length)` of `code`. -/
def SliceAt (code blk : List Instr) (off : Nat) : Prop :=
  ∀ j : Nat, (hj : j < blk.length) → code[off + j]? = some blk[j]

/-- Slice embedding for the whole code starting at `0`. -/
theorem sliceAt_self (code : List Instr) : SliceAt code code 0 := by intro j hj; simp [hj]

/-- Left sub-slice of an appended block. -/
theorem SliceAt.left {code a b : List Instr} {off : Nat} (h : SliceAt code (a ++ b) off) : SliceAt code a off := by
  intro j hj; have h1 := h j (by simp; omega); simpa [List.getElem_append_left hj] using h1

/-- Right sub-slice of an appended block. -/
theorem SliceAt.right {code a b : List Instr} {off : Nat}
    (h : SliceAt code (a ++ b) off) : SliceAt code b (off + a.length) := by
  intro j hj; have h1 := h (a.length + j) (by simp; omega); rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right a.length j)] using h1

/-- Look up the instruction at index `j < blk.length` inside a slice. -/
theorem SliceAt.getElem? {code blk : List Instr} {off j : Nat} (h : SliceAt code blk off) (hj : j < blk.length) :
    code[off + j]? = some blk[j] :=
  h j hj

/-- Look up index `0` of a singleton slice `[i]`. -/
theorem SliceAt.single {code : List Instr} {i : Instr} {off : Nat}
    (h : SliceAt code [i] off) : code[off]? = some i := by
  have h1 := h 0 (by simp); simpa using h1

/-- Execution of `clearRangeCode baseReg k` clears registers `baseReg .. baseReg + k - 1`,
preserving all other registers, in `k` steps with no space increase and zero queries. -/
theorem detReach_clearRangeCode {M : BQMachine} {A : Oracle} {off baseReg k : Nat}
    (hslice : SliceAt M.code (clearRangeCode baseReg k) off) (regs : List Word) :
    ∃ regs', regs'.length = regs.length ∧
      (∀ r, r < baseReg ∨ baseReg + k ≤ r → getReg regs' r = getReg regs r) ∧
      (∀ r, baseReg ≤ r → r < baseReg + k → getReg regs' r = []) ∧
      regsSpace regs' ≤ regsSpace regs ∧
      DetReach M A ⟨off, regs⟩ ⟨off + k, regs'⟩ k (regsSpace regs) [] := by
  induction k generalizing off regs with
  | zero =>
      exact ⟨regs, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, le_rfl,
        by simpa [Cfg.space] using DetReach.refl ⟨off, regs⟩⟩
  | succ k ih =>
      simp only [clearRangeCode] at hslice
      have hhead : M.code[off]? = some (.clear (baseReg + k)) := by
        have h0 := hslice.getElem? (j := 0) (by simp); simpa using h0
      have htail : SliceAt M.code (clearRangeCode baseReg k) (off + 1) := by
        intro j hj
        have hj' : j + 1 < (Instr.clear (baseReg + k) :: clearRangeCode baseReg k).length := by
          simp only [List.length_cons]; omega
        have h1 := hslice (j + 1) hj'; rw [show off + (j + 1) = (off + 1) + j by omega] at h1; simpa using h1
      let regs1 := setReg regs (baseReg + k) []
      have hsp1 : regsSpace regs1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs (baseReg + k) [] (by simp)
      have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs1⟩ 1 (regsSpace regs) [] := by
        have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hhead rfl
        simpa [Cfg.space, regs1, Nat.max_eq_left hsp1] using hs
      obtain ⟨regs', hlen', hpres', hclr', hsp', hreach'⟩ := ih htail regs1
      refine ⟨regs', by rw [hlen']; simp [regs1], ?_, ?_, le_trans hsp' hsp1, ?_⟩
      · intro r hr; rw [hpres' r (by omega), getReg_setReg_ne (by omega)]
      · intro r h1 h2
        by_cases heq : r = baseReg + k
        · subst heq; rw [hpres' (baseReg + k) (Or.inr le_rfl)]
          by_cases hlt : baseReg + k < regs.length
          · exact getReg_setReg_self hlt []
          · have hge : regs1.length ≤ baseReg + k := by simp [regs1]; omega
            simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        · exact hclr' r h1 (by omega)
      · have ht := hstep1.trans hreach'
        rw [show 1 + k = k + 1 by omega, show off + 1 + k = off + (k + 1) by omega, Nat.max_eq_left hsp1] at ht
        exact ht

/-- Splice a callee register bank `calleeRegs` into caller bank `regs` starting at `baseReg`. -/
def spliceRegs (regs calleeRegs : List Word) (baseReg : Nat) : List Word :=
  regs.take baseReg ++ calleeRegs ++ regs.drop (baseReg + calleeRegs.length)

/-- Length of `spliceRegs` when `baseReg + calleeRegs.length ≤ regs.length`. -/
theorem spliceRegs_length {regs calleeRegs : List Word} {baseReg : Nat}
    (h : baseReg + calleeRegs.length ≤ regs.length) :
    (spliceRegs regs calleeRegs baseReg).length = regs.length := by
  simp only [spliceRegs, List.length_append, List.length_take, List.length_drop]; omega

/-- Reading a register `< baseReg` from `spliceRegs` reads `regs`. -/
theorem getReg_spliceRegs_lt {regs calleeRegs : List Word} {baseReg r : Nat}
    (h : baseReg + calleeRegs.length ≤ regs.length) (hr : r < baseReg) :
    getReg (spliceRegs regs calleeRegs baseReg) r = getReg regs r := by
  have hr' : r < (regs.take baseReg).length := by simp; omega
  simp only [getReg, spliceRegs, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hr', List.getElem?_take_of_lt hr]

/-- Reading a register `baseReg + j` (`j < calleeRegs.length`) from `spliceRegs` reads `calleeRegs[j]`. -/
theorem getReg_spliceRegs_mid {regs calleeRegs : List Word} {baseReg j : Nat}
    (h : baseReg + calleeRegs.length ≤ regs.length) (hj : j < calleeRegs.length) :
    getReg (spliceRegs regs calleeRegs baseReg) (baseReg + j) = getReg calleeRegs j := by
  have htake : (regs.take baseReg).length = baseReg := by simp; omega
  simp only [getReg, spliceRegs, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), htake, Nat.add_sub_cancel_left, List.getElem?_append_left hj]

/-- Reading a register `≥ baseReg + calleeRegs.length` from `spliceRegs` reads `regs`. -/
theorem getReg_spliceRegs_ge {regs calleeRegs : List Word} {baseReg r : Nat}
    (h : baseReg + calleeRegs.length ≤ regs.length) (hr : baseReg + calleeRegs.length ≤ r) :
    getReg (spliceRegs regs calleeRegs baseReg) r = getReg regs r := by
  have htake : (regs.take baseReg).length = baseReg := by simp; omega
  simp only [getReg, spliceRegs, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, htake, List.getElem?_drop]
  have heq : baseReg + calleeRegs.length + (r - (baseReg + calleeRegs.length)) = r := by omega
  rw [heq]

/-- Updating a callee register inside `spliceRegs` commutes with `setReg`. -/
theorem setReg_spliceRegs_mid {regs calleeRegs : List Word} {baseReg j : Nat}
    (h : baseReg + calleeRegs.length ≤ regs.length) (hj : j < calleeRegs.length) (w : Word) :
    setReg (spliceRegs regs calleeRegs baseReg) (baseReg + j) w =
      spliceRegs regs (setReg calleeRegs j w) baseReg := by
  apply List.ext_getElem
  · rw [setReg_length, spliceRegs_length h, spliceRegs_length (by simp; exact h)]
  · intro idx hidx1 hidx2
    have hidx : idx < regs.length := by rw [setReg_length, spliceRegs_length h] at hidx1; exact hidx1
    have hget : ∀ (l : List Word) (i : Nat) (hi : i < l.length), l[i] = getReg l i := fun l i hi => by
      simp [getReg, List.getD_eq_getElem?_getD, hi]
    rw [hget _ idx hidx1, hget _ idx hidx2]
    by_cases heq : idx = baseReg + j
    · subst heq
      rw [getReg_setReg_self (by rw [spliceRegs_length h]; omega),
        getReg_spliceRegs_mid (by simp; exact h) (by simp; exact hj),
        getReg_setReg_self hj]
    · rw [getReg_setReg_ne (Ne.symm heq)]
      by_cases hlt : idx < baseReg
      · rw [getReg_spliceRegs_lt h hlt, getReg_spliceRegs_lt (by simp; exact h) hlt]
      · by_cases hge : baseReg + calleeRegs.length ≤ idx
        · rw [getReg_spliceRegs_ge h hge, getReg_spliceRegs_ge (by simp; exact h) (by simp; exact hge)]
        · have hmid : idx = baseReg + (idx - baseReg) := by omega
          have hj' : idx - baseReg < calleeRegs.length := by omega
          have hne' : j ≠ idx - baseReg := by omega
          rw [hmid, getReg_spliceRegs_mid h hj', getReg_spliceRegs_mid (by simp; exact h) (by simp; exact hj'),
            getReg_setReg_ne hne']

/-- Space of `spliceRegs` is bounded by `regsSpace regs + regsSpace calleeRegs`. -/
theorem regsSpace_spliceRegs_le (regs calleeRegs : List Word) (baseReg : Nat) :
    regsSpace (spliceRegs regs calleeRegs baseReg) ≤ regsSpace regs + regsSpace calleeRegs := by
  have hsum_app : ∀ a b : List Word, regsSpace (a ++ b) = regsSpace a + regsSpace b := by intro a b; simp [regsSpace]
  have htake_drop : regsSpace (regs.take baseReg) +
      regsSpace (regs.drop (baseReg + calleeRegs.length)) ≤ regsSpace regs := by
    have hsplit := List.take_append_drop baseReg regs
    have h1 : regsSpace regs = regsSpace (regs.take baseReg) + regsSpace (regs.drop baseReg) := by
      conv_lhs => rw [← hsplit]
      exact hsum_app _ _
    have h2 : regsSpace (regs.drop (baseReg + calleeRegs.length)) ≤ regsSpace (regs.drop baseReg) := by
      rw [← List.drop_drop]; have hd := List.take_append_drop calleeRegs.length (regs.drop baseReg)
      have hs : regsSpace (regs.drop baseReg) = regsSpace ((regs.drop baseReg).take calleeRegs.length) +
          regsSpace ((regs.drop baseReg).drop calleeRegs.length) := by
        conv_lhs => rw [← hd]
        exact hsum_app _ _
      omega
    omega
  rw [spliceRegs, hsum_app, hsum_app]; omega

/-- Lockstep simulation of a single `regsBelow`-scoped instruction of `sub` inside a spliced
register bank. -/
theorem execInstr_relocSub_step1 {i : Instr} {R regOff pcOff onT onF : Nat} {A : Oracle}
    {regs calleeRegs : List Word} {pc : Nat} {c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (hlen : calleeRegs.length = R)
    (hfit : regOff + R ≤ regs.length)
    (hws : i.regsBelow R)
    (hexec : execInstr i A ⟨pc, calleeRegs⟩ = .step1 c' dt qOpt) :
    execInstr (relocSubInstr regOff pcOff onT onF i) A
      ⟨pc + pcOff, spliceRegs regs calleeRegs regOff⟩ =
      .step1 ⟨c'.pc + pcOff, spliceRegs regs c'.regs regOff⟩ dt qOpt := by
  have hfit' : regOff + calleeRegs.length ≤ regs.length := by rw [hlen]; exact hfit
  cases i with
  | push r b =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr,
        show r + regOff = regOff + r by omega, getReg_spliceRegs_mid hfit' hr]
      rw [setReg_spliceRegs_mid hfit' hr]; simp [Nat.add_right_comm]
  | pop src dst =>
      simp only [Instr.regsBelow] at hws
      have hs : src < calleeRegs.length := by rw [hlen]; exact hws.1
      have hd : dst < calleeRegs.length := by rw [hlen]; exact hws.2
      simp only [relocSubInstr, relocInstr, execInstr, show src + regOff = regOff + src by omega,
        show dst + regOff = regOff + dst by omega,
        getReg_spliceRegs_mid hfit' hs]
      simp only [execInstr] at hexec
      cases hget : getReg calleeRegs src with
      | nil =>
          simp only [hget, StepOutcome.step1.injEq] at hexec
          rcases hexec with ⟨rfl, rfl, rfl⟩
          simp [Nat.add_right_comm]
      | cons b rest =>
          simp only [hget, StepOutcome.step1.injEq] at hexec
          rcases hexec with ⟨rfl, rfl, rfl⟩
          have hfit1 : regOff + (setReg calleeRegs src rest).length ≤ regs.length := by simp; exact hfit'
          have hd1 : dst < (setReg calleeRegs src rest).length := by simp; exact hd
          dsimp only
          rw [setReg_spliceRegs_mid hfit' hs, getReg_spliceRegs_mid hfit1 hd1, setReg_spliceRegs_mid hfit1 hd1]
          simp [Nat.add_right_comm]
  | drop r =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr,
        show r + regOff = regOff + r by omega, getReg_spliceRegs_mid hfit' hr]
      rw [setReg_spliceRegs_mid hfit' hr]; simp [Nat.add_right_comm]
  | clear r =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr, show r + regOff = regOff + r by omega]
      rw [setReg_spliceRegs_mid hfit' hr]; simp [Nat.add_right_comm]
  | copy src dst =>
      simp only [Instr.regsBelow] at hws
      have hs : src < calleeRegs.length := by rw [hlen]; exact hws.1
      have hd : dst < calleeRegs.length := by rw [hlen]; exact hws.2
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr, show src + regOff = regOff + src by omega,
        show dst + regOff = regOff + dst by omega,
        getReg_spliceRegs_mid hfit' hs]
      rw [setReg_spliceRegs_mid hfit' hd]; simp [Nat.add_right_comm]
  | eq r1 r2 dst =>
      simp only [Instr.regsBelow] at hws
      have h1 : r1 < calleeRegs.length := by rw [hlen]; exact hws.1
      have h2 : r2 < calleeRegs.length := by rw [hlen]; exact hws.2.1
      have hd : dst < calleeRegs.length := by rw [hlen]; exact hws.2.2
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr, show r1 + regOff = regOff + r1 by omega,
        show r2 + regOff = regOff + r2 by omega,
        show dst + regOff = regOff + dst by omega,
        getReg_spliceRegs_mid hfit' h1, getReg_spliceRegs_mid hfit' h2]
      rw [setReg_spliceRegs_mid hfit' hd]; simp [Nat.add_right_comm]
  | pair r1 r2 dst =>
      simp only [Instr.regsBelow] at hws
      have h1 : r1 < calleeRegs.length := by rw [hlen]; exact hws.1
      have h2 : r2 < calleeRegs.length := by rw [hlen]; exact hws.2.1
      have hd : dst < calleeRegs.length := by rw [hlen]; exact hws.2.2
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr, show r1 + regOff = regOff + r1 by omega,
        show r2 + regOff = regOff + r2 by omega,
        show dst + regOff = regOff + dst by omega,
        getReg_spliceRegs_mid hfit' h1, getReg_spliceRegs_mid hfit' h2]
      rw [setReg_spliceRegs_mid hfit' hd]; simp [Nat.add_right_comm]
  | unpair src d1 d2 ok =>
      simp only [Instr.regsBelow] at hws
      have hs : src < calleeRegs.length := by rw [hlen]; exact hws.1
      have h1 : d1 < calleeRegs.length := by rw [hlen]; exact hws.2.1
      have h2 : d2 < calleeRegs.length := by rw [hlen]; exact hws.2.2.1
      have ho : ok < calleeRegs.length := by rw [hlen]; exact hws.2.2.2
      simp only [relocSubInstr, relocInstr, execInstr, show src + regOff = regOff + src by omega,
        show d1 + regOff = regOff + d1 by omega,
        show d2 + regOff = regOff + d2 by omega,
        show ok + regOff = regOff + ok by omega,
        getReg_spliceRegs_mid hfit' hs]
      simp only [execInstr] at hexec
      cases hunp : unpairWord (getReg calleeRegs src) with
      | none =>
          simp only [hunp, StepOutcome.step1.injEq] at hexec
          rcases hexec with ⟨rfl, rfl, rfl⟩
          dsimp only; rw [setReg_spliceRegs_mid hfit' ho]; simp [Nat.add_right_comm]
      | some ab =>
          simp only [hunp, StepOutcome.step1.injEq] at hexec
          rcases hexec with ⟨rfl, rfl, rfl⟩
          have hfit1 : regOff + (setReg calleeRegs d1 ab.1).length ≤ regs.length := by simp; exact hfit'
          have h2' : d2 < (setReg calleeRegs d1 ab.1).length := by simp; exact h2
          have hfit2 : regOff + (setReg (setReg calleeRegs d1 ab.1) d2 ab.2).length ≤
              regs.length := by simp; exact hfit'
          have ho' : ok < (setReg (setReg calleeRegs d1 ab.1) d2 ab.2).length := by simp; exact ho
          dsimp only
          rw [setReg_spliceRegs_mid hfit' h1, setReg_spliceRegs_mid hfit1 h2', setReg_spliceRegs_mid hfit2 ho']
          simp [Nat.add_right_comm]
  | incFixed r ovf =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws.1
      have ho : ovf < calleeRegs.length := by rw [hlen]; exact hws.2
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr, show r + regOff = regOff + r by omega,
        show ovf + regOff = regOff + ovf by omega,
        getReg_spliceRegs_mid hfit' hr]
      have hfit1 : regOff + (setReg calleeRegs r (incFixedBits (getReg calleeRegs r)).1).length ≤
          regs.length := by simp; exact hfit'
      have ho' : ovf < (setReg calleeRegs r (incFixedBits (getReg calleeRegs r)).1).length := by simp; exact ho
      rw [setReg_spliceRegs_mid hfit' hr, setReg_spliceRegs_mid hfit1 ho']; simp [Nat.add_right_comm]
  | jz r tgt =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr,
        show r + regOff = regOff + r by omega, getReg_spliceRegs_mid hfit' hr]
      split_ifs <;> simp [Nat.add_right_comm]
  | jtrue r tgt =>
      simp only [Instr.regsBelow] at hws
      have hr : r < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr,
        show r + regOff = regOff + r by omega, getReg_spliceRegs_mid hfit' hr]
      cases getReg calleeRegs r with
      | nil => simp [Nat.add_right_comm]
      | cons b bs => cases b <;> simp [Nat.add_right_comm]
  | jmp tgt =>
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp [relocSubInstr, relocInstr, execInstr]
  | query qReg tgt =>
      simp only [Instr.regsBelow] at hws
      have hq : qReg < calleeRegs.length := by rw [hlen]; exact hws
      simp only [execInstr, StepOutcome.step1.injEq] at hexec
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp only [relocSubInstr, relocInstr, execInstr,
        show qReg + regOff = regOff + qReg by omega, getReg_spliceRegs_mid hfit' hq]
      cases A (getReg calleeRegs qReg) <;> simp [Nat.add_right_comm]
  | nondet _ => simp [execInstr] at hexec
  | halt _ => simp [execInstr] at hexec

/-- Multi-step subroutine body simulation: if `WellFormed` `sub` halts in `runDetFuel`, then the
relocated body reaches `onT` or `onF` with spliced final registers and identical transcript. -/
theorem detReach_relocSub_body {M sub : BQMachine} {A : Oracle}
    {baseReg bodyStart onT onF fuel : Nat} {regs : List Word} {c : Cfg} {r : DetResult}
    (hwf : sub.WellFormed)
    (hlen : c.regs.length = sub.numRegs)
    (hfit : baseReg + sub.numRegs ≤ regs.length)
    (hslice : SliceAt M.code (sub.code.map (relocSubInstr baseReg bodyStart onT onF)) bodyStart)
    (hfall : M.code[bodyStart + sub.code.length]? = some (.jmp onF))
    (hr : runDetFuel sub A fuel c = some r)
    (hpc : c.pc ≤ sub.code.length) :
    ∃ calleeEnd : List Word, calleeEnd.length = sub.numRegs ∧
      ∃ t s, t ≤ r.time + 1 ∧ s ≤ regsSpace regs + r.peakSpace ∧
        DetReach M A ⟨c.pc + bodyStart, spliceRegs regs c.regs baseReg⟩
          ⟨if r.ans then onT else onF, spliceRegs regs calleeEnd baseReg⟩ t s r.transcript := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : sub.step A c with
      | branch _ _ _ => simp only [runDetFuel, hstep] at hr; cases hr
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr; unfold BQMachine.step at hstep
          cases hi : sub.code[c.pc]? with
          | none =>
              rw [hi] at hstep; obtain ⟨rfl⟩ := StepOutcome.halt.inj hstep
              have heq : c.pc = sub.code.length := by have hge := List.getElem?_eq_none_iff.mp hi; omega
              have hcode : M.code[c.pc + bodyStart]? = some (.jmp onF) := by rw [heq, Nat.add_comm]; exact hfall
              have hs := DetReach.single (M := M) (A := A)
                (c := ⟨c.pc + bodyStart, spliceRegs regs c.regs baseReg⟩)
                hcode rfl
              refine ⟨c.regs, hlen, 1, regsSpace (spliceRegs regs c.regs baseReg),
                by dsimp; omega, regsSpace_spliceRegs_le regs c.regs baseReg, ?_⟩
              simpa [Cfg.space] using hs
          | some i =>
              rw [hi] at hstep
              have hlt : c.pc < sub.code.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
              have hi_halt : i = .halt ans := by
                cases i <;> simp [execInstr] at hstep
                · split at hstep <;> cases hstep
                · split at hstep <;> cases hstep
                · subst hstep; rfl
              subst hi_halt
              have hcode : M.code[c.pc + bodyStart]? = some (.jmp (if ans then onT else onF)) := by
                have h1 := hslice.getElem? (j := c.pc) (by simp [hlt]); rw [Nat.add_comm] at h1
                have hget : (sub.code.map (relocSubInstr baseReg bodyStart onT onF))[c.pc]'(by simp [hlt]) =
                    relocSubInstr baseReg bodyStart onT onF (sub.code[c.pc]'hlt) := by simp
                rw [hget] at h1
                have hsub : sub.code[c.pc]'hlt = .halt ans := by
                  have h2 := List.getElem?_eq_getElem hlt; rw [hi] at h2; exact Option.some.inj h2.symm
                rw [hsub] at h1; cases ans <;> simpa [relocSubInstr] using h1
              have hs := DetReach.single (M := M) (A := A)
                (c := ⟨c.pc + bodyStart, spliceRegs regs c.regs baseReg⟩)
                hcode rfl
              refine ⟨c.regs, hlen, 1, regsSpace (spliceRegs regs c.regs baseReg),
                by dsimp; omega, regsSpace_spliceRegs_le regs c.regs baseReg, ?_⟩
              simpa [Cfg.space] using hs
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          unfold BQMachine.step at hstep
          cases hi : sub.code[c.pc]? with
          | none => rw [hi] at hstep; cases hstep
          | some i =>
              rw [hi] at hstep
              have hlt : c.pc < sub.code.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
              have hcode : M.code[c.pc + bodyStart]? = some (relocSubInstr baseReg bodyStart onT onF i) := by
                have h1 := hslice.getElem? (j := c.pc) (by simp [hlt]); rw [Nat.add_comm] at h1
                have hget : (sub.code.map (relocSubInstr baseReg bodyStart onT onF))[c.pc]'(by simp [hlt]) =
                    relocSubInstr baseReg bodyStart onT onF (sub.code[c.pc]'hlt) := by simp
                rw [hget] at h1
                have hsub : sub.code[c.pc]'hlt = i := by
                  have h2 := List.getElem?_eq_getElem hlt; rw [hi] at h2; exact Option.some.inj h2.symm
                rw [hsub] at h1; exact h1
              have hexec' := execInstr_relocSub_step1 (R := sub.numRegs) (regOff := baseReg)
                (pcOff := bodyStart) (onT := onT) (onF := onF) hlen hfit
                (hwf.2.1 i (List.mem_of_getElem? hi)) hstep
              have hlen' : c'.regs.length = sub.numRegs := by rw [execInstr_step1_regs_length hstep, hlen]
              have hpc' : c'.pc ≤ sub.code.length :=
                execInstr_step1_pc_le hlt (hwf.2.2 i (List.mem_of_getElem? hi)) hstep
              obtain ⟨calleeEnd, hceLen, t', s', ht', hs', hreach'⟩ := ih hlen' hr' hpc'
              have hstepM : M.step A ⟨c.pc + bodyStart, spliceRegs regs c.regs baseReg⟩ =
                  .step1 ⟨c'.pc + bodyStart, spliceRegs regs c'.regs baseReg⟩ dt qOpt := by
                simp [BQMachine.step, hcode, hexec']
              refine ⟨calleeEnd, hceLen, dt + t', max (regsSpace (spliceRegs regs c.regs baseReg)) s',
                by dsimp; omega, ?_, DetReach.step hstepM hreach'⟩
              dsimp only; refine max_le ?_ ?_
              · exact le_trans (regsSpace_spliceRegs_le regs c.regs baseReg)
                  (Nat.add_le_add_left (le_max_left _ _) _)
              · exact le_trans hs' (Nat.add_le_add_left (le_max_right _ _) _)

/-- Full compositional execution theorem for `SProg.subCall`: calling `sub` on `getReg regs argReg`
stores `[r.ans]` into `retReg`, preserves every caller register outside `retReg` and
`[baseReg, baseReg + sub.numRegs)`, clears the callee frame, and preserves `r.transcript` with
bounded time and space. -/
theorem detReach_subCall {M sub : BQMachine} {A : Oracle}
    {off baseReg argReg retReg fuel : Nat} {regs : List Word} {r : DetResult}
    (hwf : sub.WellFormed)
    (hfit : baseReg + sub.numRegs ≤ regs.length)
    (harg : argReg < baseReg)
    (hret : retReg < baseReg)
    (hslice : SliceAt M.code (compile off (.subCall sub baseReg argReg retReg)) off)
    (hr : runDetFuel sub A fuel (sub.initCfg (getReg regs argReg)) = some r) :
    ∃ regs', regs'.length = regs.length ∧
      (∀ idx, idx ≠ retReg → (idx < baseReg ∨ baseReg + sub.numRegs ≤ idx) → getReg regs' idx = getReg regs idx) ∧
      (∀ idx, baseReg ≤ idx → idx < baseReg + sub.numRegs → getReg regs' idx = []) ∧
      getReg regs' retReg = [r.ans] ∧
      regsSpace regs' ≤ regsSpace regs + 1 ∧
      ∃ t s, t ≤ r.time + 2 * sub.numRegs + (getReg regs argReg).length + 7 ∧
        s ≤ regsSpace regs + r.peakSpace + (getReg regs argReg).length + 1 ∧
        DetReach M A ⟨off, regs⟩
          ⟨off + (compile off (.subCall sub baseReg argReg retReg)).length, regs'⟩
          t s r.transcript := by
  simp only [compile] at hslice ⊢; set preClear := clearRangeCode baseReg sub.numRegs
  set prologue := preClear ++ [.copy argReg baseReg]; set bodyStart := off + prologue.length
  set onTrue := bodyStart + sub.code.length + 1; set postClear := clearRangeCode baseReg sub.numRegs
  set trueBlk := postClear ++ [.clear retReg, .push retReg true]; set onFalse := onTrue + trueBlk.length + 1
  set falseBlk := postClear ++ [.clear retReg, .push retReg false]; set exitOff := onFalse + falseBlk.length
  set body := sub.code.map (relocSubInstr baseReg bodyStart onTrue onFalse)
  -- Slice projections
  have hS_pro : SliceAt M.code prologue off := hslice.left.left.left.left.left
  have hS_pre : SliceAt M.code preClear off := hS_pro.left
  have hS_copy : M.code[off + sub.numRegs]? = some (.copy argReg baseReg) := by
    have h := hS_pro.right.single; simpa [preClear] using h
  have hS_body : SliceAt M.code body bodyStart := by
    have h := hslice.left.left.left.left.right; simpa [bodyStart] using h
  have hS_fall : M.code[bodyStart + sub.code.length]? = some (.jmp onFalse) := by
    have h := hslice.left.left.left.right.single; simpa [bodyStart, body, List.length_append, Nat.add_assoc] using h
  have hS_true : SliceAt M.code trueBlk onTrue := by
    have h := hslice.left.left.right; simpa [onTrue, bodyStart, body, List.length_append, Nat.add_assoc] using h
  have hS_jmpExit : M.code[onTrue + trueBlk.length]? = some (.jmp exitOff) := by
    have h := hslice.left.right.single
    have hidx : off + (prologue ++ body ++ [Instr.jmp onFalse] ++ trueBlk).length = onTrue + trueBlk.length := by
      simp [onTrue, bodyStart, body]; omega
    rwa [hidx] at h
  have hS_false : SliceAt M.code falseBlk onFalse := by
    have h := hslice.right
    have hidx : off + (prologue ++ body ++ [Instr.jmp onFalse] ++ trueBlk ++ [Instr.jmp exitOff]).length =
        onFalse := by
      simp [onFalse, onTrue, bodyStart, body]; omega
    rwa [hidx] at h
  -- Step 1: preClear
  obtain ⟨regs1, hlen1, hpres1, hclr1, hsp1, hreach1⟩ := detReach_clearRangeCode hS_pre regs
  have harg1 : getReg regs1 argReg = getReg regs argReg := hpres1 argReg (Or.inl harg)
  -- Step 2: copy argReg -> baseReg
  let regs2 := setReg regs1 baseReg (getReg regs1 argReg)
  have hstep2 : DetReach M A ⟨off + sub.numRegs, regs1⟩ ⟨bodyStart, regs2⟩ ((getReg regs argReg).length + 1)
      (max (regsSpace regs1) (regsSpace regs2)) [] := by
    have hbs : off + sub.numRegs + 1 = bodyStart := by simp [bodyStart, prologue, preClear]; omega
    have hs := DetReach.single (M := M) (A := A)
      (c := ⟨off + sub.numRegs, regs1⟩) hS_copy rfl
    rw [hbs, harg1] at hs; simpa [Cfg.space, regs2, harg1] using hs
  have hsp2 : regsSpace regs2 ≤ regsSpace regs + (getReg regs argReg).length := by
    have h : regsSpace regs2 ≤ regsSpace regs1 + (getReg regs1 argReg).length :=
      regsSpace_setReg_le regs1 baseReg (getReg regs1 argReg)
    rw [harg1] at h; omega
  -- Identify regs2 = spliceRegs regs1 (initRegs sub.numRegs (getReg regs argReg)) baseReg
  have hsplice2 : regs2 = spliceRegs regs1 (initRegs sub.numRegs (getReg regs argReg)) baseReg := by
    apply List.ext_getElem
    · rw [show regs2.length = regs1.length by simp [regs2], spliceRegs_length (by simp; omega)]
    · intro idx hidx1 hidx2
      have hget : ∀ (l : List Word) (i : Nat) (hi : i < l.length), l[i] = getReg l i := fun l i hi => by
        simp [getReg, List.getD_eq_getElem?_getD, hi]
      rw [hget _ idx hidx1, hget _ idx hidx2]
      by_cases hlt : idx < baseReg
      · rw [show getReg regs2 idx = getReg regs1 idx from getReg_setReg_ne (by omega) _,
          getReg_spliceRegs_lt (by simp; omega) hlt]
      · by_cases hge : baseReg + sub.numRegs ≤ idx
        · have hsub1 : 1 ≤ sub.numRegs := hwf.1
          rw [show getReg regs2 idx = getReg regs1 idx from getReg_setReg_ne (by omega) _,
            getReg_spliceRegs_ge (by rw [initRegs_length, hlen1]; exact hfit)
              (by rw [initRegs_length]; exact hge)]
        · have hj : idx - baseReg < sub.numRegs := by omega
          have hmid : idx = baseReg + (idx - baseReg) := by omega
          rw [hmid, getReg_spliceRegs_mid (by simp; omega) (by simp; exact hj)]
          cases hdiff : idx - baseReg with
          | zero =>
              have hidx0 : baseReg + 0 = baseReg := Nat.add_zero baseReg
              rw [hidx0, getReg_setReg_self (by omega), getReg_initRegs_zero hwf.1, harg1]
          | succ k =>
              rw [getReg_setReg_ne (by omega), hclr1 (baseReg + (k + 1)) (by omega) (by omega), getReg_initRegs_succ]
  -- Step 3: run relocated sub body
  obtain ⟨calleeEnd, hceLen, tB, sB, htB, hsB, hreachB⟩ :=
    detReach_relocSub_body (M := M) (sub := sub) (A := A) (regs := regs1)
      (baseReg := baseReg) (bodyStart := bodyStart) (onT := onTrue) (onF := onFalse)
      hwf (by simp [BQMachine.initCfg]) (by omega) hS_body hS_fall hr (Nat.zero_le _)
  dsimp only [BQMachine.initCfg] at hreachB; rw [Nat.zero_add] at hreachB; rw [← hsplice2] at hreachB
  -- Step 4: epilogue (trueBlk + jmp exitOff, or falseBlk)
  have hreach123 := (hreach1.trans hstep2).trans hreachB; simp only [List.nil_append] at hreach123
  -- Common helper for postClear + clear retReg + push retReg b
  have hExitLen : exitOff = off + (prologue ++ body ++ [Instr.jmp onFalse] ++ trueBlk ++
      [Instr.jmp exitOff] ++ falseBlk).length := by
    simp [exitOff, onFalse, onTrue, bodyStart, body, trueBlk, falseBlk, prologue, preClear, postClear]; omega
  cases hans : r.ans with
  | true =>
      rw [hans] at hreach123; simp only [↓reduceIte] at hreach123
      obtain ⟨regs3, hlen3, hpres3, hclr3, hsp3, hreach3⟩ :=
        detReach_clearRangeCode hS_true.left (spliceRegs regs1 calleeEnd baseReg)
      have hsp3_le : regsSpace regs3 ≤ regsSpace regs := by
        -- regs3 agrees with regs1 outside [baseReg, baseReg + sub.numRegs) and is [] inside!
        have heq_r1 : regs3 = regs1 := by
          apply List.ext_getElem
          · rw [hlen3, spliceRegs_length (by rw [hceLen, hlen1]; exact hfit)]
          · intro idx hi1 hi2
            have hget : ∀ (l : List Word) (i : Nat) (hi : i < l.length), l[i] = getReg l i :=
              fun l i hi => by simp [getReg, List.getD_eq_getElem?_getD, hi]
            rw [hget _ idx hi1, hget _ idx hi2]
            by_cases hlt : idx < baseReg
            · rw [hpres3 idx (Or.inl hlt), getReg_spliceRegs_lt (by rw [hceLen, hlen1]; exact hfit) hlt]
            · by_cases hge : baseReg + sub.numRegs ≤ idx
              · rw [hpres3 idx (Or.inr hge),
                  getReg_spliceRegs_ge (by rw [hceLen, hlen1]; exact hfit) (by rw [hceLen]; exact hge)]
              · rw [hclr3 idx (by omega) (by omega), hclr1 idx (by omega) (by omega)]
        rw [heq_r1]; exact hsp1
      have hS_clrRet : M.code[onTrue + sub.numRegs]? = some (.clear retReg) := by
        have h := hS_true.right.getElem? (j := 0) (by simp); simpa [postClear] using h
      have hS_pushRet : M.code[onTrue + sub.numRegs + 1]? = some (.push retReg true) := by
        have h := hS_true.right.getElem? (j := 1) (by simp); simpa [postClear, Nat.add_assoc] using h
      let regs4 := setReg regs3 retReg []; let regs5 := setReg regs4 retReg (true :: getReg regs4 retReg)
      have hstep4 := DetReach.single (M := M) (A := A) (c := ⟨onTrue + sub.numRegs, regs3⟩)
        hS_clrRet rfl
      have hstep5 := DetReach.single (M := M) (A := A) (c := ⟨onTrue + sub.numRegs + 1, regs4⟩)
        hS_pushRet rfl
      have hstep6 := DetReach.single (M := M) (A := A) (c := ⟨onTrue + trueBlk.length, regs5⟩)
        hS_jmpExit rfl
      have hpc5 : onTrue + sub.numRegs + 1 + 1 = onTrue + trueBlk.length := by simp [trueBlk, postClear]; omega
      rw [hpc5] at hstep5; have hreachAll := (((hreach123.trans hreach3).trans hstep4).trans hstep5).trans hstep6
      simp only [List.append_nil, optCons_none] at hreachAll
      have hspl_len : (spliceRegs regs1 calleeEnd baseReg).length = regs1.length :=
        spliceRegs_length (by rw [hceLen, hlen1]; exact hfit)
      have hlen5 : regs5.length = regs.length := by simp [regs5, regs4, hlen3, hspl_len, hlen1]
      have hsp4_le : regsSpace regs4 ≤ regsSpace regs :=
        le_trans (regsSpace_setReg_le_of_le regs3 retReg [] (by simp)) hsp3_le
      have hsp5_le : regsSpace regs5 ≤ regsSpace regs + 1 :=
        le_trans (regsSpace_push_le regs4 retReg true) (Nat.add_le_add_right hsp4_le 1)
      have hEndSp : regsSpace (spliceRegs regs1 calleeEnd baseReg) ≤ sB := by
        have aux : ∀ {c₁ c₂ : Cfg} {t s : Nat} {tr : List (Word × Bool)},
            DetReach M A c₁ c₂ t s tr → c₂.space ≤ s := by
          intro c₁ c₂ t s tr hr'
          induction hr' with
          | refl _ => exact le_rfl
          | step _ _ ih => exact le_trans ih (le_max_right _ _)
        exact aux hreachB
      refine ⟨regs5, hlen5, ?_, ?_, ?_, hsp5_le, _, _, ?_, ?_, by rw [← hExitLen]; exact hreachAll⟩
      · intro idx hne hout
        rw [show getReg regs5 idx = getReg regs4 idx from getReg_setReg_ne hne.symm _,
          show getReg regs4 idx = getReg regs3 idx from getReg_setReg_ne hne.symm _,
          hpres3 idx hout]
        rcases hout with hlt | hge
        · rw [getReg_spliceRegs_lt (by rw [hceLen, hlen1]; exact hfit) hlt, hpres1 idx (Or.inl hlt)]
        · rw [getReg_spliceRegs_ge (by rw [hceLen, hlen1]; exact hfit) (by rw [hceLen]; exact hge),
            hpres1 idx (Or.inr hge)]
      · intro idx h1 h2
        rw [show getReg regs5 idx = getReg regs4 idx from getReg_setReg_ne (by omega) _,
          show getReg regs4 idx = getReg regs3 idx from getReg_setReg_ne (by omega) _,
          hclr3 idx h1 h2]
      · rw [getReg_setReg_self (by simp [regs4, hlen3, hspl_len, hlen1]; omega),
          getReg_setReg_self (by rw [hlen3, hspl_len, hlen1]; omega)]
      · omega
      · dsimp [Cfg.space, regs4, regs5] at hsp4_le hsp5_le ⊢; repeat apply max_le; all_goals omega
  | false =>
      rw [hans] at hreach123; simp only [Bool.false_eq_true, ↓reduceIte] at hreach123
      obtain ⟨regs3, hlen3, hpres3, hclr3, hsp3, hreach3⟩ :=
        detReach_clearRangeCode hS_false.left (spliceRegs regs1 calleeEnd baseReg)
      have hsp3_le : regsSpace regs3 ≤ regsSpace regs := by
        have heq_r1 : regs3 = regs1 := by
          apply List.ext_getElem
          · rw [hlen3, spliceRegs_length (by rw [hceLen, hlen1]; exact hfit)]
          · intro idx hi1 hi2
            have hget : ∀ (l : List Word) (i : Nat) (hi : i < l.length), l[i] = getReg l i :=
              fun l i hi => by simp [getReg, List.getD_eq_getElem?_getD, hi]
            rw [hget _ idx hi1, hget _ idx hi2]
            by_cases hlt : idx < baseReg
            · rw [hpres3 idx (Or.inl hlt), getReg_spliceRegs_lt (by rw [hceLen, hlen1]; exact hfit) hlt]
            · by_cases hge : baseReg + sub.numRegs ≤ idx
              · rw [hpres3 idx (Or.inr hge),
                  getReg_spliceRegs_ge (by rw [hceLen, hlen1]; exact hfit) (by rw [hceLen]; exact hge)]
              · rw [hclr3 idx (by omega) (by omega), hclr1 idx (by omega) (by omega)]
        rw [heq_r1]; exact hsp1
      have hS_clrRet : M.code[onFalse + sub.numRegs]? = some (.clear retReg) := by
        have h := hS_false.right.getElem? (j := 0) (by simp); simpa [postClear] using h
      have hS_pushRet : M.code[onFalse + sub.numRegs + 1]? = some (.push retReg false) := by
        have h := hS_false.right.getElem? (j := 1) (by simp); simpa [postClear, Nat.add_assoc] using h
      let regs4 := setReg regs3 retReg []; let regs5 := setReg regs4 retReg (false :: getReg regs4 retReg)
      have hstep4 := DetReach.single (M := M) (A := A) (c := ⟨onFalse + sub.numRegs, regs3⟩)
        hS_clrRet rfl
      have hstep5 := DetReach.single (M := M) (A := A) (c := ⟨onFalse + sub.numRegs + 1, regs4⟩)
        hS_pushRet rfl
      have hpc5 : onFalse + sub.numRegs + 1 + 1 = exitOff := by simp [exitOff, falseBlk, postClear]; omega
      rw [hpc5] at hstep5; have hreachAll := ((hreach123.trans hreach3).trans hstep4).trans hstep5
      simp only [List.append_nil, optCons_none] at hreachAll
      have hspl_len : (spliceRegs regs1 calleeEnd baseReg).length = regs1.length :=
        spliceRegs_length (by rw [hceLen, hlen1]; exact hfit)
      have hlen5 : regs5.length = regs.length := by simp [regs5, regs4, hlen3, hspl_len, hlen1]
      have hsp4_le : regsSpace regs4 ≤ regsSpace regs :=
        le_trans (regsSpace_setReg_le_of_le regs3 retReg [] (by simp)) hsp3_le
      have hsp5_le : regsSpace regs5 ≤ regsSpace regs + 1 :=
        le_trans (regsSpace_push_le regs4 retReg false) (Nat.add_le_add_right hsp4_le 1)
      have hEndSp : regsSpace (spliceRegs regs1 calleeEnd baseReg) ≤ sB := by
        have aux : ∀ {c₁ c₂ : Cfg} {t s : Nat} {tr : List (Word × Bool)},
            DetReach M A c₁ c₂ t s tr → c₂.space ≤ s := by
          intro c₁ c₂ t s tr hr'
          induction hr' with
          | refl _ => exact le_rfl
          | step _ _ ih => exact le_trans ih (le_max_right _ _)
        exact aux hreachB
      refine ⟨regs5, hlen5, ?_, ?_, ?_, hsp5_le, _, _, ?_, ?_, by rw [← hExitLen]; exact hreachAll⟩
      · intro idx hne hout
        rw [show getReg regs5 idx = getReg regs4 idx from getReg_setReg_ne hne.symm _,
          show getReg regs4 idx = getReg regs3 idx from getReg_setReg_ne hne.symm _,
          hpres3 idx hout]
        rcases hout with hlt | hge
        · rw [getReg_spliceRegs_lt (by rw [hceLen, hlen1]; exact hfit) hlt, hpres1 idx (Or.inl hlt)]
        · rw [getReg_spliceRegs_ge (by rw [hceLen, hlen1]; exact hfit) (by rw [hceLen]; exact hge),
            hpres1 idx (Or.inr hge)]
      · intro idx h1 h2
        rw [show getReg regs5 idx = getReg regs4 idx from getReg_setReg_ne (by omega) _,
          show getReg regs4 idx = getReg regs3 idx from getReg_setReg_ne (by omega) _,
          hclr3 idx h1 h2]
      · rw [getReg_setReg_self (by simp [regs4, hlen3, hspl_len, hlen1]; omega),
          getReg_setReg_self (by rw [hlen3, hspl_len, hlen1]; omega)]
      · omega
      · dsimp [Cfg.space, regs4, regs5] at hsp4_le hsp5_le ⊢; repeat apply max_le; all_goals omega

/-! ## Section 5: Concrete Complexity Classes and Structural Inclusions -/

/-- Relativized deterministic polynomial time `P(A)`. -/
def InP (A : Oracle) (L : Word → Bool) : Prop := ∃ (M : BQMachine) (T : Nat → Nat),
    M.IsDet ∧ M.WellFormed ∧ PolyBound T ∧
    ∀ x : Word, DetHaltsTime M A x (T x.length) (L x)

/-- Relativized nondeterministic polynomial time `NP(A)` via a total polynomial-time verifier
over explicit polynomial-length witnesses `|w| ≤ cW * (|x| + 1)^kW`. -/
def InNP (A : Oracle) (L : Word → Bool) : Prop := ∃ (V : BQMachine) (T : Nat → Nat) (cW kW : Nat),
    V.IsDet ∧ V.WellFormed ∧ PolyBound T ∧
    (∀ u : Word, ∃ b : Bool, DetHaltsTime V A u (T u.length) b) ∧
    ∀ x : Word,
      L x = true ↔ ∃ w : Word,
        w.length ≤ cW * (x.length + 1) ^ kW ∧
        DetHaltsTime V A (pairWord x w) (T (pairWord x w).length) true

/-- Relativized `co-NP(A)`: complement of `InNP A`. -/
def InCoNP (A : Oracle) (L : Word → Bool) : Prop := InNP A (fun x => !L x)

/-- Relativized deterministic polynomial-space bounded-query class `PQUERY(A)`
(`PSPACE_{poly-q}(A)` in Book 1981). -/
def InDPBQ (A : Oracle) (L : Word → Bool) : Prop := ∃ (M : BQMachine) (S Q : Nat → Nat),
    M.IsDet ∧ M.WellFormed ∧ PolyBound S ∧ PolyBound Q ∧
    ∀ x : Word, DetHaltsSpaceQ M A x (S x.length) (Q x.length) (L x)

/-- Relativized nondeterministic polynomial-space bounded-query class `NPQUERY(A)`
(nondeterministic space `cS * (|x| + 1)^kS` with total queries bounded by `Q(|x|)` along every
space-bounded computation path). -/
def InNPBQ (A : Oracle) (L : Word → Bool) : Prop := ∃ (M : BQMachine) (cS kS : Nat) (Q : Nat → Nat),
    M.WellFormed ∧ PolyBound Q ∧
    (∀ x n cEnd tr, NondetSteps M A (cS * (x.length + 1) ^ kS) n (M.initCfg x) cEnd tr → tr.length ≤ Q x.length) ∧
    ∀ x : Word, L x = true ↔ NondetAccepts M A x (cS * (x.length + 1) ^ kS) (Q x.length)

/-- Relativized `co-NPQUERY(A)`: complement of `InNPBQ A`. -/
def InCoNPBQ (A : Oracle) (L : Word → Bool) : Prop := InNPBQ A (fun x => !L x)

/-- Relativized nondeterministic polynomial space `NPSPACE(A)` with explicit polynomial space
bound `cS * (|x| + 1)^kS` (unrestricted queries, each of length at most the space bound). -/
def InNPSPACE (A : Oracle) (L : Word → Bool) : Prop := ∃ (M : BQMachine) (cS kS : Nat), M.WellFormed ∧
    ∀ x : Word, L x = true ↔ NondetAcceptsSpace M A x (cS * (x.length + 1) ^ kS)

/-- Relativized deterministic polynomial space `PSPACE(A)` (unrestricted queries, each of
length at most `S(|x|)`). -/
def InPSPACE (A : Oracle) (L : Word → Bool) : Prop := ∃ (M : BQMachine) (S : Nat → Nat),
    M.IsDet ∧ M.WellFormed ∧ PolyBound S ∧
    ∀ x : Word, DetHaltsSpace M A x (S x.length) (L x)

/-- Unrelativized `P` (`InP emptyOracle`). -/
abbrev InP0 (L : Word → Bool) : Prop := InP emptyOracle L

/-- Unrelativized `NP` (`InNP emptyOracle`). -/
abbrev InNP0 (L : Word → Bool) : Prop := InNP emptyOracle L

/-- Unrelativized `co-NP` (`InCoNP emptyOracle`). -/
abbrev InCoNP0 (L : Word → Bool) : Prop := InCoNP emptyOracle L

/-- Unrelativized `PSPACE` (`InPSPACE emptyOracle`). -/
abbrev InPSPACE0 (L : Word → Bool) : Prop := InPSPACE emptyOracle L

/-- **`P(A) ⊆ PQUERY(A)`:** every `T`-time deterministic oracle machine uses space `≤ |x| + T(|x|)`
and makes `≤ T(|x|)` oracle queries. -/
theorem inP_subset_inDPBQ {A : Oracle} {L : Word → Bool} (h : InP A L) : InDPBQ A L := by
  obtain ⟨M, T, hDet, hwf, hT, hrun⟩ := h
  refine ⟨M, fun n => n + T n, T, hDet, hwf, polyBound_add polyBound_id hT, hT, ?_⟩; intro x
  obtain ⟨fuel, r, hr, hans, htime⟩ := hrun x; obtain ⟨_, hsp, htr, _⟩ := runDetFuel_bounds hr
  have hinit := M.initCfg_space_le x
  exact ⟨fuel, r, hr, hans, le_trans hsp (Nat.add_le_add hinit htime), le_trans htr htime⟩

/-- **`PQUERY(A) ⊆ NPQUERY(A)`:** every deterministic bounded-query `PSPACE` machine is a
nondeterministic bounded-query `PSPACE` machine. -/
theorem inDPBQ_subset_inNPBQ {A : Oracle} {L : Word → Bool} (h : InDPBQ A L) : InNPBQ A L := by
  obtain ⟨M, S, Q, hDet, hwf, ⟨cS, kS, hS⟩, hQ, hrun⟩ := h
  have hrun' : ∀ x : Word, DetHaltsSpaceQ M A x (cS * (x.length + 1) ^ kS) (Q x.length) (L x) := by
    intro x; obtain ⟨fuel, r, hr, hans, hsp, hq⟩ := hrun x; exact ⟨fuel, r, hr, hans, le_trans hsp (hS x.length), hq⟩
  refine ⟨M, cS, kS, Q, hwf, hQ, ?_, fun x => (detHaltsSpaceQ_iff_nondetAccepts hDet (hrun' x)).symm⟩
  intro x n cEnd tr hpath; obtain ⟨fuel, r, hr, _, _, hq⟩ := hrun' x
  exact le_trans (det_nondetSteps_transcript_le hDet hpath hr) hq

/-- **`PQUERY(A) ⊆ PSPACE(A)`:** dropping the query bound embeds `PQUERY(A)` into `PSPACE(A)`. -/
theorem inDPBQ_subset_inPSPACE {A : Oracle} {L : Word → Bool} (h : InDPBQ A L) : InPSPACE A L := by
  obtain ⟨M, S, Q, hDet, hwf, hS, _, hrun⟩ := h; refine ⟨M, S, hDet, hwf, hS, fun x => ?_⟩
  obtain ⟨fuel, r, hr, hans, hsp, _⟩ := hrun x; exact ⟨fuel, r, hr, hans, hsp⟩

/-- **`NPQUERY(A) ⊆ NPSPACE(A)`:** dropping the query bound embeds `NPQUERY(A)` into `NPSPACE(A)`. -/
theorem inNPBQ_subset_inNPSPACE {A : Oracle} {L : Word → Bool} (h : InNPBQ A L) : InNPSPACE A L := by
  obtain ⟨M, cS, kS, Q, hwf, _, hqAll, hrun⟩ := h; refine ⟨M, cS, kS, hwf, fun x => ?_⟩; rw [hrun x]; constructor
  · intro ⟨n, cEnd, tr, hp, hh, _⟩; exact ⟨n, cEnd, tr, hp, hh⟩
  · intro ⟨n, cEnd, tr, hp, hh⟩; exact ⟨n, cEnd, tr, hp, hh, hqAll x n cEnd tr hp⟩

/-! ### Complement Closure for Deterministic Classes -/

/-- Flip the output bit of a deterministic `BQMachine` by replacing `halt b` with `halt (!b)`
and appending `halt true` at index `M.code.length` (to negate implicit fall-off `halt false`). -/
def flipHaltInstr : Instr → Instr
  | .halt b => .halt (!b)
  | i => i

/-- Deterministic machine recognizing the complement of `M`. -/
def BQMachine.negate (M : BQMachine) : BQMachine := ⟨M.numRegs, M.code.map flipHaltInstr ++ [.halt true]⟩

/-- `M.negate` preserves determinism. -/
theorem BQMachine.negate_isDet {M : BQMachine} (hDet : M.IsDet) : M.negate.IsDet := by
  intro i hi; simp only [BQMachine.negate, List.mem_append, List.mem_map, List.mem_singleton] at hi
  rcases hi with ⟨j, hj, rfl⟩ | rfl
  · cases j <;> simp only [flipHaltInstr]
    all_goals try rfl
    all_goals exact hDet _ hj
  · rfl

/-- `M.negate` preserves well-formedness. -/
theorem BQMachine.negate_wellFormed {M : BQMachine} (hwf : M.WellFormed) : M.negate.WellFormed := by
  refine ⟨hwf.1, ?_, ?_⟩
  · intro i hi; simp only [BQMachine.negate, List.mem_append, List.mem_map, List.mem_singleton] at hi
    rcases hi with ⟨j, hj, rfl⟩ | rfl
    · cases j <;> simp only [flipHaltInstr]
      all_goals try trivial
      all_goals exact hwf.2.1 _ hj
    · trivial
  · intro i hi
    simp only [BQMachine.negate, List.mem_append, List.mem_map, List.mem_singleton,
      List.length_append, List.length_map, List.length_singleton] at hi ⊢
    rcases hi with ⟨j, hj, rfl⟩ | rfl
    · have h := hwf.2.2 j hj; cases j <;> simp [flipHaltInstr, Instr.jumpsLe] at h ⊢ <;> omega
    · trivial

/-- `M.negate` simulates `M` step-for-step with identical time, peak space, and transcript,
and negated Boolean answer. -/
theorem runDetFuel_negate {M : BQMachine} {A : Oracle} {fuel : Nat} {c : Cfg} {r : DetResult}
    (hwf : M.WellFormed) (hpc : c.pc ≤ M.code.length)
    (hr : runDetFuel M A fuel c = some r) :
    runDetFuel M.negate A fuel c = some ⟨!r.ans, r.time, r.peakSpace, r.transcript⟩ := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step A c with
      | branch _ _ _ => simp only [runDetFuel, hstep] at hr; cases hr
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr
          have hstepN : M.negate.step A c = .halt (!ans) := by
            unfold BQMachine.step at hstep ⊢
            cases hi : M.code[c.pc]? with
            | none =>
                rw [hi] at hstep; obtain ⟨rfl⟩ := StepOutcome.halt.inj hstep
                have heq : c.pc = M.code.length := by have hge := List.getElem?_eq_none_iff.mp hi; omega
                simp [BQMachine.negate, heq, execInstr]
            | some i =>
                rw [hi] at hstep
                have hlt : c.pc < M.code.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
                have hi_halt : i = .halt ans := by
                  cases i <;> simp [execInstr] at hstep
                  · split at hstep <;> cases hstep
                  · split at hstep <;> cases hstep
                  · subst hstep; rfl
                subst hi_halt
                have hget : M.negate.code[c.pc]? = some (.halt (!ans)) := by
                  simp only [BQMachine.negate]; rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hi]
                  rfl
                simp [hget, execInstr]
          simp [runDetFuel, hstepN]
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          unfold BQMachine.step at hstep
          cases hi : M.code[c.pc]? with
          | none => rw [hi] at hstep; cases hstep
          | some i =>
              rw [hi] at hstep
              have hlt : c.pc < M.code.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
              have hpc' : c'.pc ≤ M.code.length :=
                execInstr_step1_pc_le hlt (hwf.2.2 i (List.mem_of_getElem? hi)) hstep
              have hnotHalt : flipHaltInstr i = i := by
                cases i <;> simp [flipHaltInstr] at *
                simp [execInstr] at hstep
              have hstepN : M.negate.step A c = .step1 c' dt qOpt := by
                unfold BQMachine.step
                have hget : M.negate.code[c.pc]? = some i := by
                  simp only [BQMachine.negate]; rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hi]
                  simp [hnotHalt]
                rw [hget]; exact hstep
              simp only [runDetFuel, hstepN, ih hpc' hr', Option.map_some]

/-- **`P(A)` is closed under complement.** -/
theorem inP_compl {A : Oracle} {L : Word → Bool} (h : InP A L) : InP A (fun x => !L x) := by
  obtain ⟨M, T, hDet, hwf, hT, hrun⟩ := h
  refine ⟨M.negate, T, M.negate_isDet hDet, M.negate_wellFormed hwf, hT, fun x => ?_⟩
  obtain ⟨fuel, r, hr, hans, htime⟩ := hrun x
  refine ⟨fuel, ⟨!r.ans, r.time, r.peakSpace, r.transcript⟩,
    runDetFuel_negate hwf (Nat.zero_le _) hr, by simp [hans], htime⟩

/-- **`PQUERY(A)` is closed under complement (`PQUERY(A) = co-PQUERY(A)`).** -/
theorem inDPBQ_compl {A : Oracle} {L : Word → Bool} (h : InDPBQ A L) : InDPBQ A (fun x => !L x) := by
  obtain ⟨M, S, Q, hDet, hwf, hS, hQ, hrun⟩ := h
  refine ⟨M.negate, S, Q, M.negate_isDet hDet, M.negate_wellFormed hwf, hS, hQ, fun x => ?_⟩
  obtain ⟨fuel, r, hr, hans, hsp, hq⟩ := hrun x
  refine ⟨fuel, ⟨!r.ans, r.time, r.peakSpace, r.transcript⟩,
    runDetFuel_negate hwf (Nat.zero_le _) hr, by simp [hans], hsp, hq⟩

/-- Complement equivalence for `PQUERY(A)`. -/
theorem inDPBQ_compl_iff (A : Oracle) (L : Word → Bool) : InDPBQ A L ↔ InDPBQ A (fun x => !L x) :=
  ⟨inDPBQ_compl, fun h => by simpa using inDPBQ_compl h⟩

/-- **`PQUERY(A) ⊆ co-NPQUERY(A)`.** -/
theorem inDPBQ_subset_inCoNPBQ {A : Oracle} {L : Word → Bool} (h : InDPBQ A L) : InCoNPBQ A L :=
  inDPBQ_subset_inNPBQ (inDPBQ_compl h)

/-- **`PSPACE(A)` is closed under complement.** -/
theorem inPSPACE_compl {A : Oracle} {L : Word → Bool} (h : InPSPACE A L) : InPSPACE A (fun x => !L x) := by
  obtain ⟨M, S, hDet, hwf, hS, hrun⟩ := h
  refine ⟨M.negate, S, M.negate_isDet hDet, M.negate_wellFormed hwf, hS, fun x => ?_⟩
  obtain ⟨fuel, r, hr, hans, hsp⟩ := hrun x
  refine ⟨fuel, ⟨!r.ans, r.time, r.peakSpace, r.transcript⟩,
    runDetFuel_negate hwf (Nat.zero_le _) hr, by simp [hans], hsp⟩

/-- Complement equivalence for `PSPACE(A)`. -/
theorem inPSPACE_compl_iff (A : Oracle) (L : Word → Bool) : InPSPACE A L ↔ InPSPACE A (fun x => !L x) :=
  ⟨inPSPACE_compl, fun h => by simpa using inPSPACE_compl h⟩

/-- **`PSPACE(A) ⊆ NPSPACE(A)`.** -/
theorem inPSPACE_subset_inNPSPACE {A : Oracle} {L : Word → Bool} (h : InPSPACE A L) : InNPSPACE A L := by
  obtain ⟨M, S, hDet, hwf, ⟨cS, kS, hS⟩, hrun⟩ := h; refine ⟨M, cS, kS, hwf, fun x => ?_⟩
  obtain ⟨fuel, r, hr, hans, hsp⟩ := hrun x
  have hrun' : DetHaltsSpace M A x (cS * (x.length + 1) ^ kS) (L x) := ⟨fuel, r, hr, hans, le_trans hsp (hS x.length)⟩
  exact (detHaltsSpace_iff_nondetAcceptsSpace hDet hrun').symm

/-! ### Empty-Oracle Zero-Query Stripping (`PSPACE(∅) = PQUERY(∅)` & `NPSPACE(∅) = NPQUERY(∅)`) -/

/-- Replace every `query` instruction at index `pc` with `jmp (pc + 1)`, eliminating all oracle
queries without changing behavior on `emptyOracle`. -/
def stripQueriesCode (code : List Instr) : List Instr := code.mapIdx fun pc i => match i with
    | .query _ _ => .jmp (pc + 1)
    | _ => i

/-- Zero-query version of `M` identical in behavior to `M` on `emptyOracle`. -/
def BQMachine.stripQueries (M : BQMachine) : BQMachine := ⟨M.numRegs, stripQueriesCode M.code⟩

/-- `stripQueriesCode` preserves code length. -/
@[simp] theorem stripQueriesCode_length (code : List Instr) :
    (stripQueriesCode code).length = code.length := by
  simp [stripQueriesCode]

/-- `M.stripQueries` preserves determinism. -/
theorem BQMachine.stripQueries_isDet {M : BQMachine} (hDet : M.IsDet) : M.stripQueries.IsDet := by
  intro i hi; simp only [BQMachine.stripQueries, stripQueriesCode, List.mem_iff_getElem] at hi
  obtain ⟨k, hk, rfl⟩ := hi; simp only [List.getElem_mapIdx]
  have hk' : k < M.code.length := by simpa using hk
  have hmem : M.code[k]'hk' ∈ M.code := List.getElem_mem hk'; cases h : M.code[k]'hk' <;> try rfl
  rw [h] at hmem; exact hDet _ hmem

/-- `M.stripQueries` preserves well-formedness. -/
theorem BQMachine.stripQueries_wellFormed {M : BQMachine} (hwf : M.WellFormed) : M.stripQueries.WellFormed := by
  refine ⟨hwf.1, ?_, ?_⟩
  · intro i hi; simp only [BQMachine.stripQueries, stripQueriesCode, List.mem_iff_getElem] at hi
    obtain ⟨k, hk, rfl⟩ := hi; simp only [List.getElem_mapIdx]
    have hk' : k < M.code.length := by simpa using hk
    have hmem : M.code[k]'hk' ∈ M.code := List.getElem_mem hk'; cases h : M.code[k]'hk' <;> try trivial
    all_goals (rw [h] at hmem; exact hwf.2.1 _ hmem)
  · intro i hi; simp only [BQMachine.stripQueries, stripQueriesCode, List.mem_iff_getElem] at hi
    obtain ⟨k, hk, rfl⟩ := hi; simp only [List.getElem_mapIdx]
    have hlen : M.stripQueries.code.length = M.code.length := stripQueriesCode_length M.code; rw [hlen]
    have hk' : k < M.code.length := by simpa using hk
    have hmem : M.code[k]'hk' ∈ M.code := List.getElem_mem hk'
    cases h : M.code[k]'hk' with
    | query _ _ => simp [Instr.jumpsLe]; omega
    | _ => rw [h] at hmem; exact hwf.2.2 _ hmem

/-- Lookup lemma for `M.stripQueries.code`. -/
theorem stripQueries_getElem? (M : BQMachine) (pc : Nat) : M.stripQueries.code[pc]? =
      (M.code[pc]?).map fun i => match i with | .query _ _ => .jmp (pc + 1) | _ => i := by
  by_cases hlt : pc < M.code.length
  · have hlt' : pc < M.stripQueries.code.length := by simp [BQMachine.stripQueries, hlt]
    rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt]; simp [BQMachine.stripQueries, stripQueriesCode]
  · have hge : M.code.length ≤ pc := Nat.not_lt.mp hlt
    rw [List.getElem?_eq_none (by simp [BQMachine.stripQueries, hge]), List.getElem?_eq_none hge]; rfl

/-- Non-query instructions never emit an oracle query entry on `step1`. -/
theorem execInstr_nonQuery_qOpt_none {i : Instr} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (hnq : ∀ q t, i ≠ .query q t)
    (h : execInstr i A c = .step1 c' dt qOpt) : qOpt = none := by
  cases i with
  | query q t => exact absurd rfl (hnq q t)
  | pop _ _ =>
      simp only [execInstr] at h; split at h <;> simp only [StepOutcome.step1.injEq] at h <;> exact h.2.2.symm
  | unpair _ _ _ _ =>
      simp only [execInstr] at h; split at h <;> simp only [StepOutcome.step1.injEq] at h <;> exact h.2.2.symm
  | nondet _ => simp [execInstr] at h
  | halt _ => simp [execInstr] at h
  | _ => simp only [execInstr, StepOutcome.step1.injEq] at h; exact h.2.2.symm

/-- Single-step correspondence between `M` on `emptyOracle` and `M.stripQueries` on any oracle `A`:
every `step1` becomes a query-free `step1` with identical next configuration and `dt`. -/
theorem step_stripQueries_step1 {M : BQMachine} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (h : M.step emptyOracle c = .step1 c' dt qOpt) :
    M.stripQueries.step A c = .step1 c' dt none := by
  unfold BQMachine.step at h ⊢; rw [stripQueries_getElem?]
  cases hi : M.code[c.pc]? with
  | none => rw [hi] at h; cases h
  | some i =>
      rw [hi] at h; simp only [Option.map_some]
      cases i with
      | query qReg tgt =>
          simp only [execInstr, emptyOracle, Bool.false_eq_true, ↓reduceIte, StepOutcome.step1.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl
      | _ => have hq := execInstr_nonQuery_qOpt_none (by intro _ _ he; cases he) h; subst hq; exact h

/-- Single-step branch correspondence for `M.stripQueries`. -/
theorem step_stripQueries_branch {M : BQMachine} {A : Oracle} {c c1 c2 : Cfg} {dt : Nat}
    (h : M.step emptyOracle c = .branch c1 c2 dt) :
    M.stripQueries.step A c = .branch c1 c2 dt := by
  unfold BQMachine.step at h ⊢; rw [stripQueries_getElem?]
  cases hi : M.code[c.pc]? with
  | none => rw [hi] at h; cases h
  | some i =>
      rw [hi] at h; simp only [Option.map_some]
      cases i with
      | query _ _ => simp [execInstr] at h
      | _ => exact h

/-- Single-step halt correspondence for `M.stripQueries`. -/
theorem step_stripQueries_halt {M : BQMachine} {A : Oracle} {c : Cfg} {ans : Bool}
    (h : M.step emptyOracle c = .halt ans) :
    M.stripQueries.step A c = .halt ans := by
  unfold BQMachine.step at h ⊢; rw [stripQueries_getElem?]
  cases hi : M.code[c.pc]? with
  | none => rw [hi] at h; exact h
  | some i =>
      rw [hi] at h; simp only [Option.map_some]
      cases i with
      | query _ _ => simp [execInstr] at h
      | _ => exact h

/-- Inverse single-step correspondence: any step of `M.stripQueries` comes from `M` on
`emptyOracle`. -/
theorem step_of_stripQueries_step1 {M : BQMachine} {A : Oracle} {c c' : Cfg} {dt : Nat} {qOpt : Option (Word × Bool)}
    (h : M.stripQueries.step A c = .step1 c' dt qOpt) :
    qOpt = none ∧ ∃ qOpt0, M.step emptyOracle c = .step1 c' dt qOpt0 := by
  unfold BQMachine.step at h ⊢; rw [stripQueries_getElem?] at h
  cases hi : M.code[c.pc]? with
  | none => rw [hi] at h; cases h
  | some i =>
      rw [hi] at h; simp only [Option.map_some] at h
      cases i with
      | query qReg tgt =>
          simp only [execInstr, StepOutcome.step1.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, some (getReg c.regs qReg, false), by simp [execInstr, emptyOracle]⟩
      | _ => have hq := execInstr_nonQuery_qOpt_none (by intro _ _ he; cases he) h; exact ⟨hq, qOpt, h⟩

/-- `M.stripQueries` reproduces `M` on `emptyOracle` with an empty query transcript. -/
theorem runDetFuel_stripQueries {M : BQMachine} {A : Oracle} {fuel : Nat} {c : Cfg} {r : DetResult}
    (hr : runDetFuel M emptyOracle fuel c = some r) :
    runDetFuel M.stripQueries A fuel c = some ⟨r.ans, r.time, r.peakSpace, []⟩ := by
  induction fuel generalizing c r with
  | zero => cases hr
  | succ fuel ih =>
      cases hstep : M.step emptyOracle c with
      | branch _ _ _ => simp only [runDetFuel, hstep] at hr; cases hr
      | halt ans =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨rfl⟩ := Option.some.inj hr
          simp [runDetFuel, step_stripQueries_halt hstep]
      | step1 c' dt qOpt =>
          simp only [runDetFuel, hstep] at hr; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
          simp only [runDetFuel, step_stripQueries_step1 hstep, ih hr', Option.map_some, optCons_none]

/-- `NondetSteps` simulation on `M.stripQueries`: every path of `M` on `emptyOracle` yields a
zero-query path of `M.stripQueries` on any oracle `A`. -/
theorem nondetSteps_stripQueries {M : BQMachine} {A : Oracle} {S n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M emptyOracle S n c₁ c₂ tr) :
    NondetSteps M.stripQueries A S n c₁ c₂ [] := by
  induction h with
  | refl hc => exact .refl hc
  | step1 hc hstep _ ih => exact .step1 hc (step_stripQueries_step1 hstep) ih
  | branchLeft hc hstep _ ih => exact .branchLeft hc (step_stripQueries_branch hstep) ih
  | branchRight hc hstep _ ih => exact .branchRight hc (step_stripQueries_branch hstep) ih

/-- Every `NondetSteps` path of `M.stripQueries` makes zero queries and lifts back to `M` on
`emptyOracle`. -/
theorem nondetSteps_of_stripQueries {M : BQMachine} {A : Oracle} {S n : Nat} {c₁ c₂ : Cfg} {tr : List (Word × Bool)}
    (h : NondetSteps M.stripQueries A S n c₁ c₂ tr) :
    tr = [] ∧ ∃ tr0, NondetSteps M emptyOracle S n c₁ c₂ tr0 := by
  induction h with
  | refl hc => exact ⟨rfl, [], .refl hc⟩
  | step1 hc hstep _ ih =>
      obtain ⟨rfl, tr0, hp0⟩ := ih; obtain ⟨rfl, qOpt0, hstep0⟩ := step_of_stripQueries_step1 hstep
      exact ⟨rfl, optCons qOpt0 tr0, .step1 hc hstep0 hp0⟩
  | @branchLeft n c c1 c2 cEnd dt tr hc hstep _ ih =>
      obtain ⟨rfl, tr0, hp0⟩ := ih
      have hstep0 : M.step emptyOracle c = .branch c1 c2 dt := by
        unfold BQMachine.step at hstep ⊢; rw [stripQueries_getElem?] at hstep
        cases hi : M.code[c.pc]? with
        | none => rw [hi] at hstep; cases hstep
        | some i =>
            rw [hi] at hstep; simp only [Option.map_some] at hstep
            cases i with
            | query _ _ => simp [execInstr] at hstep
            | _ => exact hstep
      exact ⟨rfl, tr0, .branchLeft hc hstep0 hp0⟩
  | @branchRight n c c1 c2 cEnd dt tr hc hstep _ ih =>
      obtain ⟨rfl, tr0, hp0⟩ := ih
      have hstep0 : M.step emptyOracle c = .branch c1 c2 dt := by
        unfold BQMachine.step at hstep ⊢; rw [stripQueries_getElem?] at hstep
        cases hi : M.code[c.pc]? with
        | none => rw [hi] at hstep; cases hstep
        | some i =>
            rw [hi] at hstep; simp only [Option.map_some] at hstep
            cases i with
            | query _ _ => simp [execInstr] at hstep
            | _ => exact hstep
      exact ⟨rfl, tr0, .branchRight hc hstep0 hp0⟩

/-- **`PSPACE(∅) = PQUERY(∅)`:** at the empty oracle, every `PSPACE` machine can be stripped
to zero queries without changing its language or space bound. -/
theorem inPSPACE0_iff_inDPBQ0 (L : Word → Bool) : InPSPACE emptyOracle L ↔ InDPBQ emptyOracle L := by
  constructor
  · intro ⟨M, S, hDet, hwf, hS, hrun⟩
    refine ⟨M.stripQueries, S, fun _ => 0, M.stripQueries_isDet hDet,
      M.stripQueries_wellFormed hwf, hS, polyBound_const 0, fun x => ?_⟩
    obtain ⟨fuel, r, hr, hans, hsp⟩ := hrun x
    exact ⟨fuel, ⟨r.ans, r.time, r.peakSpace, []⟩, runDetFuel_stripQueries hr, hans, hsp, le_rfl⟩
  · exact inDPBQ_subset_inPSPACE

/-- **`NPSPACE(∅) = NPQUERY(∅)`:** at the empty oracle, every `NPSPACE` machine can be stripped
to zero queries without changing its language or space bound. -/
theorem inNPSPACE0_iff_inNPBQ0 (L : Word → Bool) : InNPSPACE emptyOracle L ↔ InNPBQ emptyOracle L := by
  constructor
  · intro ⟨M, cS, kS, hwf, hrun⟩
    refine ⟨M.stripQueries, cS, kS, fun _ => 0, M.stripQueries_wellFormed hwf, polyBound_const 0, ?_, fun x => ?_⟩
    · intro x n cEnd tr hp; obtain ⟨rfl, _⟩ := nondetSteps_of_stripQueries hp; exact le_rfl
    · rw [hrun x]; constructor
      · intro ⟨n, cEnd, tr, hp, hh⟩
        exact ⟨n, cEnd, [], nondetSteps_stripQueries hp, step_stripQueries_halt hh, le_rfl⟩
      · intro ⟨n, cEnd, tr, hp, hh, _⟩; obtain ⟨_, tr0, hp0⟩ := nondetSteps_of_stripQueries hp
        have hh0 : M.step emptyOracle cEnd = .halt true := by
          unfold BQMachine.step at hh ⊢; rw [stripQueries_getElem?] at hh
          cases hi : M.code[cEnd.pc]? with
          | none => rw [hi] at hh; exact hh
          | some i =>
              rw [hi] at hh; simp only [Option.map_some] at hh
              cases i with
              | query _ _ => simp [execInstr] at hh
              | _ => exact hh
        exact ⟨n, cEnd, tr0, hp0, hh0⟩
  · exact inNPBQ_subset_inNPSPACE

/-! ### Space Accounting and Fixed-Stride Slot Helpers -/

/-- Exact `regsSpace` decomposition into the sum of register lengths across `List.range l.length`. -/
theorem regsSpace_eq_foldl (l : List Word) :
    regsSpace l = (List.range l.length).foldl (fun acc r => acc + (getReg l r).length) 0 := by
  have hgen : ∀ (ls : List Word) (acc : Nat),
      (List.range ls.length).foldl (fun a r => a + (getReg ls r).length) acc = acc + regsSpace ls := by
    intro ls
    induction ls with
    | nil => intro acc; simp [regsSpace]
    | cons hd tl ih =>
        intro acc; rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        simp only [getReg, List.getD_cons_zero, List.getD_cons_succ]; have h := ih (acc + hd.length)
        simp only [getReg] at h; rw [h]; change acc + hd.length + regsSpace tl = acc + (hd.length + regsSpace tl)
        omega
  simpa using (hgen l 0).symm

/-- Splitting a `List.range (a + b)` sum into `[0, a)` plus `[a, a + b)`. -/
theorem foldl_range_add (a b : Nat) (f : Nat → Nat) : (List.range (a + b)).foldl (fun acc r => acc + f r) 0 =
    (List.range a).foldl (fun acc r => acc + f r) 0 +
    (List.range b).foldl (fun acc r => acc + f (a + r)) 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      omega

/-- Congruence for `List.range n` sums. -/
theorem foldl_range_congr (n : Nat) (f g : Nat → Nat) (hfg : ∀ r < n, f r = g r) :
    (List.range n).foldl (fun acc r => acc + f r) 0 =
    (List.range n).foldl (fun acc r => acc + g r) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (fun r hr => hfg r (by omega)), hfg n (by omega)]

/-- Sum of an all-zero function over `List.range n` is `0`. -/
theorem foldl_range_zero (n : Nat) (f : Nat → Nat) (hf : ∀ r < n, f r = 0) :
    (List.range n).foldl (fun acc r => acc + f r) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (fun r hr => hf r (by omega)), hf n (by omega)]

/-- Register-prefix correspondence: `regs'` extends `regsM` (of length `R`) with extra registers
at indices `≥ R` without modifying registers `0 .. R - 1`. -/
def RegExtends (R : Nat) (regsM regs' : List Word) : Prop :=
  regsM.length = R ∧ R ≤ regs'.length ∧ ∀ r < R, getReg regs' r = getReg regsM r

/-- Updating a register `d < R` in both `regsM` and `regs'` preserves `RegExtends R` and leaves
all extension registers `r ≥ R` untouched. -/
theorem regExtends_setReg {R : Nat} {regsM regs' : List Word} (hm : RegExtends R regsM regs')
    {d : Nat} (hd : d < R) (w : Word) :
    RegExtends R (setReg regsM d w) (setReg regs' d w) ∧
    (∀ r, R ≤ r → getReg (setReg regs' d w) r = getReg regs' r) := by
  refine ⟨⟨by simp [hm.1], by simp [hm.2.1], fun r hr => ?_⟩, fun r hr => getReg_setReg_ne (by omega) w⟩
  by_cases heq : r = d
  · subst heq; have h1 := hm.1; have h2 := hm.2.1; rw [getReg_setReg_self (by omega), getReg_setReg_self (by omega)]
  · rw [getReg_setReg_ne (Ne.symm heq), getReg_setReg_ne (Ne.symm heq)]; exact hm.2.2 r hr

/-- Scale every jump target in an instruction by fixed stride `stride` and base offset `baseOff`. -/
def scaleShiftJumps (baseOff stride : Nat) : Instr → Instr
  | .jz r t => .jz r (baseOff + stride * t)
  | .jtrue r t => .jtrue r (baseOff + stride * t)
  | .jmp t => .jmp (baseOff + stride * t)
  | .query q t => .query q (baseOff + stride * t)
  | .nondet t => .nondet (baseOff + stride * t)
  | i => i

/-- `scaleShiftJumps` preserves determinism. -/
theorem scaleShiftJumps_isNondet (baseOff stride : Nat) (i : Instr) :
    (scaleShiftJumps baseOff stride i).isNondet = i.isNondet := by
  cases i <;> rfl

/-- `scaleShiftJumps` preserves `regsBelow`. -/
theorem scaleShiftJumps_regsBelow {R : Nat} (baseOff stride : Nat) {i : Instr} (h : i.regsBelow R) :
    (scaleShiftJumps baseOff stride i).regsBelow R := by
  cases i <;> exact h

/-- `scaleShiftJumps` maps `jumpsLe L` to `jumpsLe (baseOff + stride * L)`. -/
theorem scaleShiftJumps_jumpsLe {L : Nat} (baseOff stride : Nat) {i : Instr} (h : i.jumpsLe L) :
    (scaleShiftJumps baseOff stride i).jumpsLe (baseOff + stride * L) := by
  cases i <;> simp [scaleShiftJumps, Instr.jumpsLe] at h ⊢
  all_goals exact Nat.mul_le_mul_left stride h

/-- Exact length of `compile off (.subCall sub base arg ret)`. -/
theorem compile_subCall_length (off : Nat) (sub : BQMachine) (base arg ret : Nat) :
    (compile off (.subCall sub base arg ret)).length = 3 * sub.numRegs + sub.code.length + 7 := by
  simp only [compile, List.length_append, clearRangeCode_length, List.length_cons, List.length_nil, List.length_map]
  omega

/-- Generic fixed-stride slot-list length lemma. -/
theorem flatten_mapIdx_fixed_length {α β : Type} (l : List α) (stride : Nat)
    (f : Nat → α → List β) (hf : ∀ pc a, (f pc a).length = stride) :
    (l.mapIdx f).flatten.length = l.length * stride := by
  have hgen : ∀ (xs : List α) (k : Nat),
      (xs.mapIdx (fun idx a => f (k + idx) a)).flatten.length = xs.length * stride := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro k
        simp only [List.mapIdx_cons, List.flatten_cons, List.length_append, hf, List.length_cons, Nat.succ_mul]
        have hshift : tl.mapIdx (fun idx a => f (k + (idx + 1)) a) =
            tl.mapIdx (fun idx a => f ((k + 1) + idx) a) := by
          congr 1; funext idx a; congr 1; omega
        rw [hshift, ih (k + 1)]; omega
  simpa using hgen l 0

/-- Generic `SliceAt` for fixed-stride slot lists placed after a prefix of length `baseOff`. -/
theorem sliceAt_fixed_slot (pre : List Instr) (l : List Instr) (stride : Nat)
    (f : Nat → Instr → List Instr) (hf : ∀ pc a, (f pc a).length = stride)
    {pc : Nat} (hpc : pc < l.length) (suf : List Instr) :
    SliceAt (pre ++ (l.mapIdx f).flatten ++ suf) (f pc (l[pc]'hpc)) (pre.length + stride * pc) := by
  have hgen : ∀ (xs : List Instr) (k p : Nat) (hp : p < xs.length),
      SliceAt (xs.mapIdx (fun idx a => f (k + idx) a)).flatten
        (f (k + p) (xs[p]'hp)) (stride * p) := by
    intro xs
    induction xs with
    | nil => intro _ _ hp; cases hp
    | cons hd tl ih =>
        intro k p hp
        cases p with
        | zero =>
            intro j hj
            simp only [List.mapIdx_cons, List.flatten_cons, Nat.mul_zero, Nat.zero_add,
              Nat.add_zero, List.getElem_cons_zero] at hj ⊢
            rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
        | succ p' =>
            intro j hj; simp only [List.mapIdx_cons, List.flatten_cons, List.getElem_cons_succ]
            have hle : (f (k + 0) hd).length ≤ stride * (p' + 1) + j := by rw [hf, Nat.mul_succ]; omega
            rw [List.getElem?_append_right hle, hf]
            have hsub : stride * (p' + 1) + j - stride = stride * p' + j := by rw [Nat.mul_succ]; omega
            rw [hsub]
            have hshift : tl.mapIdx (fun idx a => f (k + (idx + 1)) a) =
                tl.mapIdx (fun idx a => f ((k + 1) + idx) a) := by
              congr 1; funext idx a; congr 1; omega
            rw [hshift]
            have hrec := ih (k + 1) p' (by simp at hp; omega) j
              (by simpa [Nat.add_assoc, Nat.add_comm 1 p'] using hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 p'] using hrec
  intro j hj; have hmid := hgen l 0 pc hpc j (by simpa using hj)
  have hflat : (l.mapIdx f).flatten.length = l.length * stride := flatten_mapIdx_fixed_length l stride f hf
  have hlt : stride * pc + j < (l.mapIdx f).flatten.length := by
    rw [hflat, Nat.mul_comm l.length stride]
    have hj' : j < stride := by rwa [hf] at hj
    have hmul : stride * (pc + 1) ≤ stride * l.length := Nat.mul_le_mul_left stride (by omega)
    rw [Nat.mul_succ] at hmul; omega
  rw [List.append_assoc, List.getElem?_append_right (by omega : pre.length ≤ pre.length + stride * pc + j)]
  have hsub : pre.length + stride * pc + j - pre.length = stride * pc + j := by omega
  rw [hsub, List.getElem?_append_left hlt]; simpa using hmid

/-- Exact space accounting identity for `setReg`. -/
theorem regsSpace_setReg_eq_sub_add (regs : List Word) (r : Nat) (w : Word) (hr : r < regs.length) :
    regsSpace (setReg regs r w) + (getReg regs r).length = regsSpace regs + w.length := by
  induction regs generalizing r with
  | nil => cases hr
  | cons hd tl ih =>
      cases r with
      | zero =>
          simp only [setReg, getReg, List.set_cons_zero, List.getD_cons_zero, regsSpace, List.map_cons, List.sum_cons]
          omega
      | succ r =>
          simp only [setReg, getReg, List.set_cons_succ, List.getD_cons_succ, regsSpace, List.map_cons, List.sum_cons]
          have h := ih r (by simpa using hr); simp only [setReg, getReg, regsSpace] at h; omega

/-- Pointwise length monotonicity for `regsSpace`. -/
theorem regsSpace_le_of_pointwise {r1 r2 : List Word} (hlen : r1.length = r2.length)
    (h : ∀ i < r2.length, (getReg r1 i).length ≤ (getReg r2 i).length) :
    regsSpace r1 ≤ regsSpace r2 := by
  rw [regsSpace_eq_foldl, regsSpace_eq_foldl, hlen]
  have aux : ∀ m, m ≤ r2.length → (List.range m).foldl (fun acc i => acc + (getReg r1 i).length) 0 ≤
      (List.range m).foldl (fun acc i => acc + (getReg r2 i).length) 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        have h1 := ih (by omega); have h2 := h m (by omega); omega
  exact aux r2.length le_rfl

/-- Pointwise bound with one distinguished register `d` allowed extra length `B`. -/
theorem regsSpace_le_of_pointwise_one {r1 r2 : List Word} {d B : Nat} (hlen : r1.length = r2.length)
    (hd : (getReg r1 d).length ≤ (getReg r2 d).length + B)
    (hoth : ∀ i < r2.length, i ≠ d → (getReg r1 i).length ≤ (getReg r2 i).length) :
    regsSpace r1 ≤ regsSpace r2 + B := by
  rw [regsSpace_eq_foldl, regsSpace_eq_foldl, hlen]
  have aux : ∀ m, m ≤ r2.length → (List.range m).foldl (fun acc i => acc + (getReg r1 i).length) 0 ≤
      (List.range m).foldl (fun acc i => acc + (getReg r2 i).length) 0 +
        (if d < m then B else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        have h1 := ih (by omega)
        by_cases hmd : m = d
        · subst hmd; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self] at h1 ⊢; omega
        · have h2 := hoth m (by omega) hmd; split_ifs at h1 ⊢ <;> omega
  have h := aux r2.length le_rfl; split_ifs at h <;> omega

/-- Exact initial space of `initRegs` when `1 ≤ numRegs`. -/
theorem regsSpace_initRegs_eq {numRegs : Nat} (h : 1 ≤ numRegs) (x : Word) :
    regsSpace (initRegs numRegs x) = x.length := by
  cases numRegs with
  | zero => omega
  | succ k => simp [initRegs, List.replicate_succ, setReg, regsSpace]

/-- Every `NondetSteps` path begins at a configuration within space `S`. -/
theorem nondetSteps_start_space_le {M : BQMachine} {A : Oracle} {S n : Nat}
    {c0 cEnd : Cfg} {tr : List (Word × Bool)} (h : NondetSteps M A S n c0 cEnd tr) :
    c0.space ≤ S := by
  cases h with
  | refl hc => exact hc
  | step1 hc _ _ => exact hc
  | branchLeft hc _ _ => exact hc
  | branchRight hc _ _ => exact hc

/-! ## Section 1: Compositional `SProg` Rules & Verified Big-Step Evaluator (`evalSProg`) -/

/-- Auxiliary: `DetReach` endpoint space is bounded by peak space. -/
theorem DetReach.end_space_le {M : BQMachine} {A : Oracle} {c₁ c₂ : Cfg}
    {t s : Nat} {tr : List (Word × Bool)} (h : DetReach M A c₁ c₂ t s tr) :
    c₂.space ≤ s := by
  induction h with
  | refl _ => exact le_rfl
  | step _ _ ih => exact le_trans ih (le_max_right _ _)

/-- Auxiliary: `DetReach` preserves register-bank length. -/
theorem DetReach.regs_length {M : BQMachine} {A : Oracle} {c₁ c₂ : Cfg}
    {t s : Nat} {tr : List (Word × Bool)} (h : DetReach M A c₁ c₂ t s tr) :
    c₂.regs.length = c₁.regs.length := by
  induction h with
  | refl _ => rfl
  | @step c c' cEnd dt t s qOpt tr hstep _ ih =>
      rw [ih]; unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i => rw [hi] at hstep; exact execInstr_step1_regs_length hstep

/-- Compositional rule for `SProg.skip`. -/
theorem detReach_skip {M : BQMachine} {A : Oracle} {off : Nat} (regs : List Word) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off .skip).length, regs⟩ 0 (regsSpace regs) [] := by
  simpa [compile, Cfg.space] using DetReach.refl (M := M) (A := A) ⟨off, regs⟩

/-- Compositional rule for `SProg.seq`. -/
theorem detReach_seq {M : BQMachine} {A : Oracle} {off : Nat} {p1 p2 : SProg}
    {regs regs1 regs2 : List Word} {t1 t2 s1 s2 : Nat} {tr1 tr2 : List (Word × Bool)}
    (h1 : DetReach M A ⟨off, regs⟩ ⟨off + (compile off p1).length, regs1⟩ t1 s1 tr1)
    (h2 : DetReach M A ⟨off + (compile off p1).length, regs1⟩
      ⟨off + (compile off p1).length + (compile (off + (compile off p1).length) p2).length, regs2⟩
      t2 s2 tr2) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.seq p1 p2)).length, regs2⟩
      (t1 + t2) (max s1 s2) (tr1 ++ tr2) := by
  have hlen : off + (compile off (.seq p1 p2)).length =
      off + (compile off p1).length + (compile (off + (compile off p1).length) p2).length := by
    simp [compile]; omega
  rw [hlen]; exact h1.trans h2

/-- Left slice projection for `SProg.seq`. -/
theorem sliceAt_seq_left {code : List Instr} {off : Nat} {p1 p2 : SProg}
    (h : SliceAt code (compile off (.seq p1 p2)) off) :
    SliceAt code (compile off p1) off := h.left

/-- Right slice projection for `SProg.seq`. -/
theorem sliceAt_seq_right {code : List Instr} {off : Nat} {p1 p2 : SProg}
    (h : SliceAt code (compile off (.seq p1 p2)) off) :
    SliceAt code (compile (off + (compile off p1).length) p2) (off + (compile off p1).length) :=
  h.right

/-- Compositional rule for `SProg.ifEmpty` on the empty branch. -/
theorem detReach_ifEmpty_true {M : BQMachine} {A : Oracle} {off r : Nat} {pE pNE : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.ifEmpty r pE pNE)) off)
    (hempty : getReg regs r = [])
    (hE : let eOff := off + 1 + (compile (off + 1) pNE).length + 1
      DetReach M A ⟨eOff, regs⟩ ⟨eOff + (compile eOff pE).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.ifEmpty r pE pNE)).length, regs'⟩
      (1 + t) (max (regsSpace regs) s) tr := by
  simp only [compile] at hslice ⊢; set cNE := compile (off + 1) pNE; set eOff := off + 1 + cNE.length + 1
  set cE := compile eOff pE; have hJ : M.code[off]? = some (.jz r eOff) := hslice.left.left.left.single
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨eOff, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl; simpa [Cfg.space, hempty] using hs
  have hlen : off + ([Instr.jz r eOff] ++ cNE ++ [Instr.jmp (eOff + cE.length)] ++ cE).length = eOff + cE.length := by
    simp [eOff]; omega
  rw [hlen]; simpa using hstep1.trans hE

/-- Compositional rule for `SProg.ifEmpty` on the non-empty branch. -/
theorem detReach_ifEmpty_false {M : BQMachine} {A : Oracle} {off r : Nat} {pE pNE : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.ifEmpty r pE pNE)) off)
    (hne : getReg regs r ≠ [])
    (hNE : DetReach M A ⟨off + 1, regs⟩ ⟨off + 1 + (compile (off + 1) pNE).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.ifEmpty r pE pNE)).length, regs'⟩
      (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr := by
  simp only [compile] at hslice ⊢; set cNE := compile (off + 1) pNE; set eOff := off + 1 + cNE.length + 1
  set cE := compile eOff pE; have hJ : M.code[off]? = some (.jz r eOff) := hslice.left.left.left.single
  have hJmp : M.code[off + 1 + cNE.length]? = some (.jmp (eOff + cE.length)) := by
    have h := hslice.left.right.single
    have hidx : off + (1 + cNE.length) = off + (cNE.length + 1) := by omega
    simpa [List.length_append, Nat.add_assoc, hidx] using h
  have hne' : (getReg regs r).isEmpty = false := by
    cases h : getReg regs r with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl; simpa [Cfg.space, hne'] using hs
  have hstep2 : DetReach M A ⟨off + 1 + cNE.length, regs'⟩ ⟨eOff + cE.length, regs'⟩ 1 (regsSpace regs') [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 1 + cNE.length, regs'⟩) hJmp rfl
    simpa [Cfg.space] using hs
  have hlen : off + ([Instr.jz r eOff] ++ cNE ++ [Instr.jmp (eOff + cE.length)] ++ cE).length = eOff + cE.length := by
    simp [eOff]; omega
  rw [hlen]; simpa using (hstep1.trans hNE).trans hstep2

/-- Compositional rule for `SProg.ifHead` when `getReg regs r` starts with `true`. -/
theorem detReach_ifHead_true {M : BQMachine} {A : Oracle} {off r : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.ifHead r pT pF)) off)
    (htrue : ∃ rest, getReg regs r = true :: rest)
    (hT : let tOff := off + 1 + (compile (off + 1) pF).length + 1
      DetReach M A ⟨tOff, regs⟩ ⟨tOff + (compile tOff pT).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.ifHead r pT pF)).length, regs'⟩
      (1 + t) (max (regsSpace regs) s) tr := by
  simp only [compile] at hslice ⊢; set cF := compile (off + 1) pF; set tOff := off + 1 + cF.length + 1
  set cT := compile tOff pT; have hJ : M.code[off]? = some (.jtrue r tOff) := hslice.left.left.left.single
  obtain ⟨rest, hrest⟩ := htrue
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨tOff, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl; simpa [Cfg.space, hrest] using hs
  have hlen : off + ([Instr.jtrue r tOff] ++ cF ++ [Instr.jmp (tOff + cT.length)] ++ cT).length =
      tOff + cT.length := by
    simp [tOff]; omega
  rw [hlen]; simpa using hstep1.trans hT

/-- Compositional rule for `SProg.ifHead` when `getReg regs r` does not start with `true`. -/
theorem detReach_ifHead_false {M : BQMachine} {A : Oracle} {off r : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.ifHead r pT pF)) off)
    (hfalse : getReg regs r = [] ∨ ∃ rest, getReg regs r = false :: rest)
    (hF : DetReach M A ⟨off + 1, regs⟩ ⟨off + 1 + (compile (off + 1) pF).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.ifHead r pT pF)).length, regs'⟩
      (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr := by
  simp only [compile] at hslice ⊢; set cF := compile (off + 1) pF; set tOff := off + 1 + cF.length + 1
  set cT := compile tOff pT; have hJ : M.code[off]? = some (.jtrue r tOff) := hslice.left.left.left.single
  have hJmp : M.code[off + 1 + cF.length]? = some (.jmp (tOff + cT.length)) := by
    have h := hslice.left.right.single
    have hidx : off + (1 + cF.length) = off + (cF.length + 1) := by omega
    simpa [List.length_append, Nat.add_assoc, hidx] using h
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
    rcases hfalse with h0 | ⟨rest, h0⟩ <;> simpa [Cfg.space, h0] using hs
  have hstep2 : DetReach M A ⟨off + 1 + cF.length, regs'⟩ ⟨tOff + cT.length, regs'⟩ 1 (regsSpace regs') [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 1 + cF.length, regs'⟩) hJmp rfl
    simpa [Cfg.space] using hs
  have hlen : off + ([Instr.jtrue r tOff] ++ cF ++ [Instr.jmp (tOff + cT.length)] ++ cT).length =
      tOff + cT.length := by
    simp [tOff]; omega
  rw [hlen]; simpa using (hstep1.trans hF).trans hstep2

/-- Compositional rule for `SProg.whileNonEmpty` exit. -/
theorem detReach_whileNonEmpty_exit {M : BQMachine} {A : Oracle} {off r : Nat} {body : SProg} {regs : List Word}
    (hslice : SliceAt M.code (compile off (.whileNonEmpty r body)) off)
    (hempty : getReg regs r = []) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.whileNonEmpty r body)).length, regs⟩
      1 (regsSpace regs) [] := by
  simp only [compile] at hslice ⊢; set cB := compile (off + 1) body
  have hJ : M.code[off]? = some (.jz r (off + 1 + cB.length + 1)) := hslice.left.left.single
  have hlen : off + ([Instr.jz r (off + 1 + cB.length + 1)] ++ cB ++ [Instr.jmp off]).length =
      off + 1 + cB.length + 1 := by
    simp; omega
  rw [hlen]; have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl
  simpa [Cfg.space, hempty] using hs

/-- Compositional rule for one iteration of `SProg.whileNonEmpty`. -/
theorem detReach_whileNonEmpty_step {M : BQMachine} {A : Oracle} {off r : Nat} {body : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.whileNonEmpty r body)) off)
    (hne : getReg regs r ≠ [])
    (hbody : DetReach M A ⟨off + 1, regs⟩ ⟨off + 1 + (compile (off + 1) body).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off, regs'⟩
      (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr := by
  simp only [compile] at hslice; set cB := compile (off + 1) body
  have hJ : M.code[off]? = some (.jz r (off + 1 + cB.length + 1)) := hslice.left.left.single
  have hJmp : M.code[off + 1 + cB.length]? = some (.jmp off) := by
    have h := hslice.right.single
    have hidx : off + (1 + cB.length) = off + (cB.length + 1) := by omega
    simpa [List.length_append, Nat.add_assoc, hidx] using h
  have hne' : (getReg regs r).isEmpty = false := by
    cases h : getReg regs r with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ rfl; simpa [Cfg.space, hne'] using hs
  have hstep2 : DetReach M A ⟨off + 1 + cB.length, regs'⟩ ⟨off, regs'⟩ 1 (regsSpace regs') [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 1 + cB.length, regs'⟩) hJmp rfl
    simpa [Cfg.space] using hs
  simpa using (hstep1.trans hbody).trans hstep2

/-- Compositional rule for `SProg.whileTrue` exit (head is not `true`). -/
theorem detReach_whileTrue_exit {M : BQMachine} {A : Oracle} {off r : Nat} {body : SProg} {regs : List Word}
    (hslice : SliceAt M.code (compile off (.whileTrue r body)) off)
    (hfalse : getReg regs r = [] ∨ ∃ rest, getReg regs r = false :: rest) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.whileTrue r body)).length, regs⟩
      2 (regsSpace regs) [] := by
  simp only [compile] at hslice ⊢; set cB := compile (off + 2) body
  have hJ1 : M.code[off]? = some (.jtrue r (off + 2)) := by
    have h := hslice.left.left.getElem? (j := 0) (by simp); simpa using h
  have hJ2 : M.code[off + 1]? = some (.jmp (off + 2 + cB.length + 1)) := by
    have h := hslice.left.left.getElem? (j := 1) (by simp); simpa using h
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ1 rfl
    rcases hfalse with h0 | ⟨rest, h0⟩ <;> simpa [Cfg.space, h0] using hs
  have hstep2 : DetReach M A ⟨off + 1, regs⟩ ⟨off + 2 + cB.length + 1, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 1, regs⟩) hJ2 rfl; simpa [Cfg.space] using hs
  have hlen : off + ([Instr.jtrue r (off + 2), Instr.jmp (off + 2 + cB.length + 1)] ++ cB ++
      [Instr.jmp off]).length = off + 2 + cB.length + 1 := by
    simp; omega
  rw [hlen]; simpa using hstep1.trans hstep2

/-- Compositional rule for one iteration of `SProg.whileTrue`. -/
theorem detReach_whileTrue_step {M : BQMachine} {A : Oracle} {off r : Nat} {body : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.whileTrue r body)) off)
    (htrue : ∃ rest, getReg regs r = true :: rest)
    (hbody : DetReach M A ⟨off + 2, regs⟩ ⟨off + 2 + (compile (off + 2) body).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off, regs'⟩
      (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr := by
  simp only [compile] at hslice; set cB := compile (off + 2) body
  have hJ1 : M.code[off]? = some (.jtrue r (off + 2)) := by
    have h := hslice.left.left.getElem? (j := 0) (by simp); simpa using h
  have hJmp : M.code[off + 2 + cB.length]? = some (.jmp off) := by
    have h := hslice.right.single
    have hidx : off + (2 + cB.length) = off + (cB.length + 2) := by omega
    simpa [List.length_append, Nat.add_assoc, hidx] using h
  obtain ⟨rest, hrest⟩ := htrue
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 2, regs⟩ 1 (regsSpace regs) [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hJ1 rfl; simpa [Cfg.space, hrest] using hs
  have hstep2 : DetReach M A ⟨off + 2 + cB.length, regs'⟩ ⟨off, regs'⟩ 1 (regsSpace regs') [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 2 + cB.length, regs'⟩) hJmp rfl
    simpa [Cfg.space] using hs
  simpa using (hstep1.trans hbody).trans hstep2

/-- Compositional rule for `SProg.queryBranch` on the `A w = true` branch. -/
theorem detReach_queryBranch_true {M : BQMachine} {A : Oracle} {off qReg : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.queryBranch qReg pT pF)) off)
    (hA : A (getReg regs qReg) = true)
    (hT : let tOff := off + 1 + (compile (off + 1) pF).length + 1
      DetReach M A ⟨tOff, regs⟩ ⟨tOff + (compile tOff pT).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.queryBranch qReg pT pF)).length, regs'⟩
      (1 + t) (max (regsSpace regs) s) ((getReg regs qReg, true) :: tr) := by
  simp only [compile] at hslice ⊢; set cF := compile (off + 1) pF; set tOff := off + 1 + cF.length + 1
  set cT := compile tOff pT; have hQ : M.code[off]? = some (.query qReg tOff) := hslice.left.left.left.single
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨tOff, regs⟩ 1 (regsSpace regs) [(getReg regs qReg, true)] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hQ rfl; simpa [Cfg.space, hA] using hs
  have hlen : off + ([Instr.query qReg tOff] ++ cF ++ [Instr.jmp (tOff + cT.length)] ++ cT).length =
      tOff + cT.length := by
    simp [tOff]; omega
  rw [hlen]; simpa using hstep1.trans hT

/-- Compositional rule for `SProg.queryBranch` on the `A w = false` branch. -/
theorem detReach_queryBranch_false {M : BQMachine} {A : Oracle} {off qReg : Nat} {pT pF : SProg}
    {regs regs' : List Word} {t s : Nat} {tr : List (Word × Bool)}
    (hslice : SliceAt M.code (compile off (.queryBranch qReg pT pF)) off)
    (hA : A (getReg regs qReg) = false)
    (hF : DetReach M A ⟨off + 1, regs⟩ ⟨off + 1 + (compile (off + 1) pF).length, regs'⟩ t s tr) :
    DetReach M A ⟨off, regs⟩ ⟨off + (compile off (.queryBranch qReg pT pF)).length, regs'⟩
      (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) ((getReg regs qReg, false) :: tr) := by
  simp only [compile] at hslice ⊢; set cF := compile (off + 1) pF; set tOff := off + 1 + cF.length + 1
  set cT := compile tOff pT; have hQ : M.code[off]? = some (.query qReg tOff) := hslice.left.left.left.single
  have hJmp : M.code[off + 1 + cF.length]? = some (.jmp (tOff + cT.length)) := by
    have h := hslice.left.right.single
    have hidx : off + (1 + cF.length) = off + (cF.length + 1) := by omega
    simpa [List.length_append, Nat.add_assoc, hidx] using h
  have hstep1 : DetReach M A ⟨off, regs⟩ ⟨off + 1, regs⟩ 1 (regsSpace regs) [(getReg regs qReg, false)] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off, regs⟩) hQ rfl; simpa [Cfg.space, hA] using hs
  have hstep2 : DetReach M A ⟨off + 1 + cF.length, regs'⟩ ⟨tOff + cT.length, regs'⟩ 1 (regsSpace regs') [] := by
    have hs := DetReach.single (M := M) (A := A) (c := ⟨off + 1 + cF.length, regs'⟩) hJmp rfl
    simpa [Cfg.space] using hs
  have hlen : off + ([Instr.query qReg tOff] ++ cF ++ [Instr.jmp (tOff + cT.length)] ++ cT).length =
      tOff + cT.length := by
    simp [tOff]; omega
  rw [hlen]; simpa using (hstep1.trans hF).trans hstep2

/-- Straight-line non-branching instruction predicate (excludes raw jumps, queries, `nondet`,
and `halt`). -/
def isStraightLine : Instr → Bool
  | .push _ _ => true
  | .pop _ _ => true
  | .drop _ => true
  | .clear _ => true
  | .copy _ _ => true
  | .eq _ _ _ => true
  | .pair _ _ _ => true
  | .unpair _ _ _ _ => true
  | .incFixed _ _ => true
  | _ => false

/-- Pure register-bank transformation and charged step time of a straight-line instruction. -/
def execStraight (i : Instr) (regs : List Word) : List Word × Nat := match i with
  | .push r b => (setReg regs r (b :: getReg regs r), 1)
  | .pop src dst =>
      match getReg regs src with
      | [] => (regs, 1)
      | b :: rest =>
          let r1 := setReg regs src rest
          (setReg r1 dst (b :: getReg r1 dst), 1)
  | .drop r => (setReg regs r (getReg regs r).tail, 1)
  | .clear r => (setReg regs r [], 1)
  | .copy src dst => (setReg regs dst (getReg regs src), (getReg regs src).length + 1)
  | .eq r1 r2 dst =>
      (setReg regs dst [getReg regs r1 == getReg regs r2], (getReg regs r1).length + (getReg regs r2).length + 1)
  | .pair r1 r2 dst =>
      (setReg regs dst (pairWord (getReg regs r1) (getReg regs r2)),
        2 * (getReg regs r1).length + (getReg regs r2).length + 2)
  | .unpair src d1 d2 ok =>
      let w := getReg regs src
      match unpairWord w with
      | none => (setReg regs ok [false], w.length + 2)
      | some (a, b) =>
          let r1 := setReg regs d1 a; let r2 := setReg r1 d2 b
          (setReg r2 ok [true], w.length + 2)
  | .incFixed r ovf =>
      let w := getReg regs r; let p := incFixedBits w; let r1 := setReg regs r p.1
      (setReg r1 ovf [p.2], w.length + 2)
  | _ => (regs, 1)

/-- For every straight-line instruction, `execInstr` advances `pc` by `1` and matches `execStraight`. -/
theorem execInstr_eq_execStraight {i : Instr} (hi : isStraightLine i = true) (A : Oracle)
    (pc : Nat) (regs : List Word) :
    execInstr i A ⟨pc, regs⟩ = .step1 ⟨pc + 1, (execStraight i regs).1⟩ (execStraight i regs).2 none := by
  cases i <;> simp [isStraightLine, execInstr, execStraight] at hi ⊢
  · cases getReg regs _ <;> rfl
  · cases unpairWord (getReg regs _) <;> rfl

/-- Outcome of evaluating a structured deterministic `SProg` block. -/
inductive EvalRes where
  -- Normal block exit with updated register bank, charged time, peak space, and transcript.
  | cont (regs : List Word) (time peakSpace : Nat) (tr : List (Word × Bool))
  -- Early `halt ans` inside the block with charged time, peak space, and transcript.
  | halted (ans : Bool) (time peakSpace : Nat) (tr : List (Word × Bool))
  deriving DecidableEq, Repr

/-- Compositional structural predicate for deterministic `SProg` programs accepted by `evalSProg`:
only straight-line instructions or `halt` appear inside `.instr`, and every `.subCall` is
well-formed, deterministic, and fits in the register bank with `argReg, retReg < baseReg`. -/
def ValidDet (R : Nat) : SProg → Prop
  | .skip => True
  | .instr i => i.regsBelow R ∧ (isStraightLine i = true ∨ ∃ b, i = .halt b)
  | .seq p1 p2 => ValidDet R p1 ∧ ValidDet R p2
  | .ifEmpty r pE pNE => r < R ∧ ValidDet R pE ∧ ValidDet R pNE
  | .ifHead r pT pF => r < R ∧ ValidDet R pT ∧ ValidDet R pF
  | .whileNonEmpty r body => r < R ∧ ValidDet R body
  | .whileTrue r body => r < R ∧ ValidDet R body
  | .queryBranch qReg pT pF => qReg < R ∧ ValidDet R pT ∧ ValidDet R pF
  | .nondetBranch _ _ => False
  | .subCall sub baseReg argReg retReg =>
      sub.IsDet ∧ sub.WellFormed ∧ baseReg + sub.numRegs ≤ R ∧ argReg < baseReg ∧ retReg < baseReg

/-- Every `ValidDet R` program is deterministic (`IsDet`). -/
theorem validDet_isDet {R : Nat} {p : SProg} (h : ValidDet R p) : p.IsDet := by
  induction p with
  | skip => trivial
  | instr i =>
      rcases h.2 with hs | ⟨b, rfl⟩
      · cases i <;> simp [SProg.IsDet, isStraightLine, Instr.isNondet] at hs ⊢
      · rfl
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ifEmpty _ _ _ ih1 ih2 => exact ⟨ih1 h.2.1, ih2 h.2.2⟩
  | ifHead _ _ _ ih1 ih2 => exact ⟨ih1 h.2.1, ih2 h.2.2⟩
  | whileNonEmpty _ _ ih => exact ih h.2
  | whileTrue _ _ ih => exact ih h.2
  | queryBranch _ _ _ ih1 ih2 => exact ⟨ih1 h.2.1, ih2 h.2.2⟩
  | nondetBranch _ _ => exact False.elim h
  | subCall _ _ _ _ => exact h.1

/-- Every `ValidDet R` program is `WellScoped R`. -/
theorem validDet_wellScoped {R : Nat} {p : SProg} (h : ValidDet R p) : p.WellScoped R := by
  induction p with
  | skip => trivial
  | instr i =>
      refine ⟨h.1, ?_⟩
      rcases h.2 with hs | ⟨b, rfl⟩
      · cases i <;> simp [isStraightLine, Instr.jumpsLe] at hs ⊢
      · trivial
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ifEmpty _ _ _ ih1 ih2 => exact ⟨h.1, ih1 h.2.1, ih2 h.2.2⟩
  | ifHead _ _ _ ih1 ih2 => exact ⟨h.1, ih1 h.2.1, ih2 h.2.2⟩
  | whileNonEmpty _ _ ih => exact ⟨h.1, ih h.2⟩
  | whileTrue _ _ ih => exact ⟨h.1, ih h.2⟩
  | queryBranch _ _ _ ih1 ih2 => exact ⟨h.1, ih1 h.2.1, ih2 h.2.2⟩
  | nondetBranch _ _ => exact False.elim h
  | subCall _ _ _ _ => obtain ⟨_, hwf, hfit, harg, hret⟩ := h; exact ⟨hwf, hfit, by omega, by omega⟩

/-- Clear registers `baseReg .. baseReg + k - 1` directly on a register list (pure mirror of
`clearRangeCode`). -/
def clearRangeRegs (regs : List Word) (baseReg : Nat) : Nat → List Word
  | 0 => regs
  | k + 1 => clearRangeRegs (setReg regs (baseReg + k) []) baseReg k

/-- Pure compositional big-step evaluator for deterministic `SProg` blocks with fuel `fuel`. -/
def evalSProg (A : Oracle) : Nat → SProg → List Word → Option EvalRes
  | 0, _, _ => none
  | fuel + 1, p, regs =>
      match p with
      | .skip => some (.cont regs 0 (regsSpace regs) [])
      | .instr (.halt b) => some (.halted b 1 (regsSpace regs) [])
      | .instr i =>
          let (regs', dt) := execStraight i regs
          some (.cont regs' dt (max (regsSpace regs) (regsSpace regs')) [])
      | .seq p1 p2 =>
          match evalSProg A fuel p1 regs with
          | none => none
          | some (.halted b t s tr) => some (.halted b t s tr)
          | some (.cont regs1 t1 s1 tr1) =>
              match evalSProg A fuel p2 regs1 with
              | none => none
              | some (.halted b t2 s2 tr2) => some (.halted b (t1 + t2) (max s1 s2) (tr1 ++ tr2))
              | some (.cont regs2 t2 s2 tr2) => some (.cont regs2 (t1 + t2) (max s1 s2) (tr1 ++ tr2))
      | .ifEmpty r pE pNE =>
          if (getReg regs r).isEmpty then
            match evalSProg A fuel pE regs with
            | none => none
            | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
            | some (.cont regs' t s tr) => some (.cont regs' (1 + t) (max (regsSpace regs) s) tr)
          else
            match evalSProg A fuel pNE regs with
            | none => none
            | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
            | some (.cont regs' t s tr) =>
                some (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr)
      | .ifHead r pT pF =>
          match getReg regs r with
          | true :: _ =>
              match evalSProg A fuel pT regs with
              | none => none
              | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
              | some (.cont regs' t s tr) => some (.cont regs' (1 + t) (max (regsSpace regs) s) tr)
          | _ =>
              match evalSProg A fuel pF regs with
              | none => none
              | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
              | some (.cont regs' t s tr) =>
                  some (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) tr)
      | .whileNonEmpty r body =>
          if (getReg regs r).isEmpty then
            some (.cont regs 1 (regsSpace regs) [])
          else
            match evalSProg A fuel body regs with
            | none => none
            | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
            | some (.cont regs1 t1 s1 tr1) =>
                match evalSProg A fuel (.whileNonEmpty r body) regs1 with
                | none => none
                | some (.halted b t2 s2 tr2) =>
                    some (.halted b (1 + t1 + 1 + t2)
                      (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2))
                | some (.cont regs2 t2 s2 tr2) =>
                    some (.cont regs2 (1 + t1 + 1 + t2)
                      (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2))
      | .whileTrue r body =>
          match getReg regs r with
          | true :: _ =>
              match evalSProg A fuel body regs with
              | none => none
              | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) tr)
              | some (.cont regs1 t1 s1 tr1) =>
                  match evalSProg A fuel (.whileTrue r body) regs1 with
                  | none => none
                  | some (.halted b t2 s2 tr2) =>
                      some (.halted b (1 + t1 + 1 + t2)
                        (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2))
                  | some (.cont regs2 t2 s2 tr2) =>
                      some (.cont regs2 (1 + t1 + 1 + t2)
                        (max (max (max (regsSpace regs) s1) (regsSpace regs1)) s2) (tr1 ++ tr2))
          | _ => some (.cont regs 2 (regsSpace regs) [])
      | .queryBranch qReg pT pF =>
          let w := getReg regs qReg
          if A w then
            match evalSProg A fuel pT regs with
            | none => none
            | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) ((w, true) :: tr))
            | some (.cont regs' t s tr) => some (.cont regs' (1 + t) (max (regsSpace regs) s) ((w, true) :: tr))
          else
            match evalSProg A fuel pF regs with
            | none => none
            | some (.halted b t s tr) => some (.halted b (1 + t) (max (regsSpace regs) s) ((w, false) :: tr))
            | some (.cont regs' t s tr) =>
                some (.cont regs' (1 + t + 1) (max (max (regsSpace regs) s) (regsSpace regs')) ((w, false) :: tr))
      | .nondetBranch _ _ => none
      | .subCall sub baseReg argReg retReg =>
          match runDetFuel sub A fuel (sub.initCfg (getReg regs argReg)) with
          | none => none
          | some r =>
              let regsCleared := clearRangeRegs regs baseReg sub.numRegs
              let regs' := setReg regsCleared retReg [r.ans]
              some (.cont regs' (r.time + 2 * sub.numRegs + (getReg regs argReg).length + 7)
                (regsSpace regs + r.peakSpace + (getReg regs argReg).length + 1) r.transcript)

/-- Register length is preserved by `clearRangeRegs`. -/
@[simp] theorem clearRangeRegs_length (regs : List Word) (baseReg k : Nat) :
    (clearRangeRegs regs baseReg k).length = regs.length := by
  induction k generalizing regs with
  | zero => rfl
  | succ k ih => simp [clearRangeRegs, ih]

/-- `clearRangeRegs` leaves registers outside `[baseReg, baseReg + k)` unchanged. -/
theorem getReg_clearRangeRegs_out (regs : List Word) (baseReg k r : Nat) (hr : r < baseReg ∨ baseReg + k ≤ r) :
    getReg (clearRangeRegs regs baseReg k) r = getReg regs r := by
  induction k generalizing regs with
  | zero => rfl
  | succ k ih => simp only [clearRangeRegs]; rw [ih _ (by omega), getReg_setReg_ne (by omega)]

/-- `clearRangeRegs` clears every register in `[baseReg, baseReg + k)`. -/
theorem getReg_clearRangeRegs_in (regs : List Word) (baseReg k r : Nat) (h1 : baseReg ≤ r) (h2 : r < baseReg + k) :
    getReg (clearRangeRegs regs baseReg k) r = [] := by
  induction k generalizing regs with
  | zero => omega
  | succ k ih =>
      simp only [clearRangeRegs]
      by_cases heq : r = baseReg + k
      · subst heq; rw [getReg_clearRangeRegs_out _ _ _ _ (Or.inr le_rfl)]
        by_cases hlt : baseReg + k < regs.length
        · exact getReg_setReg_self hlt []
        · have hge : (setReg regs (baseReg + k) []).length ≤ baseReg + k := by simp; omega
          simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      · exact ih _ (by omega)

/-- Auxiliary: combine a `DetReach` prefix with a `runDetFuel` suffix into a single `runDetFuel`. -/
theorem runDetFuel_of_detReach_runDetFuel {M : BQMachine} {A : Oracle}
    {c₁ c₂ : Cfg} {t₁ s₁ fuel₂ : Nat} {tr₁ : List (Word × Bool)} {r₂ : DetResult}
    (h1 : DetReach M A c₁ c₂ t₁ s₁ tr₁)
    (h2 : runDetFuel M A fuel₂ c₂ = some r₂) :
    ∃ fuel, runDetFuel M A fuel c₁ = some ⟨r₂.ans, t₁ + r₂.time, max s₁ r₂.peakSpace, tr₁ ++ r₂.transcript⟩ := by
  induction h1 with
  | refl c => obtain ⟨hc, _, _, _⟩ := runDetFuel_bounds h2; exact ⟨fuel₂, by simpa [Nat.max_eq_right hc] using h2⟩
  | step hstep _ ih =>
      obtain ⟨fuel, hf⟩ := ih h2; refine ⟨fuel + 1, ?_⟩
      simp only [runDetFuel, hstep, hf, Option.map_some, Nat.add_assoc, max_assoc, optCons_append]

end PNP.Book81BoundedQueryPSpaceCore
