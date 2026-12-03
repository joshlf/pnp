/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clocked Probabilistic Advice Machines, Majority Amplification, and Semantic Obstructions

This module lays the machine-level and probability-theoretic foundations for the
Fortnow–Santhanam (*FOCS 2004*, pp. 319–324, `doi:10.1109/focs.2004.33`) hierarchy theorems
for bounded-error probabilistic polynomial time with one bit of non-uniform advice.

## Main Contents

1. **Clocked Probabilistic Advice Machines (`Section 1`):**
   - `BitWord := List Bool`, binary-to-`Fin (2 ^ k)` coin-string conversions (`bitsOfFin`,
     `finOfBits`), and the exact product-space equivalence `splitCoinsEquiv` decomposing
     `Fin (2 ^ (m * T))` into `m` independent `T`-bit random tapes `Fin m → Fin (2 ^ T)`.
   - `ProbAdviceMachine` and `ZPAdviceMachine` with exact rational acceptance probability
     `accProb M x α ∈ [0, 1]` over uniform `r : Fin (2 ^ M.timeBound x.length)`.
2. **Semantic Promise Predicates and Complexity Classes (`Section 2`):**
   - Exact semantic promise predicates (`HasBPPPromiseAt`, `HasRPPromiseAt`, `HasZPPPromiseAt`)
     and decision predicates (`DecidesWithError`, `DecidesBPP`, `DecidesRP`, `DecidesZPP`,
     `DecidesPromiseBPP`).
   - `ClockedProbModel`, a countable, step-clocked probabilistic machine framework with explicit
     `O(t log t)` universal simulation overhead `simOverhead`, together with concrete classes
     `InBPTIMEAdvice`, `InBPTIME1`, `InBPTIME`, `InRTIMEAdvice`, `InRTIME1`, `InZPTIMEAdvice`,
     `InZPTIME1`, and `InPromiseBPTIME`.
3. **Chernoff–Hoeffding Majority Error Amplification (`Section 3`):**
   - Purely rational moment-generating-function proof (`majorityAmplify_false_bound`,
     `majorityAmplify_true_bound`) showing that `(2 * k + 1)`-fold independent majority
     repetition amplifies `2/3`-vs-`1/3` error to `(2 / 3) * (8 / 9) ^ k`, yielding
     `≤ (1 / 2) ^ s` error in `12 * s + 1` repetitions while preserving advice bit-for-bit.
4. **Universal Simulator, Semantic-Class Obstruction, and `PromiseBPTIME` (`Section 4`):**
   - Exact universal simulation preservation (`univProbSim_accProb`), the quantitative
     semantic-class diagonalization obstruction (`no_direct_universal_diag_preserves_bpp_promise`),
     and the exact rational-vs-Boolean rounding lemmas used by Fortnow–Santhanam's delayed
     diagonalization engine.

## Scope Note

Every theorem in this module is proved over exact rational probabilities (`ℚ`) without
floating-point approximations, custom axioms, or `sorry`. The `ClockedProbModel` interface
keeps concrete step-bounded machine models separate from semantic acceptance probabilities so
that subsequent modules prove both model-independent hierarchy theorems and concrete
instantiations.
-/

namespace PNP.FS04ProbabilisticAdviceMachineCore

open scoped BigOperators

/-! ## Section 1: Bitwords, Coin-Space Bijections, and Probabilistic Advice Machines -/

/-- Binary word over `{false, true}`. -/
abbrev BitWord := List Bool

/-- Convert a natural number `n < 2 ^ k` into its length-`k` little-endian bitlist. -/
def bitsOfFin (k : Nat) (r : Fin (2 ^ k)) : BitWord :=
  List.ofFn fun j : Fin k => r.val.testBit j.val

/-- Convert a length-`k` little-endian bitlist back into a natural number `< 2 ^ k`. -/
def natOfBits : BitWord → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- The length of `bitsOfFin k r` is identically `k`. -/
@[simp] theorem bitsOfFin_length (k : Nat) (r : Fin (2 ^ k)) :
    (bitsOfFin k r).length = k := by
  simp [bitsOfFin]

/-- `natOfBits` of a word of length `k` is strictly less than `2 ^ k`. -/
theorem natOfBits_lt_two_pow (w : BitWord) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      simp only [natOfBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Little-endian natural decoding of `List.ofFn (Nat.testBit n)` recovers `n` when `n < 2 ^ k`. -/
theorem natOfBits_ofFn_testBit :
    ∀ (k n : Nat), n < 2 ^ k →
      natOfBits (List.ofFn fun j : Fin k => n.testBit j.val) = n
  | 0, n, hn => by
      simp only [Nat.pow_zero] at hn
      simp [natOfBits]
      omega
  | k + 1, n, hn => by
      rw [List.ofFn_succ, natOfBits]
      have hdiv : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      have hshift :
          (fun j : Fin k => n.testBit j.succ.val) =
          (fun j : Fin k => (n / 2).testBit j.val) := by
        funext j
        simp [Nat.testBit_succ]
      rw [hshift, natOfBits_ofFn_testBit k (n / 2) hdiv]
      have h0 : (if n.testBit (0 : Fin (k + 1)).val then 1 else 0) = n % 2 := by
        change (if n.testBit 0 then 1 else 0) = n % 2
        rw [Nat.testBit_zero]
        by_cases hmod : n % 2 = 1
        · simp [hmod]
        · have hmod0 : n % 2 = 0 := by omega
          simp [hmod0]
      rw [h0]
      omega

/-- Round-trip identity: `natOfBits (bitsOfFin k r) = r.val`. -/
@[simp] theorem natOfBits_bitsOfFin (k : Nat) (r : Fin (2 ^ k)) :
    natOfBits (bitsOfFin k r) = r.val :=
  natOfBits_ofFn_testBit k r.val r.isLt

/-- Extract the `i`-th contiguous `T`-bit coin block from a `Fin (2 ^ (m * T))` value. -/
def coinSlice (m T : Nat) (r : Fin (2 ^ (m * T))) (i : Fin m) : Fin (2 ^ T) :=
  ⟨(r.val / 2 ^ (i.val * T)) % 2 ^ T, Nat.mod_lt _ (Nat.two_pow_pos T)⟩

/-- Assemble `m` independent `T`-bit coin blocks into a single `Fin (2 ^ (m * T))` value. -/
def joinCoins : ∀ (m T : Nat), (Fin m → Fin (2 ^ T)) → Fin (2 ^ (m * T))
  | 0, T, _ => ⟨0, by simp⟩
  | m + 1, T, f =>
      let tail := joinCoins m T (fun i => f i.succ)
      ⟨(f 0).val + 2 ^ T * tail.val, by
        have h0 := (f 0).isLt
        have ht := tail.isLt
        have hpow : 2 ^ ((m + 1) * T) = 2 ^ T * 2 ^ (m * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow]
        have hmul : 2 ^ T * tail.val + 2 ^ T ≤ 2 ^ T * 2 ^ (m * T) := by
          calc
            2 ^ T * tail.val + 2 ^ T = 2 ^ T * (tail.val + 1) := by ring
            _ ≤ 2 ^ T * 2 ^ (m * T) := Nat.mul_le_mul_left _ ht
        omega⟩

/-- Splitting joined coin blocks recovers each individual block exactly. -/
theorem coinSlice_joinCoins :
    ∀ (m T : Nat) (f : Fin m → Fin (2 ^ T)) (i : Fin m),
      coinSlice m T (joinCoins m T f) i = f i
  | 0, _, _, i => Fin.elim0 i
  | m + 1, T, f, i => by
      refine Fin.cases ?_ ?_ i
      · ext
        simp [coinSlice, joinCoins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · intro j
        have ih := coinSlice_joinCoins m T (fun k => f k.succ) j
        ext
        have hval : (coinSlice m T (joinCoins m T (fun k => f k.succ)) j).val = (f j.succ).val :=
          congrArg Fin.val ih
        simp only [coinSlice, joinCoins, Fin.val_succ] at hval ⊢
        have hpow : 2 ^ ((j.val + 1) * T) = 2 ^ T * 2 ^ (j.val * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv :
            ((f 0).val + 2 ^ T * (joinCoins m T (fun k => f k.succ)).val) / 2 ^ T =
            (joinCoins m T (fun k => f k.succ)).val := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos T), Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
        rw [hdiv]
        exact hval

/-- Joining split coin blocks recovers the original `Fin (2 ^ (m * T))` value exactly. -/
theorem joinCoins_coinSlice :
    ∀ (m T : Nat) (r : Fin (2 ^ (m * T))),
      joinCoins m T (coinSlice m T r) = r
  | 0, T, r => by
      ext
      have hr := r.isLt
      simp only [Nat.zero_mul, Nat.pow_zero] at hr
      simp [joinCoins]
      omega
  | m + 1, T, r => by
      have hdiv_lt : r.val / 2 ^ T < 2 ^ (m * T) := by
        have hpow : 2 ^ ((m + 1) * T) = 2 ^ T * 2 ^ (m * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        have hr : r.val < 2 ^ T * 2 ^ (m * T) := hpow ▸ r.isLt
        exact Nat.div_lt_of_lt_mul hr
      let r' : Fin (2 ^ (m * T)) := ⟨r.val / 2 ^ T, hdiv_lt⟩
      have hslice_eq : (fun j : Fin m => coinSlice (m + 1) T r j.succ) = coinSlice m T r' := by
        funext j
        ext
        simp only [coinSlice, r', Fin.val_succ]
        have hpow : 2 ^ ((j.val + 1) * T) = 2 ^ T * 2 ^ (j.val * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      ext
      simp only [joinCoins, hslice_eq, joinCoins_coinSlice m T r']
      simp only [coinSlice, Fin.val_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one, r']
      have := Nat.div_add_mod r.val (2 ^ T)
      omega

/-- Exact product-space bijection between `Fin (2 ^ (m * T))` and `m` independent `T`-bit tapes. -/
def splitCoinsEquiv (m T : Nat) : Fin (2 ^ (m * T)) ≃ (Fin m → Fin (2 ^ T)) where
  toFun := coinSlice m T
  invFun := joinCoins m T
  left_inv := joinCoins_coinSlice m T
  right_inv := fun f => funext (coinSlice_joinCoins m T f)

/-- A semantic clocked probabilistic machine with non-uniform advice: `run x α r` evaluates
the machine on input `x`, advice string `α`, and random bitstring `r` of length `timeBound |x|`. -/
structure ProbAdviceMachine where
  -- Deterministic execution kernel taking input `x`, advice `α`, and random bits `r`.
  run : BitWord → BitWord → BitWord → Bool
  -- Explicit time and random-coin bound as a function of input length `|x|`.
  timeBound : Nat → Nat

/-- Number of random coin strings in `Fin (2 ^ M.timeBound |x|)` on which `M` accepts `(x, α)`. -/
def accCount (M : ProbAdviceMachine) (x α : BitWord) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
    M.run x α (bitsOfFin (M.timeBound x.length) r) = true).card

/-- Exact rational acceptance probability of `M` on `(x, α)` over uniform `T(|x|)`-bit coins. -/
def accProb (M : ProbAdviceMachine) (x α : BitWord) : ℚ :=
  (accCount M x α : ℚ) / (2 ^ M.timeBound x.length : ℚ)

/-- The denominator `2 ^ T` is strictly positive in `ℚ`. -/
theorem two_pow_pos_rat (T : Nat) : (0 : ℚ) < (2 ^ T : ℚ) := by
  positivity

/-- Acceptance count is bounded above by the total coin-space cardinality `2 ^ T(|x|)`. -/
theorem accCount_le_two_pow (M : ProbAdviceMachine) (x α : BitWord) :
    accCount M x α ≤ 2 ^ M.timeBound x.length := by
  simpa [accCount] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ M.timeBound x.length))))
      (p := fun r => M.run x α (bitsOfFin (M.timeBound x.length) r) = true))

/-- Every probabilistic advice machine has non-negative acceptance probability. -/
theorem accProb_nonneg (M : ProbAdviceMachine) (x α : BitWord) :
    0 ≤ accProb M x α := by
  unfold accProb
  positivity

/-- Every probabilistic advice machine has acceptance probability at most `1`. -/
theorem accProb_le_one (M : ProbAdviceMachine) (x α : BitWord) :
    accProb M x α ≤ 1 := by
  unfold accProb
  have hpos : (0 : ℚ) < (2 ^ M.timeBound x.length : ℚ) := two_pow_pos_rat _
  rw [div_le_one hpos]
  exact_mod_cast accCount_le_two_pow M x α

/-- Complementing the output bit of a probabilistic machine sends `accProb` to `1 - accProb`. -/
def complementMachine (M : ProbAdviceMachine) : ProbAdviceMachine where
  run := fun x α r => !(M.run x α r)
  timeBound := M.timeBound

/-- Rewrite `accCount M x α` as the cardinality of any equivalent predicate on `Fin (2 ^ T)`. -/
theorem accCount_eq_card_filter (M : ProbAdviceMachine) (x α : BitWord)
    (P : Fin (2 ^ M.timeBound x.length) → Prop) [DecidablePred P]
    (h : ∀ r, M.run x α (bitsOfFin (M.timeBound x.length) r) = true ↔ P r) :
    accCount M x α = (Finset.univ.filter P).card := by
  unfold accCount
  congr 1
  ext r
  simp [h r]

/-- Partition cardinality identity for any decidable predicate on a finite set. -/
private theorem card_filter_add_card_filter_not_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2

/-- Exact acceptance-count identity for `complementMachine`. -/
theorem accCount_complement (M : ProbAdviceMachine) (x α : BitWord) :
    accCount (complementMachine M) x α + accCount M x α = 2 ^ M.timeBound x.length := by
  have h1 :
      accCount (complementMachine M) x α =
      (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
        ¬ (M.run x α (bitsOfFin (M.timeBound x.length) r) = true)).card := by
    apply accCount_eq_card_filter (complementMachine M) x α
    intro r
    simp only [complementMachine]
    cases M.run x α (bitsOfFin (M.timeBound x.length) r) <;> simp
  have h2 :
      accCount M x α =
      (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
        M.run x α (bitsOfFin (M.timeBound x.length) r) = true).card := rfl
  rw [h1, h2, Nat.add_comm]
  simpa using
    (card_filter_add_card_filter_not_eq
      (s := (Finset.univ : Finset (Fin (2 ^ M.timeBound x.length))))
      (p := fun r => M.run x α (bitsOfFin (M.timeBound x.length) r) = true))

/-- Exact acceptance-probability identity for `complementMachine`. -/
theorem accProb_complement (M : ProbAdviceMachine) (x α : BitWord) :
    accProb (complementMachine M) x α = 1 - accProb M x α := by
  unfold accProb
  have hpos : (2 ^ M.timeBound x.length : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat _)
  have hsum :
      (accCount (complementMachine M) x α : ℚ) + (accCount M x α : ℚ) =
      (2 ^ M.timeBound x.length : ℚ) := by
    exact_mod_cast accCount_complement M x α
  have hcomp :
      (accCount (complementMachine M) x α : ℚ) =
      (2 ^ M.timeBound x.length : ℚ) - (accCount M x α : ℚ) := by
    linarith
  rw [hcomp]
  simp only [complementMachine]
  rw [sub_div, div_self hpos]

/-- Deterministic constant machine outputting `b` on every input and coin string. -/
def constMachine (b : Bool) (T : Nat → Nat) : ProbAdviceMachine where
  run := fun _ _ _ => b
  timeBound := T

/-- `constMachine false` has acceptance probability `0`. -/
theorem accProb_const_false (T : Nat → Nat) (x α : BitWord) :
    accProb (constMachine false T) x α = 0 := by
  simp [accProb, accCount, constMachine]

/-- `constMachine true` has acceptance probability `1`. -/
theorem accProb_const_true (T : Nat → Nat) (x α : BitWord) :
    accProb (constMachine true T) x α = 1 := by
  have hcnt : accCount (constMachine true T) x α = 2 ^ T x.length := by
    have h1 := accCount_eq_card_filter (constMachine true T) x α (fun _ => True)
      (fun _ => by simp [constMachine])
    rw [h1, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, Fintype.card_fin]
    rfl
  unfold accProb
  rw [hcnt]
  have ht : (constMachine true T).timeBound x.length = T x.length := rfl
  rw [ht]
  push_cast
  exact div_self (ne_of_gt (two_pow_pos_rat _))

/-- If `M` runs deterministically with value `b` on `(x, α)`, its acceptance probability is `1`
when `b = true` and `0` when `b = false`. -/
theorem accProb_of_deterministic (M : ProbAdviceMachine) (x α : BitWord) (b : Bool)
    (h : ∀ r : Fin (2 ^ M.timeBound x.length),
      M.run x α (bitsOfFin (M.timeBound x.length) r) = b) :
    accProb M x α = if b then 1 else 0 := by
  cases b
  · have hcnt : accCount M x α = 0 := by
      unfold accCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      simp [h r]
    simp [accProb, hcnt]
  · have hcnt : accCount M x α = 2 ^ M.timeBound x.length := by
      unfold accCount
      have hf :
          (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
            M.run x α (bitsOfFin (M.timeBound x.length) r) = true) = Finset.univ := by
        ext r
        simp [h r]
      rw [hf]
      simp
    simp [accProb, hcnt]

/-- Zero-error (Las Vegas) probabilistic advice machine returning `none` (`?`) or `some b`. -/
structure ZPAdviceMachine where
  -- Deterministic kernel returning `none` for abstention or `some b` for a certain answer.
  run : BitWord → BitWord → BitWord → Option Bool
  -- Explicit time and random-coin bound as a function of input length `|x|`.
  timeBound : Nat → Nat

/-- Number of random coin strings on which a zero-error machine produces a definite answer. -/
def zpDecideCount (M : ZPAdviceMachine) (x α : BitWord) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
    (M.run x α (bitsOfFin (M.timeBound x.length) r)).isSome = true).card

/-- Exact rational probability that a zero-error machine produces a definite (non-`none`) answer. -/
def zpDecideProb (M : ZPAdviceMachine) (x α : BitWord) : ℚ :=
  (zpDecideCount M x α : ℚ) / (2 ^ M.timeBound x.length : ℚ)

/-! ## Section 2: Semantic Promise Conditions and Clocked Probabilistic Complexity Classes -/

/-- The bounded-error two-sided semantic promise at a single `(x, α)`: acceptance probability
is either `≥ 2/3` or `≤ 1/3`. -/
def HasBPPPromiseAt (M : ProbAdviceMachine) (x α : BitWord) : Prop :=
  accProb M x α ≥ 2 / 3 ∨ accProb M x α ≤ 1 / 3

/-- The one-sided (`RP`) semantic promise at `(x, α)`: acceptance probability is `≥ 1/2` or `0`. -/
def HasRPPromiseAt (M : ProbAdviceMachine) (x α : BitWord) : Prop :=
  accProb M x α ≥ 1 / 2 ∨ accProb M x α = 0

/-- The zero-error (`ZPP`) semantic promise at `(x, α)`: all non-`none` outputs agree on a single
Boolean answer and occur with probability at least `1/2`. -/
def HasZPPPromiseAt (M : ZPAdviceMachine) (x α : BitWord) : Prop :=
  (∀ r₁ r₂ : Fin (2 ^ M.timeBound x.length), ∀ b₁ b₂ : Bool,
    M.run x α (bitsOfFin (M.timeBound x.length) r₁) = some b₁ →
    M.run x α (bitsOfFin (M.timeBound x.length) r₂) = some b₂ → b₁ = b₂) ∧
  zpDecideProb M x α ≥ 1 / 2

/-- Deterministic majority rounding of `accProb M x α`: `true` iff `2 * accCount ≥ 2 ^ T`. -/
def roundAccProb (M : ProbAdviceMachine) (x α : BitWord) : Bool :=
  decide (2 ^ M.timeBound x.length ≤ 2 * accCount M x α)

/-- `roundAccProb` returns `true` iff `accProb ≥ 1 / 2`. -/
theorem roundAccProb_eq_true_iff (M : ProbAdviceMachine) (x α : BitWord) :
    roundAccProb M x α = true ↔ accProb M x α ≥ 1 / 2 := by
  unfold roundAccProb accProb
  have hpos : (0 : ℚ) < (2 ^ M.timeBound x.length : ℚ) := two_pow_pos_rat _
  rw [decide_eq_true_eq, ge_iff_le, div_le_div_iff₀ (by positivity) hpos]
  constructor
  · intro h
    have hq : (2 ^ M.timeBound x.length : ℚ) ≤ (2 * accCount M x α : ℚ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hq : (2 ^ M.timeBound x.length : ℚ) ≤ (2 * accCount M x α : ℚ) := by linarith
    exact_mod_cast hq

/-- Under `HasBPPPromiseAt`, `roundAccProb = true` iff `accProb ≥ 2 / 3`. -/
theorem roundAccProb_eq_true_of_bpp (M : ProbAdviceMachine) (x α : BitWord)
    (hp : HasBPPPromiseAt M x α) :
    roundAccProb M x α = true ↔ accProb M x α ≥ 2 / 3 := by
  rw [roundAccProb_eq_true_iff]
  rcases hp with hhi | hlo
  · constructor <;> intro _ <;> linarith
  · constructor <;> intro h <;> linarith

/-- Under `HasBPPPromiseAt`, `roundAccProb = false` iff `accProb ≤ 1 / 3`. -/
theorem roundAccProb_eq_false_of_bpp (M : ProbAdviceMachine) (x α : BitWord)
    (hp : HasBPPPromiseAt M x α) :
    roundAccProb M x α = false ↔ accProb M x α ≤ 1 / 3 := by
  constructor
  · intro hf
    rcases hp with hhi | hlo
    · have ht : roundAccProb M x α = true :=
        (roundAccProb_eq_true_of_bpp M x α (Or.inl hhi)).mpr hhi
      rw [hf] at ht
      cases ht
    · exact hlo
  · intro hlo
    by_contra hne
    have ht : roundAccProb M x α = true := by
      cases h : roundAccProb M x α
      · exact False.elim (hne h)
      · rfl
    have hhi := (roundAccProb_eq_true_of_bpp M x α hp).mp ht
    linarith

/-- Under `HasRPPromiseAt`, `roundAccProb = true` iff `accProb ≥ 1 / 2`, and `false` iff `0`. -/
theorem roundAccProb_eq_false_of_rp (M : ProbAdviceMachine) (x α : BitWord)
    (hp : HasRPPromiseAt M x α) :
    roundAccProb M x α = false ↔ accProb M x α = 0 := by
  constructor
  · intro hf
    rcases hp with hhi | h0
    · have ht : roundAccProb M x α = true :=
        (roundAccProb_eq_true_iff M x α).mpr hhi
      rw [hf] at ht
      cases ht
    · exact h0
  · intro h0
    cases h : roundAccProb M x α
    · rfl
    · have hhi := (roundAccProb_eq_true_iff M x α).mp h
      linarith

/-- `M` decides language `L` with advice `α` and two-sided error at most `ε`. -/
def DecidesWithError (M : ProbAdviceMachine) (L : BitWord → Bool)
    (α : Nat → BitWord) (ε : ℚ) : Prop :=
  ∀ x : BitWord,
    (L x = true → accProb M x (α x.length) ≥ 1 - ε) ∧
    (L x = false → accProb M x (α x.length) ≤ ε)

/-- `M` decides `L` with advice `α` under the standard `BPTIME` (`2/3` vs `1/3`) promise. -/
def DecidesBPP (M : ProbAdviceMachine) (L : BitWord → Bool) (α : Nat → BitWord) : Prop :=
  DecidesWithError M L α (1 / 3)

/-- Any `DecidesBPP` machine satisfies `HasBPPPromiseAt` on every input. -/
theorem decidesBPP_hasBPPPromiseAt {M : ProbAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesBPP M L α) (x : BitWord) :
    HasBPPPromiseAt M x (α x.length) := by
  cases hL : L x
  · right; exact (h x).2 hL
  · left
    have h1 := (h x).1 hL
    linarith

/-- Any `DecidesBPP` machine agrees with `roundAccProb` on every input. -/
theorem decidesBPP_roundAccProb {M : ProbAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesBPP M L α) (x : BitWord) :
    roundAccProb M x (α x.length) = L x := by
  have hp := decidesBPP_hasBPPPromiseAt h x
  cases hL : L x
  · exact (roundAccProb_eq_false_of_bpp M x (α x.length) hp).mpr ((h x).2 hL)
  · exact (roundAccProb_eq_true_of_bpp M x (α x.length) hp).mpr (by have := (h x).1 hL; linarith)

/-- `M` decides `L` with advice `α` under the one-sided `RTIME` (`≥ 1/2` vs `= 0`) promise. -/
def DecidesRP (M : ProbAdviceMachine) (L : BitWord → Bool) (α : Nat → BitWord) : Prop :=
  ∀ x : BitWord,
    (L x = true → accProb M x (α x.length) ≥ 1 / 2) ∧
    (L x = false → accProb M x (α x.length) = 0)

/-- Any `DecidesRP` machine satisfies `HasRPPromiseAt` on every input. -/
theorem decidesRP_hasRPPromiseAt {M : ProbAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesRP M L α) (x : BitWord) :
    HasRPPromiseAt M x (α x.length) := by
  cases hL : L x
  · right; exact (h x).2 hL
  · left; exact (h x).1 hL

/-- Any `DecidesRP` machine agrees with `roundAccProb` on every input. -/
theorem decidesRP_roundAccProb {M : ProbAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesRP M L α) (x : BitWord) :
    roundAccProb M x (α x.length) = L x := by
  have hp := decidesRP_hasRPPromiseAt h x
  cases hL : L x
  · exact (roundAccProb_eq_false_of_rp M x (α x.length) hp).mpr ((h x).2 hL)
  · exact (roundAccProb_eq_true_iff M x (α x.length)).mpr ((h x).1 hL)

/-- `M` decides `L` with advice `α` under the zero-error `ZPTIME` promise. -/
def DecidesZPP (M : ZPAdviceMachine) (L : BitWord → Bool) (α : Nat → BitWord) : Prop :=
  ∀ x : BitWord,
    (∀ r : Fin (2 ^ M.timeBound x.length), ∀ b : Bool,
      M.run x (α x.length) (bitsOfFin (M.timeBound x.length) r) = some b → b = L x) ∧
    zpDecideProb M x (α x.length) ≥ 1 / 2

/-- Any `DecidesZPP` machine satisfies `HasZPPPromiseAt` on every input. -/
theorem decidesZPP_hasZPPPromiseAt {M : ZPAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesZPP M L α) (x : BitWord) :
    HasZPPPromiseAt M x (α x.length) := by
  refine ⟨fun r₁ r₂ b₁ b₂ h₁ h₂ => ?_, (h x).2⟩
  rw [(h x).1 r₁ b₁ h₁, (h x).1 r₂ b₂ h₂]

/-- Extract the deterministic answer of a zero-error machine by scanning its `2 ^ T` coin strings
and returning the first `some b` encountered (defaulting to `false` if none). -/
def zpScanAnswer (M : ZPAdviceMachine) (x α : BitWord) : Bool :=
  ((List.finRange (2 ^ M.timeBound x.length)).findSome? fun r =>
    M.run x α (bitsOfFin (M.timeBound x.length) r)).getD false

/-- Under `HasZPPPromiseAt`, `zpScanAnswer` returns a definite answer witness `some b` that agrees
with every non-`none` execution of `M`. -/
theorem zpScanAnswer_agrees {M : ZPAdviceMachine} {x α : BitWord}
    (hp : HasZPPPromiseAt M x α) :
    ∃ r : Fin (2 ^ M.timeBound x.length),
      M.run x α (bitsOfFin (M.timeBound x.length) r) = some (zpScanAnswer M x α) := by
  have hcnt_pos : 0 < zpDecideCount M x α := by
    by_contra h0
    have hcz : zpDecideCount M x α = 0 := by omega
    have hprob0 : zpDecideProb M x α = 0 := by simp [zpDecideProb, hcz]
    linarith [hp.2]
  have hex : ∃ r : Fin (2 ^ M.timeBound x.length),
      (M.run x α (bitsOfFin (M.timeBound x.length) r)).isSome = true := by
    unfold zpDecideCount at hcnt_pos
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcnt_pos
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩
  rcases hex with ⟨r₀, hr₀⟩
  cases hres : M.run x α (bitsOfFin (M.timeBound x.length) r₀) with
  | none => simp [hres] at hr₀
  | some b₀ =>
      have hfind :
          ((List.finRange (2 ^ M.timeBound x.length)).findSome? fun r =>
            M.run x α (bitsOfFin (M.timeBound x.length) r)).isSome = true := by
        cases hf : (List.finRange (2 ^ M.timeBound x.length)).findSome? fun r =>
            M.run x α (bitsOfFin (M.timeBound x.length) r) with
        | none =>
            have hnone := List.findSome?_eq_none_iff.mp hf r₀ (List.mem_finRange r₀)
            rw [hres] at hnone
            cases hnone
        | some _ => rfl
      cases hf : (List.finRange (2 ^ M.timeBound x.length)).findSome? fun r =>
          M.run x α (bitsOfFin (M.timeBound x.length) r) with
      | none => simp [hf] at hfind
      | some b =>
          obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some hf
          refine ⟨r, ?_⟩
          simpa [zpScanAnswer, hf] using hr

/-- Under `DecidesZPP`, `zpScanAnswer` recovers `L x` identically. -/
theorem decidesZPP_zpScanAnswer {M : ZPAdviceMachine} {L : BitWord → Bool}
    {α : Nat → BitWord} (h : DecidesZPP M L α) (x : BitWord) :
    zpScanAnswer M x (α x.length) = L x := by
  obtain ⟨r, hr⟩ := zpScanAnswer_agrees (decidesZPP_hasZPPPromiseAt h x)
  exact (h x).1 r (zpScanAnswer M x (α x.length)) hr

/-- A promise problem `Π = (yes, no)` with disjoint YES and NO instance sets. -/
structure PromiseProblem where
  -- Predicate characterizing YES instances.
  yes : BitWord → Prop
  -- Predicate characterizing NO instances.
  no : BitWord → Prop
  -- Disjointness of YES and NO instances.
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- `M` solves promise problem `P` with advice `α` and bounded two-sided error `1 / 3`. -/
def DecidesPromiseBPP (M : ProbAdviceMachine) (P : PromiseProblem)
    (α : Nat → BitWord) : Prop :=
  ∀ x : BitWord,
    (P.yes x → accProb M x (α x.length) ≥ 2 / 3) ∧
    (P.no x → accProb M x (α x.length) ≤ 1 / 3)

/-! ## Section 3: Chernoff–Hoeffding Majority Error Amplification (Exact Rational MGF Proof) -/

/-- Majority amplification machine: runs `M` independently `2 * k + 1` times on disjoint
`M.timeBound |x|`-bit coin blocks and accepts iff strictly more than `k` runs accept. -/
def majorityAmplify (M : ProbAdviceMachine) (k : Nat) : ProbAdviceMachine where
  run := fun x α r =>
    let T := M.timeBound x.length
    let m := 2 * k + 1
    let votes := (List.finRange m).countP fun i : Fin m =>
      M.run x α ((r.drop (i.val * T)).take T)
    decide (k + 1 ≤ votes)
  timeBound := fun n => (2 * k + 1) * M.timeBound n

/-- Taking the `i`-th slice of `bitsOfFin (m * T) r` yields `bitsOfFin T (coinSlice m T r i)`. -/
theorem bitsOfFin_slice_eq (m T : Nat) (r : Fin (2 ^ (m * T))) (i : Fin m) :
    ((bitsOfFin (m * T) r).drop (i.val * T)).take T = bitsOfFin T (coinSlice m T r i) := by
  apply List.ext_getElem
  · have hmul : (i.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T i.isLt
    have hle : i.val * T + T ≤ m * T := by
      simpa [Nat.add_mul, Nat.one_mul] using hmul
    simp only [bitsOfFin_length, List.length_take, List.length_drop]
    omega
  · intro j hj₁ hj₂
    have hjT : j < T := by simpa [bitsOfFin_length] using hj₂
    have hidx : i.val * T + j < m * T := by
      have hmul : (i.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T i.isLt
      have hle : i.val * T + T ≤ m * T := by
        simpa [Nat.add_mul, Nat.one_mul] using hmul
      omega
    simp only [List.getElem_take, List.getElem_drop, bitsOfFin, List.getElem_ofFn, coinSlice]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hjT, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm]

/-- Exact sum-of-products factorization over `Fin m → Fin N` in `ℚ`. -/
theorem sum_prod_fin_rat {m N : Nat} (g : Fin m → Fin N → ℚ) :
    (∑ v : Fin m → Fin N, ∏ i : Fin m, g i (v i)) =
    ∏ i : Fin m, ∑ x : Fin N, g i x := by
  simpa using (Fintype.prod_sum g).symm

/-- Moment-generating-function upper tail bound for `m = 2 * k + 1` independent Bernoulli
trials on a finite uniform space `Fin N` with success probability `p = |S| / N ≤ 1 / 3`. -/
theorem mgf_majority_upper_bound {N : Nat} (hN : 0 < N) (k : Nat) (P : Fin N → Bool)
    (hp : ((Finset.univ.filter fun r : Fin N => P r = true).card : ℚ) / (N : ℚ) ≤ 1 / 3) :
    ((Finset.univ.filter fun v : Fin (2 * k + 1) → Fin N =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => P (v i) = true).card).card : ℚ) /
      ((N : ℚ) ^ (2 * k + 1)) ≤
      (2 / 3) * (8 / 9) ^ k := by
  set m := 2 * k + 1
  set S : Finset (Fin N) := Finset.univ.filter fun r : Fin N => P r = true
  set B : Finset (Fin m → Fin N) :=
    Finset.univ.filter fun v : Fin m → Fin N =>
      k + 1 ≤ (Finset.univ.filter fun i : Fin m => P (v i) = true).card
  let w : Fin N → ℚ := fun r => if P r = true then 2 else 1
  have hw_pos : ∀ r : Fin N, (0 : ℚ) ≤ w r := fun r => by
    dsimp [w]; split_ifs <;> norm_num
  have hsingle : (∑ r : Fin N, w r) = (N : ℚ) + (S.card : ℚ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun r => P r = true) (f := w)
    have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin N => P r = true), w r) = 2 * (S.card : ℚ) := by
      have : ∀ r ∈ Finset.univ.filter (fun r : Fin N => P r = true), w r = 2 := by
        intro r hr
        simp [w, (Finset.mem_filter.mp hr).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 :
        (∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ (P r = true)), w r) =
        ((Finset.univ.filter (fun r : Fin N => ¬ (P r = true))).card : ℚ) := by
      have : ∀ r ∈ Finset.univ.filter (fun r : Fin N => ¬ (P r = true)), w r = 1 := by
        intro r hr
        simp [w, (Finset.mem_filter.mp hr).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_sum :
        (S.card : ℚ) + ((Finset.univ.filter (fun r : Fin N => ¬ (P r = true))).card : ℚ) =
        (N : ℚ) := by
      have hnat := card_filter_add_card_filter_not_eq
        (s := (Finset.univ : Finset (Fin N))) (p := fun r => P r = true)
      have hnat' : S.card + (Finset.univ.filter (fun r : Fin N => ¬ (P r = true))).card = N := by
        simpa [S] using hnat
      exact_mod_cast hnat'
    linarith
  have hprod_eval :
      (∑ v : Fin m → Fin N, ∏ i : Fin m, w (v i)) = ((N : ℚ) + (S.card : ℚ)) ^ m := by
    rw [sum_prod_fin_rat (g := fun _ r => w r)]
    simp [hsingle]
  have hbad_weight : ∀ v ∈ B, (2 : ℚ) ^ (k + 1) ≤ ∏ i : Fin m, w (v i) := by
    intro v hv
    have hcnt : k + 1 ≤ (Finset.univ.filter fun i : Fin m => P (v i) = true).card :=
      (Finset.mem_filter.mp hv).2
    have hprod_eq :
        (∏ i : Fin m, w (v i)) =
        (2 : ℚ) ^ (Finset.univ.filter fun i : Fin m => P (v i) = true).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i => P (v i) = true) (f := fun i => w (v i))]
      have hp1 :
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => P (v i) = true), w (v i)) =
          (2 : ℚ) ^ (Finset.univ.filter fun i : Fin m => P (v i) = true).card := by
        have hcongr :
            ∀ i ∈ Finset.univ.filter (fun i : Fin m => P (v i) = true), w (v i) = 2 := by
          intro i hi
          simp [w, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      have hp2 :
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (P (v i) = true)), w (v i)) = 1 := by
        have hcongr :
            ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (P (v i) = true)), w (v i) = 1 := by
          intro i hi
          simp [w, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, one_pow]
      rw [hp1, hp2, mul_one]
    rw [hprod_eq]
    exact pow_le_pow_right₀ (by norm_num) hcnt
  have hmarkov : (B.card : ℚ) * (2 : ℚ) ^ (k + 1) ≤ ((N : ℚ) + (S.card : ℚ)) ^ m := by
    calc
      (B.card : ℚ) * (2 : ℚ) ^ (k + 1)
          = ∑ _v ∈ B, (2 : ℚ) ^ (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, ∏ i : Fin m, w (v i) := Finset.sum_le_sum hbad_weight
      _ ≤ ∑ v : Fin m → Fin N, ∏ i : Fin m, w (v i) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
            exact Finset.prod_nonneg fun i _ => hw_pos (v i)
      _ = ((N : ℚ) + (S.card : ℚ)) ^ m := hprod_eval
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hNmpos : (0 : ℚ) < (N : ℚ) ^ m := pow_pos hNpos m
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have hSp : (N : ℚ) + (S.card : ℚ) ≤ (4 / 3 : ℚ) * (N : ℚ) := by
    have hSc : (S.card : ℚ) ≤ (1 / 3 : ℚ) * (N : ℚ) := by
      have := (div_le_iff₀ hNpos).mp hp
      linarith
    linarith
  have hpow_le : ((N : ℚ) + (S.card : ℚ)) ^ m ≤ ((4 / 3 : ℚ) * (N : ℚ)) ^ m :=
    pow_le_pow_left₀ (by positivity) hSp m
  have hdiv :
      (B.card : ℚ) / (N : ℚ) ^ m ≤ ((4 / 3 : ℚ) ^ m) / (2 : ℚ) ^ (k + 1) := by
    rw [div_le_div_iff₀ hNmpos h2pos]
    calc
      (B.card : ℚ) * (2 : ℚ) ^ (k + 1)
          ≤ ((N : ℚ) + (S.card : ℚ)) ^ m := hmarkov
      _ ≤ ((4 / 3 : ℚ) * (N : ℚ)) ^ m := hpow_le
      _ = (4 / 3 : ℚ) ^ m * (N : ℚ) ^ m := mul_pow _ _ _
  have halg : ((4 / 3 : ℚ) ^ (2 * k + 1)) / (2 : ℚ) ^ (k + 1) = (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
    have h4 : (4 / 3 : ℚ) ^ (2 * k + 1) = (4 / 3 : ℚ) * ((16 / 9 : ℚ) ^ k) := by
      rw [pow_succ, mul_comm _ (4 / 3 : ℚ), pow_mul]
      norm_num
    have h2 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by
      rw [pow_succ, mul_comm]
    rw [h4, h2]
    have h89 : (8 / 9 : ℚ) ^ k = (16 / 9 : ℚ) ^ k / (2 : ℚ) ^ k := by
      rw [← div_pow]
      norm_num
    rw [h89]
    field_simp
    ring
  simpa [m, halg] using hdiv

/-- Exact count equivalence connecting `accCount (majorityAmplify M k)` to the product space
`Fin (2 * k + 1) → Fin (2 ^ M.timeBound |x|)`. -/
theorem accCount_majorityAmplify_eq (M : ProbAdviceMachine) (k : Nat) (x α : BitWord) :
    accCount (majorityAmplify M k) x α =
    (Finset.univ.filter fun v : Fin (2 * k + 1) → Fin (2 ^ M.timeBound x.length) =>
      k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        M.run x α (bitsOfFin (M.timeBound x.length) (v i)) = true).card).card := by
  set T := M.timeBound x.length
  set m := 2 * k + 1
  have hstart :
      accCount (majorityAmplify M k) x α =
      (Finset.univ.filter fun r : Fin (2 ^ (m * T)) =>
        k + 1 ≤ (List.finRange m).countP fun i : Fin m =>
          M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T)).card :=
    accCount_eq_card_filter (majorityAmplify M k) x α
      (fun r : Fin (2 ^ (m * T)) =>
        k + 1 ≤ (List.finRange m).countP fun i : Fin m =>
          M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T))
      (fun r => by simp [majorityAmplify, T, m])
  rw [hstart]
  refine Finset.card_bij (fun r _ => splitCoinsEquiv m T r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hcnt :
        (List.finRange m).countP (fun i : Fin m =>
          M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T)) =
        (Finset.univ.filter fun i : Fin m =>
          M.run x α (bitsOfFin T (splitCoinsEquiv m T r i)) = true).card := by
      have hcongr :
          (fun i : Fin m => M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T)) =
          (fun i : Fin m => M.run x α (bitsOfFin T (coinSlice m T r i))) := by
        funext i
        rw [bitsOfFin_slice_eq]
      rw [hcongr, List.countP_eq_length_filter]
      have hnd : ((List.finRange m).filter fun i : Fin m =>
          M.run x α (bitsOfFin T (coinSlice m T r i))).Nodup :=
        (List.nodup_finRange m).filter _
      have htoFinset :
          (((List.finRange m).filter fun i : Fin m =>
            M.run x α (bitsOfFin T (coinSlice m T r i))).toFinset) =
          (Finset.univ.filter fun i : Fin m =>
            M.run x α (bitsOfFin T (splitCoinsEquiv m T r i)) = true) := by
        ext i
        rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
        simp [splitCoinsEquiv]
      rw [← List.toFinset_card_of_nodup hnd, htoFinset]
    rw [← hcnt]
    exact hr
  · intro r₁ _ r₂ _ h
    exact (splitCoinsEquiv m T).injective h
  · intro v hv
    refine ⟨(splitCoinsEquiv m T).symm v, ?_, (splitCoinsEquiv m T).apply_symm_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hcnt :
        (List.finRange m).countP (fun i : Fin m =>
          M.run x α (((bitsOfFin (m * T) ((splitCoinsEquiv m T).symm v)).drop (i.val * T)).take T)) =
        (Finset.univ.filter fun i : Fin m => M.run x α (bitsOfFin T (v i)) = true).card := by
      have hcongr :
          (fun i : Fin m =>
            M.run x α (((bitsOfFin (m * T) ((splitCoinsEquiv m T).symm v)).drop (i.val * T)).take T)) =
          (fun i : Fin m => M.run x α (bitsOfFin T (v i))) := by
        funext i
        rw [bitsOfFin_slice_eq]
        have hinv : coinSlice m T ((splitCoinsEquiv m T).symm v) i = v i := by
          exact congrFun ((splitCoinsEquiv m T).apply_symm_apply v) i
        rw [hinv]
      rw [hcongr, List.countP_eq_length_filter]
      have hnd : ((List.finRange m).filter fun i : Fin m => M.run x α (bitsOfFin T (v i))).Nodup :=
        (List.nodup_finRange m).filter _
      have htoFinset :
          (((List.finRange m).filter fun i : Fin m => M.run x α (bitsOfFin T (v i))).toFinset) =
          (Finset.univ.filter fun i : Fin m => M.run x α (bitsOfFin T (v i)) = true) := by
        ext i
        simp
      rw [← List.toFinset_card_of_nodup hnd, htoFinset]
    rw [hcnt]
    exact hv

/-- **Chernoff–Hoeffding Upper Tail for `majorityAmplify`:** if `accProb M x α ≤ 1 / 3`, then
`(2 * k + 1)`-fold majority accepts with probability at most `(2 / 3) * (8 / 9) ^ k`. -/
theorem majorityAmplify_false_bound (M : ProbAdviceMachine) (k : Nat) (x α : BitWord)
    (hlo : accProb M x α ≤ 1 / 3) :
    accProb (majorityAmplify M k) x α ≤ (2 / 3) * (8 / 9) ^ k := by
  have hprob :
      accProb (majorityAmplify M k) x α =
      ((Finset.univ.filter fun v : Fin (2 * k + 1) → Fin (2 ^ M.timeBound x.length) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          M.run x α (bitsOfFin (M.timeBound x.length) (v i)) = true).card).card : ℚ) /
      ((2 ^ M.timeBound x.length : ℚ) ^ (2 * k + 1)) := by
    unfold accProb
    rw [accCount_majorityAmplify_eq]
    have hpow :
        (2 ^ (majorityAmplify M k).timeBound x.length : ℚ) =
        (2 ^ M.timeBound x.length : ℚ) ^ (2 * k + 1) := by
      simp only [majorityAmplify]
      rw [Nat.mul_comm, pow_mul]
    rw [hpow]
  rw [hprob]
  have hlo' :
      ((Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
        M.run x α (bitsOfFin (M.timeBound x.length) r) = true).card : ℚ) /
        ((2 ^ M.timeBound x.length : Nat) : ℚ) ≤ 1 / 3 := by
    simpa [accProb, accCount] using hlo
  have hbound := mgf_majority_upper_bound (Nat.two_pow_pos (M.timeBound x.length)) k
    (fun r => M.run x α (bitsOfFin (M.timeBound x.length) r)) hlo'
  simpa using hbound

/-- **Chernoff–Hoeffding Lower Tail for `majorityAmplify`:** if `accProb M x α ≥ 2 / 3`, then
`(2 * k + 1)`-fold majority accepts with probability at least `1 - (2 / 3) * (8 / 9) ^ k`. -/
theorem majorityAmplify_true_bound (M : ProbAdviceMachine) (k : Nat) (x α : BitWord)
    (hhi : accProb M x α ≥ 2 / 3) :
    accProb (majorityAmplify M k) x α ≥ 1 - (2 / 3) * (8 / 9) ^ k := by
  have hcomp_lo : accProb (complementMachine M) x α ≤ 1 / 3 := by
    rw [accProb_complement]
    linarith
  have hcomp_maj := majorityAmplify_false_bound (complementMachine M) k x α hcomp_lo
  have hsum_eq :
      accProb (majorityAmplify M k) x α + accProb (majorityAmplify (complementMachine M) k) x α = 1 := by
    have hpow_ne : (2 ^ ((2 * k + 1) * M.timeBound x.length) : ℚ) ≠ 0 :=
      ne_of_gt (two_pow_pos_rat _)
    have hcard_sum :
        accCount (majorityAmplify M k) x α +
        accCount (majorityAmplify (complementMachine M) k) x α =
        2 ^ ((2 * k + 1) * M.timeBound x.length) := by
      set T := M.timeBound x.length
      set m := 2 * k + 1
      let Pbool : Fin (2 ^ (m * T)) → Bool := fun r =>
        decide (k + 1 ≤ (List.finRange m).countP fun i : Fin m =>
          M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T))
      have h1 :
          accCount (majorityAmplify M k) x α =
          (Finset.univ.filter fun r : Fin (2 ^ (m * T)) => Pbool r = true).card :=
        accCount_eq_card_filter (majorityAmplify M k) x α
          (fun r : Fin (2 ^ (m * T)) => Pbool r = true)
          (fun r => by simp [majorityAmplify, Pbool, T, m])
      have h2 :
          accCount (majorityAmplify (complementMachine M) k) x α =
          (Finset.univ.filter fun r : Fin (2 ^ (m * T)) => ¬ (Pbool r = true)).card := by
        refine accCount_eq_card_filter (majorityAmplify (complementMachine M) k) x α
          (fun r : Fin (2 ^ (m * T)) => ¬ (Pbool r = true)) ?_
        intro (r : Fin (2 ^ (m * T)))
        change (decide (k + 1 ≤ (List.finRange m).countP fun i : Fin m =>
            !(M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T))) = true) ↔
          ¬ (decide (k + 1 ≤ (List.finRange m).countP fun i : Fin m =>
            M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T)) = true)
        rw [decide_eq_true_eq, decide_eq_true_eq]
        set f : Fin m → Bool := fun i =>
          M.run x α (((bitsOfFin (m * T) r).drop (i.val * T)).take T)
        have hnot : (fun i : Fin m => decide (¬ (f i = true))) = fun i => !(f i) := by
          funext i
          cases f i <;> rfl
        have htot :
            (List.finRange m).countP (fun i => !(f i)) + (List.finRange m).countP f = m := by
          have := List.length_eq_countP_add_countP (l := List.finRange m) (p := f)
          rw [List.length_finRange, hnot] at this
          omega
        change (k + 1 ≤ (List.finRange m).countP (fun i => !(f i))) ↔
          ¬ (k + 1 ≤ (List.finRange m).countP f)
        omega
      rw [h1, h2]
      simpa using
        (card_filter_add_card_filter_not_eq
          (s := (Finset.univ : Finset (Fin (2 ^ (m * T)))))
          (p := fun r => Pbool r = true))
    have hcard_q :
        (accCount (majorityAmplify M k) x α : ℚ) +
        (accCount (majorityAmplify (complementMachine M) k) x α : ℚ) =
        (2 ^ ((2 * k + 1) * M.timeBound x.length) : ℚ) := by
      exact_mod_cast hcard_sum
    unfold accProb
    have ht1 : (majorityAmplify M k).timeBound x.length = (2 * k + 1) * M.timeBound x.length := rfl
    have ht2 : (majorityAmplify (complementMachine M) k).timeBound x.length =
        (2 * k + 1) * M.timeBound x.length := rfl
    rw [ht1, ht2, ← add_div, hcard_q, div_self hpow_ne]
  linarith

/-- Numeric contraction `(8 / 9) ^ 6 ≤ 1 / 2` in `ℚ`. -/
theorem eight_ninths_pow_six_le_half : ((8 / 9 : ℚ) ^ 6) ≤ 1 / 2 := by
  norm_num

/-- Exponential error amplification: `12 * s + 1` repetitions (`k = 6 * s`) reduce `1 / 3`
two-sided error to at most `(1 / 2) ^ s` while preserving the advice string `α` verbatim. -/
theorem majorityAmplify_exp_error (M : ProbAdviceMachine) (L : BitWord → Bool)
    (α : Nat → BitWord) (s : Nat) (h : DecidesBPP M L α) :
    DecidesWithError (majorityAmplify M (6 * s)) L α ((1 / 2 : ℚ) ^ s) := by
  have hpow : (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ (6 * s) ≤ (1 / 2 : ℚ) ^ s := by
    have h6 : ((8 / 9 : ℚ) ^ 6) ^ s ≤ (1 / 2 : ℚ) ^ s :=
      pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half s
    rw [← pow_mul] at h6
    have hnonneg : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ (6 * s) := by positivity
    linarith
  intro x
  constructor
  · intro hT
    have hhi : accProb M x (α x.length) ≥ 2 / 3 := by
      have := (h x).1 hT
      linarith
    have hmaj := majorityAmplify_true_bound M (6 * s) x (α x.length) hhi
    linarith
  · intro hF
    have hlo : accProb M x (α x.length) ≤ 1 / 3 := (h x).2 hF
    have hmaj := majorityAmplify_false_bound M (6 * s) x (α x.length) hlo
    linarith

/-! ## Section 4: Clocked Probabilistic Machine Models, Universal Simulation, & Obstructions -/

/-- A countable, step-clocked probabilistic machine model with explicit coin-prefix causality
and `O(t log t)` universal simulation overhead `simOverhead`. -/
structure ClockedProbModel where
  -- Countable type of syntactic machine descriptions.
  Code : Type
  -- Gödel encoding of machine descriptions into `Nat`.
  encode : Code → Nat
  -- Total decoding from `Nat` into machine descriptions.
  decode : Nat → Code
  -- Left-inverse decoding property.
  decode_encode : ∀ m : Code, decode (encode m) = m
  -- Deterministic step-clocked execution on `(code, input, advice, coins, timeBudget)`.
  eval : Code → BitWord → BitWord → BitWord → Nat → Bool
  -- Causality: a run of at most `t` steps reads at most the first `t` random coin bits.
  eval_coin_prefix : ∀ m x α r₁ r₂ t,
    r₁.take t = r₂.take t → eval m x α r₁ t = eval m x α r₂ t
  -- Machine-specific constant overhead factor (`≥ 1`) for universal simulation.
  simFactor : Code → Nat
  -- Positivity of `simFactor`.
  simFactor_pos : ∀ m : Code, 1 ≤ simFactor m

/-- Hennie–Stearns style `O(t log t)` universal simulation overhead for machine `m` at budget `t`. -/
def ClockedProbModel.simOverhead (S : ClockedProbModel) (m : S.Code) (t : Nat) : Nat :=
  S.simFactor m * (t + 1) * (Nat.log2 (t + 2) + 1)

/-- View a coded machine `m` with time bound `T` as a semantic `ProbAdviceMachine`. -/
def ClockedProbModel.toMachine (S : ClockedProbModel) (m : S.Code) (T : Nat → Nat) :
    ProbAdviceMachine where
  run := fun x α r => S.eval m x α r (T x.length)
  timeBound := T

/-- Universal clocked probabilistic simulator: executes `S.decode i` on `(x, α, r)` for `t`
steps, reading only the first `t` random coin bits and incurring `simOverhead (decode i) t`
steps in total. -/
def ClockedProbModel.univProbSim (S : ClockedProbModel) (i : Nat) (x α r : BitWord)
    (t : Nat) : Bool :=
  S.eval (S.decode i) x α (r.take t) t

/-- Exact preservation of acceptance probability when simulating `S.decode i` for `T(|x|)` steps
inside a larger time/coin budget `T'(|x|) ≥ T(|x|)`. -/
theorem univProbSim_accProb (S : ClockedProbModel) (i : Nat) (T T' : Nat → Nat)
    (hT : ∀ n, T n ≤ T' n) (x α : BitWord) :
    accProb ⟨fun x α r => S.univProbSim i x α r (T x.length), T'⟩ x α =
    accProb (S.toMachine (S.decode i) T) x α := by
  set t := T x.length
  set t' := T' x.length
  have hle : t ≤ t' := hT x.length
  set k := t' - t
  have hsplit : t' = t + k := by omega
  have hpow : 2 ^ t' = 2 ^ t * 2 ^ k := by rw [hsplit, Nat.pow_add]
  have hcard :
      accCount ⟨fun x α r => S.univProbSim i x α r (T x.length), T'⟩ x α =
      accCount (S.toMachine (S.decode i) T) x α * 2 ^ k := by
    unfold accCount ClockedProbModel.univProbSim ClockedProbModel.toMachine
    simp only
    let e : Fin (2 ^ t') ≃ Fin (2 ^ t) × Fin (2 ^ k) :=
      { toFun := fun r =>
          (⟨r.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩,
           ⟨r.val / 2 ^ t, by
             have hr : r.val < 2 ^ t * 2 ^ k := hpow ▸ r.isLt
             exact Nat.div_lt_of_lt_mul hr⟩)
        invFun := fun p =>
          ⟨p.1.val + 2 ^ t * p.2.val, by
            rw [hpow]
            have h1 := p.1.isLt
            have h2 := p.2.isLt
            have hmul : 2 ^ t * p.2.val + 2 ^ t ≤ 2 ^ t * 2 ^ k := by
              calc
                2 ^ t * p.2.val + 2 ^ t = 2 ^ t * (p.2.val + 1) := by ring
                _ ≤ 2 ^ t * 2 ^ k := Nat.mul_le_mul_left _ h2
            omega⟩
        left_inv := fun r => by
          ext
          simp only
          have := Nat.div_add_mod r.val (2 ^ t)
          omega
        right_inv := fun p => by
          ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
          · simp [Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt p.1.isLt] }
    have htake : ∀ r : Fin (2 ^ t'),
        (bitsOfFin t' r).take t = bitsOfFin t (e r).1 := by
      intro r
      apply List.ext_getElem
      · simp [bitsOfFin_length, Nat.min_eq_left hle]
      · intro j hj₁ hj₂
        have hjt : j < t := by simpa [bitsOfFin_length] using hj₂
        simp only [List.getElem_take, bitsOfFin, List.getElem_ofFn]
        change r.val.testBit j = (r.val % 2 ^ t).testBit j
        rw [Nat.testBit_mod_two_pow, decide_eq_true hjt, Bool.true_and]
    have hbij :
        (Finset.univ.filter fun r : Fin (2 ^ t') =>
          S.eval (S.decode i) x α ((bitsOfFin t' r).take t) t = true).card =
        ((Finset.univ.filter fun r₀ : Fin (2 ^ t) =>
          S.eval (S.decode i) x α (bitsOfFin t r₀) t = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ k)))).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rwa [htake r] at hr
      · intro r₁ _ r₂ _ h
        exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [htake (e.symm p), e.apply_symm_apply p]
        exact hp
    rw [hbij, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin]
    rfl
  unfold accProb
  simp only [ClockedProbModel.toMachine]
  rw [hcard]
  have hpowq : (2 ^ t' : ℚ) = (2 ^ t : ℚ) * (2 ^ k : ℚ) := by
    exact_mod_cast hpow
  have h2k_ne : (2 ^ k : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat k)
  change ((accCount (S.toMachine (S.decode i) T) x α * 2 ^ k : Nat) : ℚ) / (2 ^ t' : ℚ) =
    (accCount (S.toMachine (S.decode i) T) x α : ℚ) / (2 ^ t : ℚ)
  rw [hpowq]
  push_cast
  field_simp [h2k_ne]

/-- Concrete bounded-error probabilistic time class `BPTIME(O(T(n)))/a(n)` in model `S`. -/
def InBPTIMEAdvice (S : ClockedProbModel) (T a : Nat → Nat) (L : BitWord → Bool) : Prop :=
  ∃ (m : S.Code) (C : Nat) (α : Nat → BitWord),
    1 ≤ C ∧
    (∀ n, (α n).length = a n) ∧
    DecidesBPP (S.toMachine m (fun n => C * (T n + n + 1))) L α

/-- Concrete `BPTIME(O(T(n)))/1`: one bit of non-uniform advice per input length. -/
def InBPTIME1 (S : ClockedProbModel) (T : Nat → Nat) (L : BitWord → Bool) : Prop :=
  InBPTIMEAdvice S T (fun _ => 1) L

/-- Concrete advice-free `BPTIME(O(T(n)))`. -/
def InBPTIME (S : ClockedProbModel) (T : Nat → Nat) (L : BitWord → Bool) : Prop :=
  InBPTIMEAdvice S T (fun _ => 0) L

/-- Concrete one-sided error class `RTIME(O(T(n)))/a(n)` in model `S`. -/
def InRTIMEAdvice (S : ClockedProbModel) (T a : Nat → Nat) (L : BitWord → Bool) : Prop :=
  ∃ (m : S.Code) (C : Nat) (α : Nat → BitWord),
    1 ≤ C ∧
    (∀ n, (α n).length = a n) ∧
    DecidesRP (S.toMachine m (fun n => C * (T n + n + 1))) L α

/-- Concrete `RTIME(O(T(n)))/1`: one bit of non-uniform advice per input length. -/
def InRTIME1 (S : ClockedProbModel) (T : Nat → Nat) (L : BitWord → Bool) : Prop :=
  InRTIMEAdvice S T (fun _ => 1) L

/-- Concrete advice-free `RTIME(O(T(n)))`. -/
def InRTIME (S : ClockedProbModel) (T : Nat → Nat) (L : BitWord → Bool) : Prop :=
  InRTIMEAdvice S T (fun _ => 0) L

/-- Concrete advice-free `PromiseBPTIME(O(T(n)))` for promise problems `P`. -/
def InPromiseBPTIME (S : ClockedProbModel) (T : Nat → Nat) (P : PromiseProblem) : Prop :=
  ∃ (m : S.Code) (C : Nat),
    1 ≤ C ∧
    DecidesPromiseBPP (S.toMachine m (fun n => C * (T n + n + 1))) P (fun _ => [])

/-- Zero-error clocked probabilistic model extending `ClockedProbModel` with `Option Bool` output. -/
structure ClockedZPPModel where
  -- Countable type of syntactic zero-error machine descriptions.
  Code : Type
  -- Gödel encoding into `Nat`.
  encode : Code → Nat
  -- Total decoding from `Nat`.
  decode : Nat → Code
  -- Left-inverse decoding property.
  decode_encode : ∀ m : Code, decode (encode m) = m
  -- Deterministic step-clocked evaluation returning `none` (`?`) or `some b`.
  eval : Code → BitWord → BitWord → BitWord → Nat → Option Bool
  -- Causality: a run of at most `t` steps reads at most the first `t` random coin bits.
  eval_coin_prefix : ∀ m x α r₁ r₂ t,
    r₁.take t = r₂.take t → eval m x α r₁ t = eval m x α r₂ t
  -- Machine-specific constant overhead factor (`≥ 1`).
  simFactor : Code → Nat
  -- Positivity of `simFactor`.
  simFactor_pos : ∀ m : Code, 1 ≤ simFactor m

/-- Hennie–Stearns style `O(t log t)` simulation overhead for `ClockedZPPModel`. -/
def ClockedZPPModel.simOverhead (S : ClockedZPPModel) (m : S.Code) (t : Nat) : Nat :=
  S.simFactor m * (t + 1) * (Nat.log2 (t + 2) + 1)

/-- View a coded zero-error machine `m` with time bound `T` as a `ZPAdviceMachine`. -/
def ClockedZPPModel.toMachine (S : ClockedZPPModel) (m : S.Code) (T : Nat → Nat) :
    ZPAdviceMachine where
  run := fun x α r => S.eval m x α r (T x.length)
  timeBound := T

/-- Concrete zero-error class `ZPTIME(O(T(n)))/a(n)` in model `S`. -/
def InZPTIMEAdvice (S : ClockedZPPModel) (T a : Nat → Nat) (L : BitWord → Bool) : Prop :=
  ∃ (m : S.Code) (C : Nat) (α : Nat → BitWord),
    1 ≤ C ∧
    (∀ n, (α n).length = a n) ∧
    DecidesZPP (S.toMachine m (fun n => C * (T n + n + 1))) L α

/-- Concrete `ZPTIME(O(T(n)))/1`: one bit of non-uniform advice per input length. -/
def InZPTIME1 (S : ClockedZPPModel) (T : Nat → Nat) (L : BitWord → Bool) : Prop :=
  InZPTIMEAdvice S T (fun _ => 1) L

/-! ### Semantic-Class Diagonalization Obstruction -/

/-- A machine that outputs its first random coin bit (`r[0]`) on every input, yielding exact
acceptance probability `1 / 2` whenever `T(|x|) ≥ 1`. -/
def fairCoinMachine (T : Nat → Nat) : ProbAdviceMachine where
  run := fun _ _ r => r.headD false
  timeBound := T

/-- The leading bit of `bitsOfFin t r` equals `r.val.testBit 0` whenever `t ≥ 1`. -/
private theorem headD_bitsOfFin_eq_testBit0 (t : Nat) (ht : 1 ≤ t) (r : Fin (2 ^ t)) :
    (bitsOfFin t r).headD false = r.val.testBit 0 := by
  have hlen : 0 < (bitsOfFin t r).length := by simp [bitsOfFin_length]; omega
  cases h : bitsOfFin t r with
  | nil => simp [h] at hlen
  | cons b bs =>
      have hget : (bitsOfFin t r)[0]'hlen = b := by simp [h]
      have hof : (bitsOfFin t r)[0]'hlen = r.val.testBit 0 := by
        simp [bitsOfFin]
      simpa [List.headD] using hget.symm.trans hof

/-- Whenever `T(|x|) ≥ 1`, `fairCoinMachine T` has exact acceptance probability `1 / 2`,
strictly inside the forbidden gap `(1 / 3, 2 / 3)`. -/
theorem accProb_fairCoinMachine (T : Nat → Nat) (x α : BitWord) (hT : 1 ≤ T x.length) :
    accProb (fairCoinMachine T) x α = 1 / 2 := by
  set t := T x.length
  obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hcard : accCount (fairCoinMachine T) x α = 2 ^ k := by
    let f : Fin (2 ^ k) → Fin (2 ^ t) := fun u =>
      ⟨2 * u.val + 1, by
        rw [hk, Nat.pow_succ]
        have := u.isLt
        omega⟩
    have hbij :
        (Finset.univ : Finset (Fin (2 ^ k))).card =
        (Finset.univ.filter fun r : Fin (2 ^ t) =>
          (bitsOfFin t r).headD false = true).card := by
      refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [headD_bitsOfFin_eq_testBit0 t hT (f u), Nat.testBit_zero]
        simp [f, Nat.mul_add_mod_self_left]
      · intro u₁ _ u₂ _ heq
        ext
        have hval := congrArg Fin.val heq
        simp only [f] at hval
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [headD_bitsOfFin_eq_testBit0 t hT r, Nat.testBit_zero] at hr
        have hmod : r.val % 2 = 1 := by simpa using hr
        have hlt : r.val < 2 ^ (k + 1) := hk ▸ r.isLt
        refine ⟨⟨r.val / 2, by
          rw [Nat.pow_succ] at hlt
          omega⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [f]
        omega
    have hcard_eq :
        accCount (fairCoinMachine T) x α =
        (Finset.univ.filter fun r : Fin (2 ^ t) => (bitsOfFin t r).headD false = true).card :=
      accCount_eq_card_filter (fairCoinMachine T) x α _ (fun _ => Iff.rfl)
    rw [hcard_eq, ← hbij]
    simp
  unfold accProb
  rw [hcard]
  have ht : (fairCoinMachine T).timeBound x.length = k + 1 := hk
  rw [ht, pow_succ]
  have h2k : (2 ^ k : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat k)
  push_cast
  field_simp [h2k]

/-- **Semantic-Class Diagonalization Obstruction (Pointwise):** any direct diagonalizer `D`
that complements a machine `M` violating the `BPTIME` promise (`1/3 < accProb M < 2/3`)
necessarily violates the `BPTIME` promise itself (`1/3 < accProb D < 2/3`). -/
theorem direct_complement_preserves_promise_violation (M : ProbAdviceMachine) (x α : BitWord)
    (hviol : ¬ HasBPPPromiseAt M x α) :
    ¬ HasBPPPromiseAt (complementMachine M) x α := by
  intro hcomp
  apply hviol
  rw [HasBPPPromiseAt, accProb_complement] at hcomp
  unfold HasBPPPromiseAt
  rcases hcomp with hhi | hlo
  · right; linarith
  · left; linarith

/-- **Semantic-Class Diagonalization Obstruction (Universal Enumerator Barrier):**
in any `ClockedProbModel` containing a fair-coin machine `m_half`, no direct diagonalizer `D`
whose acceptance probability on witness input `x_i` equals `1 - accProb (M_i, x_i)` for every
enumerated code `i` can satisfy the `BPTIME` promise on all inputs. -/
theorem no_direct_universal_diag_preserves_bpp_promise (S : ClockedProbModel) (T : Nat → Nat)
    (m_half : S.Code) (hm_half : ∀ x α r, 1 ≤ T x.length →
      S.eval m_half x α r (T x.length) = r.headD false)
    (D : ProbAdviceMachine) (α : Nat → BitWord) (witness : Nat → BitWord)
    (hT : ∀ i, 1 ≤ T (witness i).length)
    (hdiag : ∀ i : Nat,
      accProb D (witness i) (α (witness i).length) =
      1 - accProb (S.toMachine (S.decode i) T) (witness i) (α (witness i).length)) :
    ¬ (∀ x : BitWord, HasBPPPromiseAt D x (α x.length)) := by
  intro hprom
  let i₀ := S.encode m_half
  let x₀ := witness i₀
  have hcnt :
      accCount (S.toMachine (S.decode i₀) T) x₀ (α x₀.length) =
      accCount (fairCoinMachine T) x₀ (α x₀.length) := by
    unfold accCount ClockedProbModel.toMachine fairCoinMachine
    simp only [i₀, S.decode_encode]
    congr 1
    ext r
    simp [hm_half x₀ (α x₀.length) _ (hT i₀)]
  have hEq :
      accProb (S.toMachine (S.decode i₀) T) x₀ (α x₀.length) =
      accProb (fairCoinMachine T) x₀ (α x₀.length) := by
    unfold accProb
    rw [hcnt]
    rfl
  have hhalf : accProb (fairCoinMachine T) x₀ (α x₀.length) = 1 / 2 :=
    accProb_fairCoinMachine T x₀ (α x₀.length) (hT i₀)
  have hD : accProb D x₀ (α x₀.length) = 1 / 2 := by
    have := hdiag i₀
    rw [hEq, hhalf] at this
    linarith
  have hpx := hprom x₀
  unfold HasBPPPromiseAt at hpx
  rcases hpx with hhi | hlo <;> linarith

/-- **Quantitative Coin-Sampling Obstruction:** on any input length with `T(|x|) ≥ 2`, two
clocked probabilistic machines can agree on strictly more than `2 / 3` of all `2 ^ T(|x|)`
random coin strings while one satisfies `HasBPPPromiseAt` (`accProb = 1`) and the other
violates it (`accProb = 1 / 2`), showing that a small sample of coin strings cannot certify
the semantic `BPTIME` promise. -/
theorem promise_untestable_from_half_coins (T : Nat → Nat) (x α : BitWord)
    (hT : 1 ≤ T x.length) :
    HasBPPPromiseAt (constMachine true T) x α ∧
    ¬ HasBPPPromiseAt (fairCoinMachine T) x α ∧
    (Finset.univ.filter fun r : Fin (2 ^ T x.length) =>
      (constMachine true T).run x α (bitsOfFin (T x.length) r) =
      (fairCoinMachine T).run x α (bitsOfFin (T x.length) r)).card * 2 =
      2 ^ T x.length := by
  refine ⟨Or.inl (by rw [accProb_const_true]; norm_num), ?_, ?_⟩
  · intro hp
    have hh := accProb_fairCoinMachine T x α hT
    unfold HasBPPPromiseAt at hp
    rcases hp with hhi | hlo <;> linarith
  · have hh := accProb_fairCoinMachine T x α hT
    unfold accProb at hh
    have hpos : (0 : ℚ) < (2 ^ T x.length : ℚ) := two_pow_pos_rat _
    have hcnt_q : (accCount (fairCoinMachine T) x α : ℚ) * 2 = (2 ^ T x.length : ℚ) := by
      have := (div_eq_iff (ne_of_gt hpos)).mp hh
      linarith
    have hcnt : accCount (fairCoinMachine T) x α * 2 = 2 ^ T x.length := by
      exact_mod_cast hcnt_q
    have heq :
        (Finset.univ.filter fun r : Fin (2 ^ T x.length) =>
          (constMachine true T).run x α (bitsOfFin (T x.length) r) =
          (fairCoinMachine T).run x α (bitsOfFin (T x.length) r)) =
        (Finset.univ.filter fun r : Fin (2 ^ T x.length) =>
          (fairCoinMachine T).run x α (bitsOfFin (T x.length) r) = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, constMachine]
      cases h : (fairCoinMachine T).run x α (bitsOfFin (T x.length) r) <;> simp [h]
    rw [heq]
    exact hcnt

end PNP.FS04ProbabilisticAdviceMachineCore
