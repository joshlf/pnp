/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zachos–Fürer (1987) Core: Clocked Word Predicates & Probabilistic Quantifier Calculus

This module formalizes the foundational complexity-theoretic operator calculus of Stathis Zachos
and Martin Fürer, *"Probabilistic quantifiers vs. distrustful adversaries"*, *7th Conference on
Foundations of Software Technology and Theoretical Computer Science (FSTTCS '87)*, Lecture Notes
in Computer Science **287**, pp. 443–455, 1987 (`doi:10.1007/3-540-18625-5_67`).

## Contents

1. **Section 1 (Clocked Polynomial-Time Word Predicates — `WordProg`, `PolyPred`):**
   An explicit executable word-expression language `WordProg` with pairing, slicing, XOR,
   Boolean combinators, bounded odd-majority voting (`majOddLoop`), bounded universal
   conjunction (`allLoop`), and bounded existential disjunction (`anyLoop`), paired with explicit
   polynomial bounds `PolyBound`, the base deterministic class `ClassP`, and the uniform
   polynomial-closure predicate `PolyClosed 𝒞` preserved by `ClassP`, `ComplClass`, `ExistsOp`,
   `ForallOp`, `ClassSigmaP`, `ClassPiP`, and `ClassPH`.
2. **Section 2 (Zachos–Fürer Quantifier Operators over Complexity Classes `𝒞`):**
   Exact finite-coin rational probability (`probTrue = countTrue / 2^m`) over `Fin m → Bool`,
   defining the five quantifier operators:
   - Existential `ExistsOp 𝒞` (`∃ · 𝒞`),
   - Universal `ForallOp 𝒞` (`∀ · 𝒞`),
   - Overwhelming-majority / two-sided probabilistic `ProbOp 𝒞` (`∃⁺ · 𝒞` / `BP · 𝒞`,
     thresholds `≥ 3/4` vs `≤ 1/4`),
   - One-sided random `OneSidedProbOp 𝒞` (`∃ᴿ · 𝒞` / `RP · 𝒞`, thresholds `≥ 1/2` vs `= 0`),
   - Zero-false-negative co-random `CoRandomOp 𝒞` (`∀ᴿ · 𝒞` / `coRP · 𝒞`, thresholds `= 1` vs
     `≤ 1/2`),
   together with `ClassNP`, `ClassCoNP`, `ClassBPP`, `ClassRP`, `ClassCoRP`, `ClassAM`,
   `ClassAM1`, `ClassMA`, `ClassCoAM`, `ClassSigmaP`, `ClassPiP`, and `ClassPH`.
3. **Section 3 (Exact Pure-`ℚ` MGF Chernoff Amplification — `zf87_bp_amplification`):**
   Parametric pure-`ℕ`/`ℚ` moment-generating-function Chernoff bound yielding both exponential
   amplification (`3/4 vs 1/4 → 1 - 2^{-q(n)} vs 2^{-q(n)}`) and constant-gap boosting
   (`11/16 vs 5/16 → 3/4 vs 1/4`) for any `PolyClosed` class `𝒞`, plus one-sided exponential
   amplification for `∃ᴿ · 𝒞` and `∀ᴿ · 𝒞`.
4. **Section 4 (Operator Algebra Identities — `zf87_operator_identities`):**
   Exact proofs of idempotence `∃⁺ · ∃⁺ · 𝒞 = ∃⁺ · 𝒞`, `∃ᴿ · ∃ᴿ · 𝒞 = ∃ᴿ · 𝒞`,
   `∀ᴿ · ∀ᴿ · 𝒞 = ∀ᴿ · 𝒞`, `∃ · ∃ · 𝒞 = ∃ · 𝒞`, `∀ · ∀ · 𝒞 = ∀ · 𝒞`, self-duality
   `ComplClass (∃⁺ · 𝒞) = ∃⁺ · (ComplClass 𝒞)`, dualities
   `ComplClass (∃ · 𝒞) = ∀ · (ComplClass 𝒞)` and `ComplClass (∃ᴿ · 𝒞) = ∀ᴿ · (ComplClass 𝒞)`,
   and the exact identifications `∃ · P = NP`, `∃⁺ · P = BPP`, `∃⁺ · NP = AM`, `∃ · ∃⁺ · P = MA`.
-/

namespace PNP.ZF87

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Words, Pairing Codecs, Polynomial Bounds, and `WordProg` -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- Fixed-length binary vector of `m` bits. -/
abbrev BinVec (m : ℕ) := Fin m → Bool

/-- A language is a Boolean decision predicate on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class is a predicate on languages. -/
abbrev LangClass := Lang → Prop

/-- Unary encoding of a natural number `j` as `j` copies of `true` (length `= j`). -/
def unary (j : ℕ) : Word := List.replicate j true

/-- `unary j` has length `j`. -/
@[simp] theorem unary_length (j : ℕ) : (unary j).length = j := List.length_replicate

/-- Monotone polynomial bound `c * (n + 1)^k + c` (always `≥ 1` since `0 < c`). -/
structure PolyBound where
  -- Leading and additive constant `c`.
  c : ℕ
  -- Polynomial degree `k`.
  k : ℕ
  -- Positivity witness ensuring `eval n ≥ 1` for all `n`.
  hc : 0 < c := by decide
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ :=
  p.c * (n + 1) ^ p.k + p.c

/-- `PolyBound.eval` is always strictly positive. -/
theorem PolyBound.eval_pos (p : PolyBound) (n : ℕ) : 0 < p.eval n := by
  have := p.hc
  unfold PolyBound.eval
  omega

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  have h1 : (a + 1) ^ p.k ≤ (b + 1) ^ p.k := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.k
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.c h1) p.c

/-- Pointwise sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound where
  c := p.c + q.c
  k := max p.k q.k
  hc := Nat.add_pos_left p.hc q.c

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_eval (p q : PolyBound) (n : ℕ) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  dsimp only
  have h1 : (n + 1) ^ p.k ≤ (n + 1) ^ max p.k q.k :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p.k q.k)
  have h2 : (n + 1) ^ q.k ≤ (n + 1) ^ max p.k q.k :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right p.k q.k)
  have hm1 : p.c * (n + 1) ^ p.k ≤ p.c * (n + 1) ^ max p.k q.k := Nat.mul_le_mul_left _ h1
  have hm2 : q.c * (n + 1) ^ q.k ≤ q.c * (n + 1) ^ max p.k q.k := Nat.mul_le_mul_left _ h2
  have hdist : (p.c + q.c) * (n + 1) ^ max p.k q.k =
      p.c * (n + 1) ^ max p.k q.k + q.c * (n + 1) ^ max p.k q.k := Nat.add_mul ..
  omega

/-- Product of two polynomial bounds dominating `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound where
  c := 4 * p.c * q.c
  k := p.k + q.k
  hc := by have := p.hc; have := q.hc; positivity

/-- `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
theorem PolyBound.le_mul_eval (p q : PolyBound) (n : ℕ) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  dsimp only
  have hp1 : 1 ≤ (n + 1) ^ p.k := Nat.one_le_pow p.k (n + 1) (Nat.succ_pos n)
  have hq1 : 1 ≤ (n + 1) ^ q.k := Nat.one_le_pow q.k (n + 1) (Nat.succ_pos n)
  have hpe : p.c * (n + 1) ^ p.k + p.c ≤ 2 * p.c * (n + 1) ^ p.k := by
    have h1 : p.c ≤ p.c * (n + 1) ^ p.k := Nat.le_mul_of_pos_right p.c hp1
    have h2 : 2 * p.c * (n + 1) ^ p.k = p.c * (n + 1) ^ p.k + p.c * (n + 1) ^ p.k := by ring
    omega
  have hqe : q.c * (n + 1) ^ q.k + q.c ≤ 2 * q.c * (n + 1) ^ q.k := by
    have h1 : q.c ≤ q.c * (n + 1) ^ q.k := Nat.le_mul_of_pos_right q.c hq1
    have h2 : 2 * q.c * (n + 1) ^ q.k = q.c * (n + 1) ^ q.k + q.c * (n + 1) ^ q.k := by ring
    omega
  calc (p.c * (n + 1) ^ p.k + p.c) * (q.c * (n + 1) ^ q.k + q.c)
      ≤ (2 * p.c * (n + 1) ^ p.k) * (2 * q.c * (n + 1) ^ q.k) := Nat.mul_le_mul hpe hqe
    _ = 4 * p.c * q.c * (n + 1) ^ (p.k + q.k) := by rw [pow_add]; ring
    _ ≤ 4 * p.c * q.c * (n + 1) ^ (p.k + q.k) + 4 * p.c * q.c := Nat.le_add_right ..

/-- Constant polynomial bound returning `2 * c ≥ c`. -/
def PolyBound.const (c : ℕ) (hc : 0 < c := by decide) : PolyBound where
  c := c
  k := 0
  hc := hc

/-- `c ≤ (PolyBound.const c hc).eval n`. -/
theorem PolyBound.le_const_eval (c : ℕ) (hc : 0 < c) (n : ℕ) :
    c ≤ (PolyBound.const c hc).eval n := by
  unfold PolyBound.eval PolyBound.const
  simp

/-- Linear polynomial bound dominating `a * n + b`. -/
def PolyBound.linear (a b : ℕ) : PolyBound where
  c := a + b + 1
  k := 1
  hc := Nat.succ_pos _

/-- `a * n + b ≤ (PolyBound.linear a b).eval n`. -/
theorem PolyBound.le_linear_eval (a b n : ℕ) : a * n + b ≤ (PolyBound.linear a b).eval n := by
  unfold PolyBound.eval PolyBound.linear
  dsimp only
  have h : (a + b + 1) * (n + 1) ^ 1 = a * n + b * n + n + a + b + 1 := by ring
  omega

/-- Composition bound dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound where
  c := p.c * (2 * q.c + 1) ^ p.k + p.c
  k := p.k * q.k
  hc := by have := p.hc; positivity

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp_eval (p q : PolyBound) (n : ℕ) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have hq1 : 1 ≤ (n + 1) ^ q.k := Nat.one_le_pow q.k (n + 1) (Nat.succ_pos n)
  have hstep : q.c * (n + 1) ^ q.k + q.c + 1 ≤ (2 * q.c + 1) * (n + 1) ^ q.k := by
    have h1 : q.c ≤ q.c * (n + 1) ^ q.k := Nat.le_mul_of_pos_right q.c hq1
    have hmul : (2 * q.c + 1) * (n + 1) ^ q.k =
        q.c * (n + 1) ^ q.k + q.c * (n + 1) ^ q.k + (n + 1) ^ q.k := by ring
    omega
  have hpow : (q.c * (n + 1) ^ q.k + q.c + 1) ^ p.k ≤
      ((2 * q.c + 1) * (n + 1) ^ q.k) ^ p.k := Nat.pow_le_pow_left hstep p.k
  have hrew : ((2 * q.c + 1) * (n + 1) ^ q.k) ^ p.k =
      (2 * q.c + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm q.k p.k]
  have h1 : p.c * (q.c * (n + 1) ^ q.k + q.c + 1) ^ p.k ≤
      p.c * (2 * q.c + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by
    calc p.c * (q.c * (n + 1) ^ q.k + q.c + 1) ^ p.k
        ≤ p.c * ((2 * q.c + 1) ^ p.k * (n + 1) ^ (p.k * q.k)) := by
          rw [← hrew]; exact Nat.mul_le_mul_left p.c hpow
      _ = p.c * (2 * q.c + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by ring
  have h2 : p.c ≤ p.c * (n + 1) ^ (p.k * q.k) :=
    Nat.le_mul_of_pos_right p.c (Nat.one_le_pow _ _ (Nat.succ_pos n))
  have hdist : (p.c * (2 * q.c + 1) ^ p.k + p.c) * (n + 1) ^ (p.k * q.k) =
      p.c * (2 * q.c + 1) ^ p.k * (n + 1) ^ (p.k * q.k) + p.c * (n + 1) ^ (p.k * q.k) :=
    Nat.add_mul ..
  omega

/-- Exact scalar multiple `a * p.eval n` wrapped as a `PolyBound` (when `0 < a`). -/
def PolyBound.scale (a : ℕ) (p : PolyBound) (ha : 0 < a := by decide) : PolyBound where
  c := a * p.c
  k := p.k
  hc := Nat.mul_pos ha p.hc

/-- `(p.scale a ha).eval n = a * p.eval n`. -/
@[simp] theorem PolyBound.scale_eval (a : ℕ) (p : PolyBound) (ha : 0 < a) (n : ℕ) :
    (p.scale a ha).eval n = a * p.eval n := by
  unfold PolyBound.eval PolyBound.scale; ring

/-- Self-delimiting bit-doubling pairing of two words: each bit `b` of `u` is encoded as
`[true, b]`, terminated by `[false]`, followed by `v`. -/
def pairWord (u v : Word) : Word :=
  u.flatMap (fun b => [true, b]) ++ (false :: v)

/-- Inverse first-projection of `pairWord`. -/
def fstWord : Word → Word
  | true :: b :: rest => b :: fstWord rest
  | _ => []

/-- Inverse second-projection of `pairWord`. -/
def sndWord : Word → Word
  | true :: _ :: rest => sndWord rest
  | false :: rest => rest
  | _ => []

/-- Exact length formula for `pairWord u v`. -/
theorem pairWord_length (u v : Word) : (pairWord u v).length = 2 * u.length + 1 + v.length := by
  unfold pairWord
  induction u with
  | nil => simp; omega
  | cons b bs ih => simp [ih]; omega

/-- First projection recovers `u` from `pairWord u v`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  unfold pairWord
  induction u with
  | nil => simp [fstWord]
  | cons b bs ih => simp [fstWord, ih]

/-- Second projection recovers `v` from `pairWord u v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  unfold pairWord
  induction u with
  | nil => simp [sndWord]
  | cons b bs ih => simp [sndWord, ih]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨by simpa using congrArg fstWord h, by simpa using congrArg sndWord h⟩

/-- Length of `fstWord w` is bounded by `w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  match w with
  | [] => simp [fstWord]
  | [false] => simp [fstWord]
  | [true] => simp [fstWord]
  | false :: _ :: _ => simp [fstWord]
  | true :: b :: rest =>
    have ih := fstWord_length_le rest
    simp [fstWord]; omega

/-- Length of `sndWord w` is bounded by `w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  match w with
  | [] => simp [sndWord]
  | [false] => simp [sndWord]
  | [true] => simp [sndWord]
  | false :: _ => simp [sndWord]
  | true :: _ :: rest =>
    have ih := sndWord_length_le rest
    simp [sndWord]; omega

/-- Bitwise XOR on fixed-length `BinVec m`. -/
def vecXor {m : ℕ} (u v : BinVec m) : BinVec m :=
  fun i => xor (u i) (v i)

/-- `vecXor` is commutative. -/
theorem vecXor_comm {m : ℕ} (u v : BinVec m) : vecXor u v = vecXor v u := by
  funext i; simp [vecXor, Bool.xor_comm]

/-- `vecXor` is associative. -/
theorem vecXor_assoc {m : ℕ} (u v w : BinVec m) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; simp [vecXor]

/-- `vecXor` cancels with itself. -/
@[simp] theorem vecXor_self {m : ℕ} (u : BinVec m) : vecXor u u = fun _ => false := by
  funext i; simp [vecXor]

/-- `vecXor (vecXor u v) v = u`. -/
@[simp] theorem vecXor_cancel_right {m : ℕ} (u v : BinVec m) : vecXor (vecXor u v) v = u := by
  funext i; simp [vecXor]

/-- `vecXor u (vecXor u v) = v`. -/
@[simp] theorem vecXor_cancel_left {m : ℕ} (u v : BinVec m) : vecXor u (vecXor u v) = v := by
  funext i; simp [vecXor]

/-- Fixed-shift translation `r ↦ vecXor r s` is an involution hence an equivalence on `BinVec m`. -/
def vecXorEquiv {m : ℕ} (s : BinVec m) : BinVec m ≃ BinVec m where
  toFun r := vecXor r s
  invFun r := vecXor r s
  left_inv r := vecXor_cancel_right r s
  right_inv r := vecXor_cancel_right r s

/-- Converts a `BinVec m` into an explicit `Word` of length `m`. -/
def vecToWord {m : ℕ} (v : BinVec m) : Word := List.ofFn v

/-- `vecToWord v` always has length `m`. -/
@[simp] theorem vecToWord_length {m : ℕ} (v : BinVec m) : (vecToWord v).length = m :=
  List.length_ofFn

/-- Converts a `Word` into a `BinVec m` by reading the first `m` bits (padding with `false`). -/
def wordToVec (m : ℕ) (w : Word) : BinVec m :=
  fun i => w.getD i.1 false

/-- `wordToVec m (vecToWord v) = v`. -/
@[simp] theorem wordToVec_vecToWord {m : ℕ} (v : BinVec m) : wordToVec m (vecToWord v) = v := by
  funext i
  simp [wordToVec, vecToWord, List.getD_eq_getElem?_getD, i.2]

/-- Extracts a contiguous length-`len` slice from `w` starting at `offset`, padded with `false`. -/
def sliceWord (w : Word) (offset len : ℕ) : Word :=
  List.ofFn (fun i : Fin len => w.getD (offset + i.1) false)

/-- `sliceWord w offset len` always has length `len`. -/
@[simp] theorem sliceWord_length (w : Word) (offset len : ℕ) :
    (sliceWord w offset len).length = len :=
  List.length_ofFn

/-- Prefix-slicing a `BinVec m` of length `m` at `len ≤ m` recovers the length-`len` prefix. -/
theorem sliceWord_zero_vecToWord {m len : ℕ} (h : len ≤ m) (v : BinVec m) :
    sliceWord (vecToWord v) 0 len = vecToWord (fun i : Fin len => v ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) := by
  apply List.ext_getElem
  · simp [sliceWord, vecToWord]
  · intro i h1 h2
    have hi : i < len := by simpa [vecToWord] using h2
    have him : i < m := Nat.lt_of_lt_of_le hi h
    simp [sliceWord, vecToWord, List.getD_eq_getElem?_getD, him]

/-- Zero-padding a `BinVec len` to a longer `BinVec m` (`len ≤ m`). -/
def padVec {len m : ℕ} (v : BinVec len) : BinVec m :=
  fun i => if h : i.1 < len then v ⟨i.1, h⟩ else false

/-- Slicing a zero-padded `BinVec` back to its original length `len ≤ m` recovers `vecToWord v`. -/
theorem sliceWord_zero_padVec {len m : ℕ} (h : len ≤ m) (v : BinVec len) :
    sliceWord (vecToWord (padVec (m := m) v)) 0 len = vecToWord v := by
  rw [sliceWord_zero_vecToWord h]
  congr 1
  funext i
  simp [padVec, i.2]

/-- Concatenates `t` fixed-length vectors `Fin t → BinVec m` into a single `BinVec (t * m)`. -/
def flattenVec {t m : ℕ} (rs : Fin t → BinVec m) : BinVec (t * m) :=
  fun idx =>
    if hm : 0 < m then
      rs ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩ ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    else
      false

/-- Splits a `BinVec (t * m)` into `t` blocks of length `m`. -/
def unflattenVec {t m : ℕ} (r : BinVec (t * m)) : Fin t → BinVec m :=
  fun j i => r ⟨j.1 * m + i.1, by
    have hj : j.1 + 1 ≤ t := j.2
    have hmul : (j.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m hj
    have hadd : j.1 * m + m = (j.1 + 1) * m := by ring
    omega⟩

/-- `unflattenVec (flattenVec rs) = rs`. -/
@[simp] theorem unflattenVec_flattenVec {t m : ℕ} (rs : Fin t → BinVec m) :
    unflattenVec (flattenVec rs) = rs := by
  funext j i
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  have hdiv : (j.1 * m + i.1) / m = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, Nat.add_zero]
  have hmod : (j.1 * m + i.1) % m = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  simp [unflattenVec, flattenVec, hm, hdiv, hmod]

/-- `flattenVec (unflattenVec r) = r`. -/
@[simp] theorem flattenVec_unflattenVec {t m : ℕ} (r : BinVec (t * m)) :
    flattenVec (unflattenVec r) = r := by
  funext idx
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    have := idx.2
    simp at this
  simp only [flattenVec, unflattenVec, hm, ↓reduceDIte]
  congr 1
  apply Fin.ext
  have := Nat.div_add_mod idx.1 m
  linarith

/-- Equivalence `BinVec (t * m) ≃ (Fin t → BinVec m)` for product-space coin splitting. -/
def blockEquiv (t m : ℕ) : BinVec (t * m) ≃ (Fin t → BinVec m) where
  toFun := unflattenVec
  invFun := flattenVec
  left_inv := flattenVec_unflattenVec
  right_inv := unflattenVec_flattenVec

/-- `sliceWord (vecToWord (flattenVec rs)) (j.1 * m) m = vecToWord (rs j)`. -/
theorem sliceWord_flattenVec {t m : ℕ} (rs : Fin t → BinVec m) (j : Fin t) :
    sliceWord (vecToWord (flattenVec rs)) (j.1 * m) m = vecToWord (rs j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sliceWord, vecToWord]
  · apply List.ext_getElem
    · simp [sliceWord, vecToWord]
    · intro i h1 h2
      have hi : i < m := by simpa [vecToWord] using h2
      have hlt : j.1 * m + i < t * m := by
        have hj : j.1 + 1 ≤ t := j.2
        have hmul : (j.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m hj
        have hadd : j.1 * m + m = (j.1 + 1) * m := by ring
        omega
      have hdiv : (j.1 * m + i) / m = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, Nat.add_zero]
      simp [sliceWord, vecToWord, List.getD_eq_getElem?_getD, hlt, flattenVec, hm, hdiv,
        Nat.mod_eq_of_lt hi]

/-- `sliceWord (vecToWord r) (j.1 * m) m = vecToWord (unflattenVec r j)`. -/
theorem sliceWord_unflattenVec {t m : ℕ} (r : BinVec (t * m)) (j : Fin t) :
    sliceWord (vecToWord r) (j.1 * m) m = vecToWord (unflattenVec r j) := by
  conv_lhs => rw [← flattenVec_unflattenVec r]
  exact sliceWord_flattenVec (unflattenVec r) j

/-- Concatenates two fixed-length vectors `BinVec a` and `BinVec b` into `BinVec (a + b)`. -/
def concatVec {a b : ℕ} (u : BinVec a) (v : BinVec b) : BinVec (a + b) :=
  fun i => if h : i.1 < a then u ⟨i.1, h⟩ else v ⟨i.1 - a, by omega⟩

/-- Left projection of `BinVec (a + b)`. -/
def splitLeft {a b : ℕ} (w : BinVec (a + b)) : BinVec a :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩

/-- Right projection of `BinVec (a + b)`. -/
def splitRight {a b : ℕ} (w : BinVec (a + b)) : BinVec b :=
  fun i => w ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩

/-- `splitLeft (concatVec u v) = u`. -/
@[simp] theorem splitLeft_concatVec {a b : ℕ} (u : BinVec a) (v : BinVec b) :
    splitLeft (concatVec u v) = u := by
  funext i; simp [splitLeft, concatVec, i.2]

/-- `splitRight (concatVec u v) = v`. -/
@[simp] theorem splitRight_concatVec {a b : ℕ} (u : BinVec a) (v : BinVec b) :
    splitRight (concatVec u v) = v := by
  funext i; simp [splitRight, concatVec]

/-- Equivalence `BinVec (a + b) ≃ BinVec a × BinVec b`. -/
def splitEquiv (a b : ℕ) : BinVec (a + b) ≃ BinVec a × BinVec b where
  toFun w := (splitLeft w, splitRight w)
  invFun p := concatVec p.1 p.2
  left_inv w := by
    funext i
    simp only [concatVec, splitLeft, splitRight]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    simp

/-- Slicing `vecToWord w` at offset `0` of length `a` extracts `splitLeft w`. -/
theorem sliceWord_splitLeft {a b : ℕ} (w : BinVec (a + b)) :
    sliceWord (vecToWord w) 0 a = vecToWord (splitLeft w) := by
  rw [sliceWord_zero_vecToWord (Nat.le_add_right a b)]
  rfl

/-- Slicing `vecToWord w` at offset `a` of length `b` extracts `splitRight w`. -/
theorem sliceWord_splitRight {a b : ℕ} (w : BinVec (a + b)) :
    sliceWord (vecToWord w) a b = vecToWord (splitRight w) := by
  apply List.ext_getElem
  · simp [sliceWord, vecToWord]
  · intro i h1 h2
    simp [sliceWord, vecToWord, splitRight, List.getD_eq_getElem?_getD]

/-- Bitwise XOR on two `Word`s, agreeing with `vecXor` on equal-length words. -/
def xorWordList : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorWordList as bs

/-- Length of `xorWordList u v` is `min u.length v.length`. -/
theorem xorWordList_length (u v : Word) : (xorWordList u v).length = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [xorWordList]
  | cons a as ih =>
    cases v with
    | nil => simp [xorWordList]
    | cons b bs => simp [xorWordList, ih, Nat.succ_min_succ]

/-- `xorWordList` agrees with `vecXor` under `vecToWord`. -/
theorem xorWordList_vecToWord {m : ℕ} (u v : BinVec m) :
    xorWordList (vecToWord u) (vecToWord v) = vecToWord (vecXor u v) := by
  apply List.ext_getElem
  · simp [xorWordList_length, vecToWord]
  · intro i h1 h2
    have hi : i < m := by simpa [vecToWord] using h2
    have haux : ∀ (n : ℕ) (a b : BinVec n) (idx : ℕ) (hidx : idx < n),
        (xorWordList (List.ofFn a) (List.ofFn b)).getD idx false =
          xor (a ⟨idx, hidx⟩) (b ⟨idx, hidx⟩) := by
      intro n
      induction n with
      | zero => intro _ _ _ h; omega
      | succ k ih =>
        intro a b idx hidx
        cases idx with
        | zero => simp [List.ofFn_succ, xorWordList]
        | succ j =>
          simp only [List.ofFn_succ, xorWordList, List.getD_cons_succ]
          exact ih (fun r => a r.succ) (fun r => b r.succ) j (Nat.lt_of_succ_lt_succ hidx)
    have hget : (xorWordList (vecToWord u) (vecToWord v))[i]'h1 =
        (xorWordList (vecToWord u) (vecToWord v)).getD i false := by
      simp [List.getD_eq_getElem?_getD, h1]
    rw [hget, vecToWord, vecToWord, haux m u v i hi]
    simp [vecToWord, vecXor]

/-- Polynomial-time executable word-program AST (`WordProg`) operating on binary words with
statically bounded polynomial output length and step count. -/
inductive WordProg where
  -- Returns the input word.
  | input : WordProg
  -- Constant binary word literal.
  | const : Word → WordProg
  -- First projection of `pairWord`.
  | fst : WordProg → WordProg
  -- Second projection of `pairWord`.
  | snd : WordProg → WordProg
  -- Pairing constructor `pairWord`.
  | pair : WordProg → WordProg → WordProg
  -- Concatenation of two words.
  | append : WordProg → WordProg → WordProg
  -- Bitwise XOR of two words.
  | xorWords : WordProg → WordProg → WordProg
  -- Extracts `sliceWord (data x) (offB.eval (offBase x).length) (lenB.eval (lenBase x).length)`.
  | polySlice : (data : WordProg) → (offB : PolyBound) → (offBase : WordProg) →
      (lenB : PolyBound) → (lenBase : WordProg) → WordProg
  -- Extracts `sliceWord (data x) 0 (lenB.eval (lenBase x).length)` (zero-offset prefix).
  | prefixSlice : (data : WordProg) → (lenB : PolyBound) → (lenBase : WordProg) → WordProg
  -- Extracts block `j = (idx x).length` of width `wB.eval (base x).length` from `data x`.
  | blockSlice : (data idx : WordProg) → (wB : PolyBound) → (base : WordProg) → WordProg
  -- Boolean NOT on the head bit (`[!b]`).
  | notBit : WordProg → WordProg
  -- Boolean AND on head bits.
  | andBit : WordProg → WordProg → WordProg
  -- Boolean OR on head bits.
  | orBit : WordProg → WordProg → WordProg
  -- Exact equality test returning `[decide (u = v)]`.
  | eqWord : WordProg → WordProg → WordProg
  -- Conditional branching on the head bit of the condition word.
  | iteBit : WordProg → WordProg → WordProg → WordProg
  -- Sequential composition `g(f(x))`.
  | comp : WordProg → WordProg → WordProg
  -- Bounded odd-majority loop over `N = 2 * tB.eval (sizeArg x).length + 1` indices:
  -- returns `[decide (N < 2 * hits)]` where `hits` counts `j < N` with
  -- `(body (pairWord x (unary j))).headD false = true`.
  | majOddLoop : (tB : PolyBound) → (sizeArg body : WordProg) → WordProg
  -- Bounded conjunction loop over `t = tB.eval (sizeArg x).length` indices.
  | allLoop : (tB : PolyBound) → (sizeArg body : WordProg) → WordProg
  -- Bounded disjunction loop over `t = tB.eval (sizeArg x).length` indices.
  | anyLoop : (tB : PolyBound) → (sizeArg body : WordProg) → WordProg
  deriving Repr

/-- Exact deterministic evaluation semantics of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .input, x => x
  | .const w, _ => w
  | .fst p, x => fstWord (p.eval x)
  | .snd p, x => sndWord (p.eval x)
  | .pair p q, x => pairWord (p.eval x) (q.eval x)
  | .append p q, x => p.eval x ++ q.eval x
  | .xorWords p q, x => xorWordList (p.eval x) (q.eval x)
  | .polySlice d offB offBase lenB lenBase, x =>
    sliceWord (d.eval x) (offB.eval (offBase.eval x).length) (lenB.eval (lenBase.eval x).length)
  | .prefixSlice d lenB lenBase, x =>
    sliceWord (d.eval x) 0 (lenB.eval (lenBase.eval x).length)
  | .blockSlice d idx wB base, x =>
    let w := wB.eval (base.eval x).length
    sliceWord (d.eval x) ((idx.eval x).length * w) w
  | .notBit p, x => [!(p.eval x).headD false]
  | .andBit p q, x => [(p.eval x).headD false && (q.eval x).headD false]
  | .orBit p q, x => [(p.eval x).headD false || (q.eval x).headD false]
  | .eqWord p q, x => [decide (p.eval x = q.eval x)]
  | .iteBit c t e, x => if (c.eval x).headD false then t.eval x else e.eval x
  | .comp g f, x => g.eval (f.eval x)
  | .majOddLoop tB sizeArg body, x =>
    let N := 2 * tB.eval (sizeArg.eval x).length + 1
    let hits := (List.finRange N).countP (fun j => (body.eval (pairWord x (unary j.1))).headD false)
    [decide (N < 2 * hits)]
  | .allLoop tB sizeArg body, x =>
    let t := tB.eval (sizeArg.eval x).length
    [(List.finRange t).all (fun j => (body.eval (pairWord x (unary j.1))).headD false)]
  | .anyLoop tB sizeArg body, x =>
    let t := tB.eval (sizeArg.eval x).length
    [(List.finRange t).any (fun j => (body.eval (pairWord x (unary j.1))).headD false)]

/-- Boolean decision predicate computed by a `WordProg` (reads its head bit). -/
def WordProg.accepts (p : WordProg) (x : Word) : Bool :=
  (p.eval x).headD false

/-- Static polynomial upper bound on output word length `(p.eval x).length`. -/
def WordProg.outLenBound : WordProg → PolyBound
  | .input => PolyBound.linear 1 0
  | .const w => PolyBound.const (w.length + 1) (Nat.succ_pos _)
  | .fst p => p.outLenBound
  | .snd p => p.outLenBound
  | .pair p q => ((p.outLenBound.scale 2).add (PolyBound.const 1)).add q.outLenBound
  | .append p q => p.outLenBound.add q.outLenBound
  | .xorWords p _ => p.outLenBound
  | .polySlice _ _ _ lenB lenBase => lenB.comp lenBase.outLenBound
  | .prefixSlice _ lenB lenBase => lenB.comp lenBase.outLenBound
  | .blockSlice _ _ wB base => wB.comp base.outLenBound
  | .notBit _ => PolyBound.const 1
  | .andBit _ _ => PolyBound.const 1
  | .orBit _ _ => PolyBound.const 1
  | .eqWord _ _ => PolyBound.const 1
  | .iteBit _ t e => t.outLenBound.add e.outLenBound
  | .comp g f => g.outLenBound.comp f.outLenBound
  | .majOddLoop _ _ _ => PolyBound.const 1
  | .allLoop _ _ _ => PolyBound.const 1
  | .anyLoop _ _ _ => PolyBound.const 1

/-- Every `WordProg` produces outputs of length bounded by `p.outLenBound.eval x.length`. -/
theorem WordProg.eval_length_le :
    ∀ (p : WordProg) (x : Word), (p.eval x).length ≤ p.outLenBound.eval x.length
  | .input, x => by
    have h := PolyBound.le_linear_eval 1 0 x.length
    simp only [WordProg.eval, WordProg.outLenBound] at *
    omega
  | .const w, x => by
    have h := PolyBound.le_const_eval (w.length + 1) (Nat.succ_pos _) x.length
    simp only [WordProg.eval, WordProg.outLenBound]
    omega
  | .fst p, x => (fstWord_length_le _).trans (WordProg.eval_length_le p x)
  | .snd p, x => (sndWord_length_le _).trans (WordProg.eval_length_le p x)
  | .pair p q, x => by
    simp only [WordProg.eval, WordProg.outLenBound, pairWord_length]
    have hp := WordProg.eval_length_le p x
    have hq := WordProg.eval_length_le q x
    have h1 := PolyBound.le_add_eval (p.outLenBound.scale 2) (PolyBound.const 1) x.length
    have h2 := PolyBound.le_add_eval ((p.outLenBound.scale 2).add (PolyBound.const 1))
      q.outLenBound x.length
    have h3 := PolyBound.le_const_eval 1 (by decide) x.length
    simp only [PolyBound.scale_eval] at h1
    omega
  | .append p q, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_append]
    have hp := WordProg.eval_length_le p x
    have hq := WordProg.eval_length_le q x
    have ha := PolyBound.le_add_eval p.outLenBound q.outLenBound x.length
    omega
  | .xorWords p q, x => by
    simp only [WordProg.eval, WordProg.outLenBound, xorWordList_length]
    exact (Nat.min_le_left _ _).trans (WordProg.eval_length_le p x)
  | .polySlice _ _ _ lenB lenBase, x => by
    simp only [WordProg.eval, WordProg.outLenBound, sliceWord_length]
    exact (lenB.eval_mono (WordProg.eval_length_le lenBase x)).trans
      (PolyBound.le_comp_eval lenB lenBase.outLenBound x.length)
  | .prefixSlice _ lenB lenBase, x => by
    simp only [WordProg.eval, WordProg.outLenBound, sliceWord_length]
    exact (lenB.eval_mono (WordProg.eval_length_le lenBase x)).trans
      (PolyBound.le_comp_eval lenB lenBase.outLenBound x.length)
  | .blockSlice _ _ wB base, x => by
    simp only [WordProg.eval, WordProg.outLenBound, sliceWord_length]
    exact (wB.eval_mono (WordProg.eval_length_le base x)).trans
      (PolyBound.le_comp_eval wB base.outLenBound x.length)
  | .notBit _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .andBit _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .orBit _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .eqWord _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .iteBit c t e, x => by
    simp only [WordProg.eval, WordProg.outLenBound]
    have ha := PolyBound.le_add_eval t.outLenBound e.outLenBound x.length
    split_ifs
    · exact (WordProg.eval_length_le t x).trans (by omega)
    · exact (WordProg.eval_length_le e x).trans (by omega)
  | .comp g f, x => by
    simp only [WordProg.eval, WordProg.outLenBound]
    exact (WordProg.eval_length_le g (f.eval x)).trans
      ((g.outLenBound.eval_mono (WordProg.eval_length_le f x)).trans
        (PolyBound.le_comp_eval g.outLenBound f.outLenBound x.length))
  | .majOddLoop _ _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .allLoop _ _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length
  | .anyLoop _ _ _, x => by
    simp only [WordProg.eval, WordProg.outLenBound, List.length_singleton]
    exact PolyBound.le_const_eval 1 (by decide) x.length

/-- Static polynomial runtime upper bound for a `WordProg` AST. -/
def WordProg.timeBound : WordProg → PolyBound
  | .input => PolyBound.linear 1 1
  | .const w => PolyBound.const (w.length + 1) (Nat.succ_pos _)
  | .fst p => p.timeBound.add (PolyBound.linear 1 1)
  | .snd p => p.timeBound.add (PolyBound.linear 1 1)
  | .pair p q => (p.timeBound.add q.timeBound).add (PolyBound.linear 2 2)
  | .append p q => p.timeBound.add q.timeBound
  | .xorWords p q => p.timeBound.add q.timeBound
  | .polySlice d _ offBase lenB lenBase =>
    ((d.timeBound.add offBase.timeBound).add lenBase.timeBound).add (lenB.comp lenBase.outLenBound)
  | .prefixSlice d lenB lenBase =>
    (d.timeBound.add lenBase.timeBound).add (lenB.comp lenBase.outLenBound)
  | .blockSlice d idx wB base =>
    ((d.timeBound.add idx.timeBound).add base.timeBound).add (wB.comp base.outLenBound)
  | .notBit p => p.timeBound.add (PolyBound.const 1)
  | .andBit p q => p.timeBound.add q.timeBound
  | .orBit p q => p.timeBound.add q.timeBound
  | .eqWord p q => p.timeBound.add q.timeBound
  | .iteBit c t e => (c.timeBound.add t.timeBound).add e.timeBound
  | .comp g f => f.timeBound.add (g.timeBound.comp f.outLenBound)
  | .majOddLoop tB sizeArg body =>
    let nB := ((tB.comp sizeArg.outLenBound).scale 2).add (PolyBound.const 1)
    sizeArg.timeBound.add (nB.mul (body.timeBound.comp ((PolyBound.linear 2 1).add nB)))
  | .allLoop tB sizeArg body =>
    let nB := tB.comp sizeArg.outLenBound
    sizeArg.timeBound.add (nB.mul (body.timeBound.comp ((PolyBound.linear 2 1).add nB)))
  | .anyLoop tB sizeArg body =>
    let nB := tB.comp sizeArg.outLenBound
    sizeArg.timeBound.add (nB.mul (body.timeBound.comp ((PolyBound.linear 2 1).add nB)))

/-- Clocked polynomial-time word predicate: an executable `WordProg` together with an explicit
polynomial runtime certificate `bound`. -/
structure PolyPred (L : Lang) where
  -- Executable word program.
  prog : WordProg
  -- Polynomial runtime bound certifying polynomial-time execution.
  bound : PolyBound
  -- `bound` dominates `prog.timeBound` at every input length.
  hBound : ∀ n, prog.timeBound.eval n ≤ bound.eval n
  -- Exact extensional specification `prog.accepts x = L x`.
  hSpec : ∀ x : Word, prog.accepts x = L x

/-- The deterministic polynomial-time class `P` in the clocked `WordProg` model. -/
def ClassP : LangClass :=
  fun L => Nonempty (PolyPred L)

/-- Every `WordProg` induces a `PolyPred` for its accepted language. -/
def PolyPred.ofProg (p : WordProg) : PolyPred p.accepts where
  prog := p
  bound := p.timeBound
  hBound := fun _ => le_rfl
  hSpec := fun _ => rfl

/-- Uniform polynomial closure for a complexity class `𝒞`: closure under `WordProg` many-one
reductions, bounded odd-majority voting, bounded conjunction, and bounded disjunction.
Preserved by `ClassP`, `ComplClass`, `ExistsOp`, `ForallOp`, `ClassSigmaP`, `ClassPiP`, and
`ClassPH`. -/
structure PolyClosed (𝒞 : LangClass) : Prop where
  -- Closure under deterministic polynomial-time reduction via `WordProg`.
  precomp : ∀ {L : Lang} (f : WordProg), 𝒞 L → 𝒞 (fun x => L (f.eval x))
  -- Closure under bounded odd-majority over `N = 2 * tB.eval (sizeArg x).length + 1` queries.
  majOddLoop : ∀ {R : Lang} (tB : PolyBound) (sizeArg : WordProg), 𝒞 R →
    𝒞 (fun x =>
      let N := 2 * tB.eval (sizeArg.eval x).length + 1
      decide (N < 2 * (List.finRange N).countP (fun j => R (pairWord x (unary j.1)))))
  -- Closure under bounded universal conjunction over `t = tB.eval (sizeArg x).length` queries.
  allLoop : ∀ {R : Lang} (tB : PolyBound) (sizeArg : WordProg), 𝒞 R →
    𝒞 (fun x =>
      let t := tB.eval (sizeArg.eval x).length
      (List.finRange t).all (fun j => R (pairWord x (unary j.1))))
  -- Closure under bounded existential disjunction over `t = tB.eval (sizeArg x).length` queries.
  anyLoop : ∀ {R : Lang} (tB : PolyBound) (sizeArg : WordProg), 𝒞 R →
    𝒞 (fun x =>
      let t := tB.eval (sizeArg.eval x).length
      (List.finRange t).any (fun j => R (pairWord x (unary j.1))))

/-- Extensional closure of any `PolyClosed` class. -/
theorem PolyClosed.of_eq {𝒞 : LangClass} (_h𝒞 : PolyClosed 𝒞) {L₁ L₂ : Lang}
    (hL₁ : 𝒞 L₁) (heq : ∀ x, L₁ x = L₂ x) : 𝒞 L₂ :=
  (funext heq) ▸ hL₁

/-- `ClassP` is `PolyClosed`, proved by compiling each combinator directly into `WordProg`. -/
theorem polyClosed_classP : PolyClosed ClassP where
  precomp := by
    intro L f ⟨P⟩
    exact ⟨{
      prog := .comp P.prog f
      bound := (WordProg.comp P.prog f).timeBound
      hBound := fun _ => le_rfl
      hSpec := fun x => by simpa [WordProg.accepts, WordProg.eval] using P.hSpec (f.eval x)
    }⟩
  majOddLoop := by
    intro R tB sizeArg ⟨P⟩
    have hP : ∀ u, (P.prog.eval u).headD false = R u := P.hSpec
    exact ⟨{
      prog := .majOddLoop tB sizeArg P.prog
      bound := (WordProg.majOddLoop tB sizeArg P.prog).timeBound
      hBound := fun _ => le_rfl
      hSpec := fun x => by
        simp only [WordProg.accepts, WordProg.eval, List.headD_cons, hP]
    }⟩
  allLoop := by
    intro R tB sizeArg ⟨P⟩
    have hP : ∀ u, (P.prog.eval u).headD false = R u := P.hSpec
    exact ⟨{
      prog := .allLoop tB sizeArg P.prog
      bound := (WordProg.allLoop tB sizeArg P.prog).timeBound
      hBound := fun _ => le_rfl
      hSpec := fun x => by
        simp only [WordProg.accepts, WordProg.eval, List.headD_cons, hP]
    }⟩
  anyLoop := by
    intro R tB sizeArg ⟨P⟩
    have hP : ∀ u, (P.prog.eval u).headD false = R u := P.hSpec
    exact ⟨{
      prog := .anyLoop tB sizeArg P.prog
      bound := (WordProg.anyLoop tB sizeArg P.prog).timeBound
      hBound := fun _ => le_rfl
      hSpec := fun x => by
        simp only [WordProg.accepts, WordProg.eval, List.headD_cons, hP]
    }⟩

/-- `ClassP` is closed under Boolean complementation. -/
theorem classP_compl {L : Lang} (hL : ClassP L) : ClassP (fun x => !L x) := by
  rcases hL with ⟨P⟩
  have hP : ∀ x, (P.prog.eval x).headD false = L x := P.hSpec
  exact ⟨{
    prog := .notBit P.prog
    bound := (WordProg.notBit P.prog).timeBound
    hBound := fun _ => le_rfl
    hSpec := fun x => by simp only [WordProg.accepts, WordProg.eval, List.headD_cons, hP]
  }⟩

/-! ## Section 2: Exact Finite-Coin Probability & Zachos–Fürer Quantifier Operators -/

/-- Number of `m`-bit random strings `r : BinVec m` satisfying `P r`. -/
def countTrue (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] : ℕ :=
  (Finset.univ.filter P).card

/-- Exact rational acceptance probability `countTrue m P / 2^m` over uniform `r ∈ {0, 1}^m`. -/
def probTrue (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] : ℚ :=
  (countTrue m P : ℚ) / (2 ^ m : ℚ)

/-- Exact cardinality of `BinVec m` is `2^m`. -/
theorem card_binVec (m : ℕ) : Fintype.card (BinVec m) = 2 ^ m := by
  simp [BinVec]

/-- `countTrue m P ≤ 2^m`. -/
theorem countTrue_le (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] :
    countTrue m P ≤ 2 ^ m := by
  unfold countTrue
  calc (Finset.univ.filter P).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp

/-- Complementary counting identity: `countTrue m P + countTrue m (¬ P) = 2^m`. -/
theorem countTrue_add_not (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] :
    countTrue m P + countTrue m (fun r => ¬ P r) = 2 ^ m := by
  unfold countTrue
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ r : BinVec m, (if P r then 1 else 0) + (if ¬ P r then 1 else 0) = 1 := fun r => by
    by_cases h : P r <;> simp [h]
  simp_rw [h1]
  simp

/-- Casting the coin length `m₁ = m₂` preserves `probTrue` for any `Word`-level predicate. -/
theorem probTrue_word_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : Word → Prop) [DecidablePred P] :
    probTrue m₁ (fun r => P (vecToWord r)) = probTrue m₂ (fun r => P (vecToWord r)) := by
  subst h; rfl

/-- Complementary probability identity: `probTrue m (¬ P) = 1 - probTrue m P`. -/
theorem probTrue_not (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] :
    probTrue m (fun r => ¬ P r) = 1 - probTrue m P := by
  have hden : ((2 : ℚ) ^ m) ≠ 0 := by positivity
  have hsum : (countTrue m P : ℚ) + (countTrue m (fun r => ¬ P r) : ℚ) = (2 ^ m : ℚ) := by
    exact_mod_cast countTrue_add_not m P
  unfold probTrue
  field_simp [hden]
  linarith

/-- Monotonicity of `countTrue` under pointwise implication. -/
theorem countTrue_mono {m : ℕ} {P Q : BinVec m → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P r → Q r) : countTrue m P ≤ countTrue m Q := by
  unfold countTrue
  exact Finset.card_le_card fun r hr => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact h r hr

/-- Congruence of `countTrue` under pointwise equivalence. -/
theorem countTrue_congr {m : ℕ} {P Q : BinVec m → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P r ↔ Q r) : countTrue m P = countTrue m Q :=
  le_antisymm (countTrue_mono fun r hr => (h r).mp hr) (countTrue_mono fun r hr => (h r).mpr hr)

/-- Monotonicity of `probTrue` under pointwise implication. -/
theorem probTrue_mono {m : ℕ} {P Q : BinVec m → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P r → Q r) : probTrue m P ≤ probTrue m Q := by
  unfold probTrue
  have hc : (countTrue m P : ℚ) ≤ (countTrue m Q : ℚ) := by exact_mod_cast countTrue_mono h
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- Congruence of `probTrue` under pointwise equivalence. -/
theorem probTrue_congr {m : ℕ} {P Q : BinVec m → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ r, P r ↔ Q r) : probTrue m P = probTrue m Q :=
  le_antisymm (probTrue_mono fun r hr => (h r).mp hr) (probTrue_mono fun r hr => (h r).mpr hr)

/-- `probTrue m P` is nonnegative. -/
theorem probTrue_nonneg (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] : 0 ≤ probTrue m P := by
  unfold probTrue; positivity

/-- `probTrue m P ≤ 1`. -/
theorem probTrue_le_one (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] : probTrue m P ≤ 1 := by
  unfold probTrue
  rw [div_le_one (by positivity)]
  exact_mod_cast countTrue_le m P

/-- `probTrue m P = 1` iff `P r` holds for every `r : BinVec m`. -/
theorem probTrue_eq_one_iff (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] :
    probTrue m P = 1 ↔ ∀ r : BinVec m, P r := by
  have hden : ((2 : ℚ) ^ m) ≠ 0 := by positivity
  unfold probTrue
  rw [div_eq_one_iff_eq hden]
  have hnat : (countTrue m P : ℚ) = (2 ^ m : ℚ) ↔ countTrue m P = 2 ^ m := by
    exact_mod_cast Iff.rfl
  rw [hnat]
  unfold countTrue
  rw [← card_binVec m, ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

/-- `probTrue m P = 0` iff `¬ P r` holds for every `r : BinVec m`. -/
theorem probTrue_eq_zero_iff (m : ℕ) (P : BinVec m → Prop) [DecidablePred P] :
    probTrue m P = 0 ↔ ∀ r : BinVec m, ¬ P r := by
  have hden : ((2 : ℚ) ^ m) ≠ 0 := by positivity
  unfold probTrue
  rw [div_eq_zero_iff]
  simp only [hden, or_false, Nat.cast_eq_zero]
  unfold countTrue
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Equivalence between `probTrue m P ≥ a / b` (`0 < b`) and natural-number counting. -/
theorem probTrue_ge_rat_iff {m a b : ℕ} (hb : 0 < b) (P : BinVec m → Prop) [DecidablePred P] :
    (a : ℚ) / (b : ℚ) ≤ probTrue m P ↔ a * 2 ^ m ≤ b * countTrue m P := by
  unfold probTrue
  have h2 : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hbQ h2, mul_comm (countTrue m P : ℚ) (b : ℚ)]
  exact_mod_cast Iff.rfl

/-- Equivalence between `probTrue m P ≤ a / b` (`0 < b`) and natural-number counting. -/
theorem probTrue_le_rat_iff {m a b : ℕ} (hb : 0 < b) (P : BinVec m → Prop) [DecidablePred P] :
    probTrue m P ≤ (a : ℚ) / (b : ℚ) ↔ b * countTrue m P ≤ a * 2 ^ m := by
  unfold probTrue
  have h2 : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ h2 hbQ]
  rw [mul_comm (countTrue m P : ℚ) (b : ℚ)]
  exact_mod_cast Iff.rfl

/-- Finite union bound for `countTrue` over an indexed finite type `I`. -/
theorem countTrue_exists_le {m : ℕ} {I : Type} [Fintype I]
    (P : I → BinVec m → Prop) [∀ i, DecidablePred (P i)] [DecidablePred (fun r => ∃ i, P i r)] :
    countTrue m (fun r => ∃ i, P i r) ≤ ∑ i : I, countTrue m (P i) := by
  unfold countTrue
  have hsub : (Finset.univ.filter fun r : BinVec m => ∃ i : I, P i r) ⊆
      Finset.univ.biUnion (fun i : I => Finset.univ.filter (P i)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hr ⊢
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, hi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Finite union bound for `probTrue` over an indexed finite type `I`. -/
theorem probTrue_exists_le {m : ℕ} {I : Type} [Fintype I]
    (P : I → BinVec m → Prop) [∀ i, DecidablePred (P i)] [DecidablePred (fun r => ∃ i, P i r)] :
    probTrue m (fun r => ∃ i, P i r) ≤ ∑ i : I, probTrue m (P i) := by
  unfold probTrue
  rw [← Finset.sum_div]
  have hc : (countTrue m (fun r => ∃ i, P i r) : ℚ) ≤ ∑ i : I, (countTrue m (P i) : ℚ) := by
    exact_mod_cast countTrue_exists_le P
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- Fubini sum identity on `BinVec (a + b)` split via `splitLeft` and `splitRight`. -/
theorem countTrue_split_sum {a b : ℕ} (P : BinVec a → BinVec b → Prop)
    [DecidablePred (fun w : BinVec (a + b) => P (splitLeft w) (splitRight w))]
    [∀ u, DecidablePred (P u)] :
    countTrue (a + b) (fun w => P (splitLeft w) (splitRight w)) =
      ∑ u : BinVec a, countTrue b (P u) := by
  unfold countTrue
  have h1 :
      (Finset.univ.filter fun w : BinVec (a + b) => P (splitLeft w) (splitRight w)).card =
      (Finset.univ.filter fun p : BinVec a × BinVec b => P p.1 p.2).card := by
    refine Finset.card_bij (fun w _ => (splitLeft w, splitRight w)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw
    · intro w₁ _ w₂ _ h; exact (splitEquiv a b).injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨concatVec p.1 p.2, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitLeft_concatVec,
        splitRight_concatVec]
      exact hp
  rw [h1]
  have h2 : (Finset.univ.filter fun p : BinVec a × BinVec b => P p.1 p.2) =
      (Finset.univ.sigma (fun u : BinVec a => Finset.univ.filter (P u))).map
        ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by
          cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
    constructor
    · intro h; exact ⟨⟨u, v⟩, h, rfl⟩
    · rintro ⟨⟨a₁, b₁⟩, hp, heq⟩; cases heq; exact hp
  rw [h2, Finset.card_map, Finset.card_sigma]

/-- Exact probability averaging (Fubini) over `BinVec (a + b)`. -/
theorem probTrue_split_avg {a b : ℕ} (P : BinVec a → BinVec b → Prop)
    [DecidablePred (fun w : BinVec (a + b) => P (splitLeft w) (splitRight w))]
    [∀ u, DecidablePred (P u)] :
    probTrue (a + b) (fun w => P (splitLeft w) (splitRight w)) =
      (∑ u : BinVec a, probTrue b (P u)) / (2 ^ a : ℚ) := by
  unfold probTrue
  rw [countTrue_split_sum, Nat.cast_sum, ← Finset.sum_div, div_div, ← pow_add, Nat.add_comm b a]

/-- Dropping unused trailing random bits preserves exact acceptance probability. -/
theorem probTrue_prefix_drop {k m : ℕ} (h : k ≤ m) (Q : BinVec k → Prop) [DecidablePred Q] :
    probTrue m (fun r => Q (fun i : Fin k => r ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩)) =
      probTrue k Q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hcongr : probTrue (k + d)
      (fun r => Q (fun i : Fin k => r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k d)⟩)) =
      probTrue (k + d) (fun r => Q (splitLeft r)) :=
    probTrue_congr fun _ => Iff.rfl
  rw [hcongr, probTrue_split_avg (P := fun u (_ : BinVec d) => Q u)]
  have hinner : ∀ u : BinVec k, probTrue d (fun _ : BinVec d => Q u) = if Q u then 1 else 0 := by
    intro u
    by_cases hu : Q u
    · rw [(probTrue_eq_one_iff d _).mpr (fun _ => hu)]; simp [hu]
    · rw [(probTrue_eq_zero_iff d _).mpr (fun _ => hu)]; simp [hu]
  simp_rw [hinner]
  have hsum : (∑ u : BinVec k, (if Q u then (1 : ℚ) else 0)) = (countTrue k Q : ℚ) := by
    rw [Finset.sum_boole]; rfl
  rw [hsum]; rfl

/-- Exact independence identity for `k`-fold product events over `BinVec (k * m)`. -/
theorem countTrue_all_blocks {k m : ℕ} (P : BinVec m → Prop) [DecidablePred P] :
    countTrue (k * m) (fun r => ∀ j : Fin k, P (unflattenVec r j)) = (countTrue m P) ^ k := by
  unfold countTrue
  let S : Finset (BinVec m) := Finset.univ.filter P
  have hcard :
      (Finset.univ.filter fun r : BinVec (k * m) => ∀ j : Fin k, P (unflattenVec r j)).card =
      (Fintype.piFinset (fun _ : Fin k => S)).card := by
    refine Finset.card_bij (fun r _ => unflattenVec r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact (blockEquiv k m).injective h
    · intro f hf
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, S] at hf
      refine ⟨flattenVec f, ?_, unflattenVec_flattenVec f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unflattenVec_flattenVec]
      exact hf
  rw [hcard, Fintype.card_piFinset]
  simp [S]

/-- Exact probability of a `k`-fold independent conjunction on `BinVec (k * m)`. -/
theorem probTrue_all_blocks {k m : ℕ} (P : BinVec m → Prop) [DecidablePred P] :
    probTrue (k * m) (fun r => ∀ j : Fin k, P (unflattenVec r j)) = (probTrue m P) ^ k := by
  unfold probTrue
  rw [countTrue_all_blocks, Nat.cast_pow, div_pow, ← pow_mul, Nat.mul_comm m k]

/-- Shift invariance of `countTrue` under `r ↦ vecXor r s`. -/
theorem countTrue_xor_shift {m : ℕ} (s : BinVec m) (P : BinVec m → Prop) [DecidablePred P] :
    countTrue m (fun r => P (vecXor r s)) = countTrue m P := by
  unfold countTrue
  refine Finset.card_bij (fun r _ => vecXor r s) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    exact (vecXorEquiv s).injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨vecXor u s, by simp [hu], vecXor_cancel_right u s⟩

/-- Shift invariance of `probTrue` under `r ↦ vecXor r s`. -/
theorem probTrue_xor_shift {m : ℕ} (s : BinVec m) (P : BinVec m → Prop) [DecidablePred P] :
    probTrue m (fun r => P (vecXor r s)) = probTrue m P := by
  unfold probTrue; rw [countTrue_xor_shift]

/-- Complement of a complexity class: `L ∈ ComplClass 𝒞 ↔ (fun x => !L x) ∈ 𝒞`. -/
def ComplClass (𝒞 : LangClass) : LangClass :=
  fun L => 𝒞 (fun x => !L x)

/-- Complementation is an involution on complexity classes. -/
theorem complClass_involutive (𝒞 : LangClass) : ComplClass (ComplClass 𝒞) = 𝒞 := by
  funext L
  simp only [ComplClass, Bool.not_not]

/-- **Existential Quantifier Operator (`∃ · 𝒞`):**
`L ∈ ExistsOp 𝒞` iff there exist `R ∈ 𝒞` and a polynomial witness length `p` such that
`L x = true ↔ ∃ y : BinVec (p.eval x.length), R (pairWord x (vecToWord y)) = true`. -/
def ExistsOp (𝒞 : LangClass) : LangClass :=
  fun L => ∃ (R : Lang) (p : PolyBound), 𝒞 R ∧
    ∀ x : Word, L x = true ↔ ∃ y : BinVec (p.eval x.length), R (pairWord x (vecToWord y)) = true

/-- **Universal Quantifier Operator (`∀ · 𝒞`):**
`L ∈ ForallOp 𝒞` iff there exist `R ∈ 𝒞` and a polynomial witness length `p` such that
`L x = true ↔ ∀ y : BinVec (p.eval x.length), R (pairWord x (vecToWord y)) = true`. -/
def ForallOp (𝒞 : LangClass) : LangClass :=
  fun L => ∃ (R : Lang) (p : PolyBound), 𝒞 R ∧
    ∀ x : Word, L x = true ↔ ∀ y : BinVec (p.eval x.length), R (pairWord x (vecToWord y)) = true

/-- **Overwhelming-Majority / Probabilistic Operator (`∃⁺ · 𝒞` / `BP · 𝒞`):**
`L ∈ ProbOp 𝒞` iff there exist `R ∈ 𝒞` and a polynomial coin length `m` such that for all `x`,
- `L x = true  → probTrue (m.eval |x|) (fun r => R (pairWord x (vecToWord r)) = true) ≥ 3/4`,
- `L x = false → probTrue (m.eval |x|) (fun r => R (pairWord x (vecToWord r)) = true) ≤ 1/4`. -/
def ProbOp (𝒞 : LangClass) : LangClass :=
  fun L => ∃ (R : Lang) (m : PolyBound), 𝒞 R ∧
    ∀ x : Word,
      (L x = true →
        (3 : ℚ) / 4 ≤ probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true)) ∧
      (L x = false →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) ≤ (1 : ℚ) / 4)

/-- **One-Sided Random Operator (`∃ᴿ · 𝒞` / `RP · 𝒞`):**
`L ∈ OneSidedProbOp 𝒞` iff there exist `R ∈ 𝒞` and polynomial coin length `m` with completeness
`≥ 1/2` on YES instances and exact zero error (`= 0`) on NO instances. -/
def OneSidedProbOp (𝒞 : LangClass) : LangClass :=
  fun L => ∃ (R : Lang) (m : PolyBound), 𝒞 R ∧
    ∀ x : Word,
      (L x = true →
        (1 : ℚ) / 2 ≤ probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true)) ∧
      (L x = false →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) = 0)

/-- **Zero-False-Negative Co-Random Operator (`∀ᴿ · 𝒞` / `coRP · 𝒞`):**
`L ∈ CoRandomOp 𝒞` iff there exist `R ∈ 𝒞` and polynomial coin length `m` with exact
completeness `= 1` on YES instances and soundness error `≤ 1/2` on NO instances. -/
def CoRandomOp (𝒞 : LangClass) : LangClass :=
  fun L => ∃ (R : Lang) (m : PolyBound), 𝒞 R ∧
    ∀ x : Word,
      (L x = true →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) = 1) ∧
      (L x = false →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) ≤ (1 : ℚ) / 2)

/-- `NP = ∃ · P`. -/
def ClassNP : LangClass := ExistsOp ClassP
/-- `coNP = ∀ · P`. -/
def ClassCoNP : LangClass := ForallOp ClassP
/-- `BPP = ∃⁺ · P`. -/
def ClassBPP : LangClass := ProbOp ClassP
/-- `RP = ∃ᴿ · P`. -/
def ClassRP : LangClass := OneSidedProbOp ClassP
/-- `coRP = ∀ᴿ · P`. -/
def ClassCoRP : LangClass := CoRandomOp ClassP
/-- `AM = ∃⁺ · NP`. -/
def ClassAM : LangClass := ProbOp ClassNP
/-- `AM_1 = ∀ᴿ · NP` (Arthur–Merlin with exact completeness `1`). -/
def ClassAM1 : LangClass := CoRandomOp ClassNP
/-- `MA = ∃ · BPP = ∃ · ∃⁺ · P`. -/
def ClassMA : LangClass := ExistsOp ClassBPP
/-- `coAM = ∃⁺ · coNP`. -/
def ClassCoAM : LangClass := ProbOp ClassCoNP

/-- Existential Polynomial Hierarchy levels `Σ_k^P`. -/
def ClassSigmaP : ℕ → LangClass
  | 0 => ClassP
  | k + 1 => ExistsOp (ComplClass (ClassSigmaP k))

/-- Universal Polynomial Hierarchy levels `Π_k^P = ComplClass (Σ_k^P)`. -/
def ClassPiP (k : ℕ) : LangClass := ComplClass (ClassSigmaP k)

/-- The full Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def ClassPH : LangClass := fun L => ∃ k : ℕ, ClassSigmaP k L

/-- Monotonicity of `ExistsOp`. -/
theorem existsOp_mono {𝒞 𝒟 : LangClass} (h : ∀ L, 𝒞 L → 𝒟 L) {L : Lang}
    (hL : ExistsOp 𝒞 L) : ExistsOp 𝒟 L := by
  obtain ⟨R, p, hR, hspec⟩ := hL
  exact ⟨R, p, h R hR, hspec⟩

/-- Monotonicity of `ForallOp`. -/
theorem forallOp_mono {𝒞 𝒟 : LangClass} (h : ∀ L, 𝒞 L → 𝒟 L) {L : Lang}
    (hL : ForallOp 𝒞 L) : ForallOp 𝒟 L := by
  obtain ⟨R, p, hR, hspec⟩ := hL
  exact ⟨R, p, h R hR, hspec⟩

/-- Monotonicity of `ProbOp`. -/
theorem probOp_mono {𝒞 𝒟 : LangClass} (h : ∀ L, 𝒞 L → 𝒟 L) {L : Lang}
    (hL : ProbOp 𝒞 L) : ProbOp 𝒟 L := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  exact ⟨R, m, h R hR, hspec⟩

/-- Monotonicity of `OneSidedProbOp`. -/
theorem oneSidedProbOp_mono {𝒞 𝒟 : LangClass} (h : ∀ L, 𝒞 L → 𝒟 L) {L : Lang}
    (hL : OneSidedProbOp 𝒞 L) : OneSidedProbOp 𝒟 L := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  exact ⟨R, m, h R hR, hspec⟩

/-- Monotonicity of `CoRandomOp`. -/
theorem coRandomOp_mono {𝒞 𝒟 : LangClass} (h : ∀ L, 𝒞 L → 𝒟 L) {L : Lang}
    (hL : CoRandomOp 𝒞 L) : CoRandomOp 𝒟 L := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  exact ⟨R, m, h R hR, hspec⟩

/-- Exact De Morgan duality: `ComplClass (ExistsOp 𝒞) = ForallOp (ComplClass 𝒞)`. -/
theorem complClass_existsOp (𝒞 : LangClass) :
    ComplClass (ExistsOp 𝒞) = ForallOp (ComplClass 𝒞) := by
  funext L
  apply propext
  constructor
  · rintro ⟨R, p, hR, hspec⟩
    refine ⟨fun z => !R z, p, by simpa [ComplClass] using hR, fun x => ?_⟩
    have hx := hspec x
    cases hLx : L x
    · simp only [Bool.false_eq_true, false_iff]
      simp only [hLx, Bool.not_false, true_iff] at hx
      obtain ⟨y, hy⟩ := hx
      intro hall
      have := hall y
      simp [hy] at this
    · simp only [true_iff]
      simp only [hLx, Bool.not_true, Bool.false_eq_true, false_iff, not_exists] at hx
      intro y
      have hy := hx y
      cases hRy : R (pairWord x (vecToWord y)) <;> simp_all
  · rintro ⟨R, p, hR, hspec⟩
    refine ⟨fun z => !R z, p, hR, fun x => ?_⟩
    have hx := hspec x
    dsimp only
    cases hLx : L x
    · simp only [Bool.not_false, true_iff]
      simp only [hLx, Bool.false_eq_true, false_iff, not_forall] at hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨y, ?_⟩
      cases hRy : R (pairWord x (vecToWord y)) <;> simp_all
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists]
      simp only [hLx, true_iff] at hx
      intro y
      simp [hx y]

/-- Dual identity `ComplClass (ForallOp 𝒞) = ExistsOp (ComplClass 𝒞)`. -/
theorem complClass_forallOp (𝒞 : LangClass) :
    ComplClass (ForallOp 𝒞) = ExistsOp (ComplClass 𝒞) := by
  have h := complClass_existsOp (ComplClass 𝒞)
  rw [complClass_involutive] at h
  have h2 := congrArg ComplClass h
  rw [complClass_involutive] at h2
  exact h2.symm

/-- Exact self-duality of `ProbOp`: `ComplClass (ProbOp 𝒞) = ProbOp (ComplClass 𝒞)`. -/
theorem complClass_probOp (𝒞 : LangClass) :
    ComplClass (ProbOp 𝒞) = ProbOp (ComplClass 𝒞) := by
  funext L
  apply propext
  constructor
  · rintro ⟨R, m, hR, hspec⟩
    refine ⟨fun z => !R z, m, by simpa [ComplClass] using hR, fun x => ?_⟩
    have hcomp : probTrue (m.eval x.length) (fun r => (!R (pairWord x (vecToWord r))) = true) =
        1 - probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r => by cases R (pairWord x (vecToWord r)) <;> simp
    constructor
    · intro hx
      have hno := (hspec x).2 (by simp [hx])
      linarith
    · intro hx
      have hyes := (hspec x).1 (by simp [hx])
      linarith
  · rintro ⟨R, m, hR, hspec⟩
    refine ⟨fun z => !R z, m, hR, fun x => ?_⟩
    have hcomp : probTrue (m.eval x.length) (fun r => (!R (pairWord x (vecToWord r))) = true) =
        1 - probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r => by cases R (pairWord x (vecToWord r)) <;> simp
    constructor
    · intro hx
      have hLx : L x = false := by cases h : L x <;> simp_all
      have hno := (hspec x).2 hLx
      linarith
    · intro hx
      have hLx : L x = true := by cases h : L x <;> simp_all
      have hyes := (hspec x).1 hLx
      linarith

/-- Exact duality `ComplClass (OneSidedProbOp 𝒞) = CoRandomOp (ComplClass 𝒞)`. -/
theorem complClass_oneSidedProbOp (𝒞 : LangClass) :
    ComplClass (OneSidedProbOp 𝒞) = CoRandomOp (ComplClass 𝒞) := by
  funext L
  apply propext
  constructor
  · rintro ⟨R, m, hR, hspec⟩
    refine ⟨fun z => !R z, m, by simpa [ComplClass] using hR, fun x => ?_⟩
    have hcomp : probTrue (m.eval x.length) (fun r => (!R (pairWord x (vecToWord r))) = true) =
        1 - probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r => by cases R (pairWord x (vecToWord r)) <;> simp
    constructor
    · intro hx
      have hno := (hspec x).2 (by simp [hx])
      linarith
    · intro hx
      have hyes := (hspec x).1 (by simp [hx])
      linarith
  · rintro ⟨R, m, hR, hspec⟩
    refine ⟨fun z => !R z, m, hR, fun x => ?_⟩
    have hcomp : probTrue (m.eval x.length) (fun r => (!R (pairWord x (vecToWord r))) = true) =
        1 - probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r => by cases R (pairWord x (vecToWord r)) <;> simp
    constructor
    · intro hx
      have hLx : L x = false := by cases h : L x <;> simp_all
      have hno := (hspec x).2 hLx
      linarith
    · intro hx
      have hLx : L x = true := by cases h : L x <;> simp_all
      have hyes := (hspec x).1 hLx
      linarith

/-- Dual identity `ComplClass (CoRandomOp 𝒞) = OneSidedProbOp (ComplClass 𝒞)`. -/
theorem complClass_coRandomOp (𝒞 : LangClass) :
    ComplClass (CoRandomOp 𝒞) = OneSidedProbOp (ComplClass 𝒞) := by
  have h := complClass_oneSidedProbOp (ComplClass 𝒞)
  rw [complClass_involutive] at h
  have h2 := congrArg ComplClass h
  rw [complClass_involutive] at h2
  exact h2.symm

/-- Embedding `𝒞 ⊆ ∃ · 𝒞` for any `PolyClosed` class. -/
theorem class_subset_existsOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang} (hL : 𝒞 L) :
    ExistsOp 𝒞 L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 1, h𝒞.precomp (.fst .input) hL, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨fun _ => false, by simpa using hx⟩
  · rintro ⟨_, hy⟩; simpa using hy

/-- Embedding `𝒞 ⊆ ∀ · 𝒞` for any `PolyClosed` class. -/
theorem class_subset_forallOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang} (hL : 𝒞 L) :
    ForallOp 𝒞 L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 1, h𝒞.precomp (.fst .input) hL, fun x => ?_⟩
  constructor
  · intro hx _; simpa using hx
  · intro hall; simpa using hall (fun _ => false)

/-- Embedding `𝒞 ⊆ ∀ᴿ · 𝒞` for any `PolyClosed` class. -/
theorem class_subset_coRandomOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang} (hL : 𝒞 L) :
    CoRandomOp 𝒞 L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 1, h𝒞.precomp (.fst .input) hL, fun x => ?_⟩
  constructor
  · intro hx
    rw [probTrue_eq_one_iff]
    intro _; simpa using hx
  · intro hx
    have h0 : probTrue ((PolyBound.const 1).eval x.length)
        (fun r => L (fstWord (pairWord x (vecToWord r))) = true) = 0 := by
      rw [probTrue_eq_zero_iff]
      intro _; simp [hx]
    linarith

/-- Embedding `𝒞 ⊆ ∃ᴿ · 𝒞` for any `PolyClosed` class. -/
theorem class_subset_oneSidedProbOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang} (hL : 𝒞 L) :
    OneSidedProbOp 𝒞 L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 1, h𝒞.precomp (.fst .input) hL, fun x => ?_⟩
  constructor
  · intro hx
    have h1 : probTrue ((PolyBound.const 1).eval x.length)
        (fun r => L (fstWord (pairWord x (vecToWord r))) = true) = 1 := by
      rw [probTrue_eq_one_iff]; intro _; simpa using hx
    linarith
  · intro hx
    rw [probTrue_eq_zero_iff]; intro _; simp [hx]

/-- Embedding `𝒞 ⊆ ∃⁺ · 𝒞` for any `PolyClosed` class. -/
theorem class_subset_probOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang} (hL : 𝒞 L) :
    ProbOp 𝒞 L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 1, h𝒞.precomp (.fst .input) hL, fun x => ?_⟩
  constructor
  · intro hx
    have h1 : probTrue ((PolyBound.const 1).eval x.length)
        (fun r => L (fstWord (pairWord x (vecToWord r))) = true) = 1 := by
      rw [probTrue_eq_one_iff]; intro _; simpa using hx
    linarith
  · intro hx
    have h0 : probTrue ((PolyBound.const 1).eval x.length)
        (fun r => L (fstWord (pairWord x (vecToWord r))) = true) = 0 := by
      rw [probTrue_eq_zero_iff]; intro _; simp [hx]
    linarith

/-- Helper: `countP` of a negated predicate on a list `l` satisfies
`countP p l + countP (fun a => !p a) l = l.length`. -/
private theorem list_countP_add_not {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- `PolyClosed` is preserved by `ComplClass`. -/
theorem polyClosed_complClass {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    PolyClosed (ComplClass 𝒞) where
  precomp := fun f hL => h𝒞.precomp f hL
  majOddLoop := by
    intro R tB sizeArg hR
    have hmaj := h𝒞.majOddLoop tB sizeArg hR
    refine h𝒞.of_eq hmaj fun x => ?_
    dsimp only
    generalize hN : 2 * tB.eval (sizeArg.eval x).length + 1 = N
    have hsum := list_countP_add_not (List.finRange N) (fun j => R (pairWord x (unary j.1)))
    rw [List.length_finRange] at hsum
    have hneg : (List.finRange N).countP (fun j => !R (pairWord x (unary j.1))) =
        N - (List.finRange N).countP (fun j => R (pairWord x (unary j.1))) := by omega
    rw [hneg]
    have hiff : (N < 2 * (N - (List.finRange N).countP (fun j => R (pairWord x (unary j.1))))) ↔
        ¬(N < 2 * (List.finRange N).countP (fun j => R (pairWord x (unary j.1)))) := by omega
    by_cases h : N < 2 * (List.finRange N).countP (fun j => R (pairWord x (unary j.1)))
    · have h' : ¬(N < 2 * (N - (List.finRange N).countP (fun j => R (pairWord x (unary j.1))))) :=
        fun hc => (hiff.mp hc) h
      simp [h, h']
    · have h' : N < 2 * (N - (List.finRange N).countP (fun j => R (pairWord x (unary j.1)))) :=
        hiff.mpr h
      simp [h, h']
  allLoop := by
    intro R tB sizeArg hR
    have hany := h𝒞.anyLoop tB sizeArg hR
    refine h𝒞.of_eq hany fun x => ?_
    dsimp only
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]
  anyLoop := by
    intro R tB sizeArg hR
    have hall := h𝒞.allLoop tB sizeArg hR
    refine h𝒞.of_eq hall fun x => ?_
    dsimp only
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true]

/-- Helper: `countP` monotonicity when every element satisfies `p j = true → q j = true`. -/
private theorem finRange_countP_le_of_imp {N : ℕ} (p q : Fin N → Bool)
    (h : ∀ j : Fin N, p j = true → q j = true) :
    (List.finRange N).countP p ≤ (List.finRange N).countP q := by
  have aux : ∀ (l : List (Fin N)), (∀ j ∈ l, p j = true → q j = true) →
      l.countP p ≤ l.countP q := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (by simp)
      have has := ih (fun j hj => hl j (by simp [hj]))
      cases hp : p a
      · cases hq : q a <;> simp [hp, hq] <;> omega
      · have hq : q a = true := ha hp
        simp [hp, hq]; omega
  exact aux (List.finRange N) (fun j _ => h j)

/-- Helper: `ExistsOp 𝒞` is closed under `WordProg` precomposition. -/
private theorem existsOp_precomp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞)
    {L : Lang} (f : WordProg) (hL : ExistsOp 𝒞 L) :
    ExistsOp 𝒞 (fun x => L (f.eval x)) := by
  obtain ⟨R, p, hR, hspec⟩ := hL
  let p' : PolyBound := p.comp f.outLenBound
  let g : WordProg :=
    .pair (.comp f (.fst .input)) (.prefixSlice (.snd .input) p (.comp f (.fst .input)))
  refine ⟨fun z => R (g.eval z), p', h𝒞.precomp g hR, fun x => ?_⟩
  rw [hspec (f.eval x)]
  have hlen : p.eval (f.eval x).length ≤ p'.eval x.length :=
    (p.eval_mono (WordProg.eval_length_le f x)).trans
      (PolyBound.le_comp_eval p f.outLenBound x.length)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨padVec y, ?_⟩
    simpa [g, WordProg.eval, sliceWord_zero_padVec hlen y] using hy
  · rintro ⟨y', hy'⟩
    refine ⟨fun i => y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩, ?_⟩
    simpa [g, WordProg.eval, sliceWord_zero_vecToWord hlen y'] using hy'

/-- Helper: `ExistsOp 𝒞` is closed under `majOddLoop`. -/
private theorem existsOp_majOddLoop {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞)
    {R : Lang} (tB : PolyBound) (sizeArg : WordProg) (hR : ExistsOp 𝒞 R) :
    ExistsOp 𝒞 (fun x =>
      let N := 2 * tB.eval (sizeArg.eval x).length + 1
      decide (N < 2 * (List.finRange N).countP (fun j => R (pairWord x (unary j.1))))) := by
  obtain ⟨R₀, p, hR₀, hspec⟩ := hR
  let nB : PolyBound := ((tB.comp sizeArg.outLenBound).scale 2).add (PolyBound.const 1)
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add nB
  let wB : PolyBound := p.comp pairLenB
  let totB : PolyBound := nB.mul wB
  let xP : WordProg := .fst (.fst .input)
  let yP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let xjP : WordProg := .pair xP jP
  let stepProg : WordProg := .pair xjP (.prefixSlice (.blockSlice yP jP wB xP) p xjP)
  have hStep : 𝒞 (fun u => R₀ (stepProg.eval u)) := h𝒞.precomp stepProg hR₀
  have hMaj := h𝒞.majOddLoop tB (.comp sizeArg (.fst .input)) hStep
  refine ⟨_, totB, hMaj, fun x => ?_⟩
  let N := 2 * tB.eval (sizeArg.eval x).length + 1
  have hN_le : N ≤ nB.eval x.length := by
    have h1 := (tB.eval_mono (WordProg.eval_length_le sizeArg x)).trans
      (PolyBound.le_comp_eval tB sizeArg.outLenBound x.length)
    have h2 := PolyBound.le_add_eval ((tB.comp sizeArg.outLenBound).scale 2)
      (PolyBound.const 1) x.length
    have h3 := PolyBound.le_const_eval 1 (by decide) x.length
    simp only [PolyBound.scale_eval] at h2
    dsimp only [N, nB]; omega
  have hW_ge : ∀ j : Fin N, p.eval (pairWord x (unary j.1)).length ≤ wB.eval x.length := by
    intro j
    have hlen : (pairWord x (unary j.1)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, unary_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) nB x.length
      have hj : j.1 < N := j.2
      dsimp only [pairLenB]; omega
    exact (p.eval_mono hlen).trans (PolyBound.le_comp_eval p pairLenB x.length)
  have hNW_le : N * wB.eval x.length ≤ totB.eval x.length :=
    (Nat.mul_le_mul_right _ hN_le).trans (PolyBound.le_mul_eval nB wB x.length)
  have hstep_eq : ∀ (yAll : BinVec (totB.eval x.length)) (j : Fin N),
      stepProg.eval (pairWord (pairWord x (vecToWord yAll)) (unary j.1)) =
        pairWord (pairWord x (unary j.1))
          (sliceWord (sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length))
            0 (p.eval (pairWord x (unary j.1)).length)) := by
    intro yAll j
    simp [stepProg, xjP, xP, yP, jP, WordProg.eval]
  have hsz : ∀ w, (WordProg.comp sizeArg (.fst .input)).eval (pairWord x w) = sizeArg.eval x :=
    fun w => by simp [WordProg.eval]
  simp only [decide_eq_true_eq]
  constructor
  · intro hgt
    let ys : Fin N → BinVec (wB.eval x.length) := fun j =>
      if h : ∃ y : BinVec (p.eval (pairWord x (unary j.1)).length),
          R₀ (pairWord (pairWord x (unary j.1)) (vecToWord y)) = true then
        padVec (Classical.choose h)
      else
        fun _ => false
    let yAll : BinVec (totB.eval x.length) := padVec (flattenVec ys)
    refine ⟨yAll, ?_⟩
    rw [hsz]
    have hblock : ∀ j : Fin N,
        sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length) =
          vecToWord (ys j) := by
      intro j
      have hsub : sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length) =
          sliceWord (vecToWord (flattenVec ys)) (j.1 * wB.eval x.length) (wB.eval x.length) := by
        apply List.ext_getElem
        · simp [sliceWord]
        · intro i h1 h2
          have hi : i < wB.eval x.length := by simpa [sliceWord] using h2
          have hlt : j.1 * wB.eval x.length + i < N * wB.eval x.length := by
            have hj : j.1 + 1 ≤ N := j.2
            have hm : (j.1 + 1) * wB.eval x.length ≤ N * wB.eval x.length :=
              Nat.mul_le_mul_right _ hj
            have hadd : j.1 * wB.eval x.length + wB.eval x.length =
                (j.1 + 1) * wB.eval x.length := by ring
            omega
          have hlt2 : j.1 * wB.eval x.length + i < totB.eval x.length :=
            Nat.lt_of_lt_of_le hlt hNW_le
          simp [sliceWord, vecToWord, yAll, padVec, List.getD_eq_getElem?_getD, hlt, hlt2]
      rw [hsub, sliceWord_flattenVec]
    have hge : (List.finRange N).countP (fun j => R (pairWord x (unary j.1))) ≤
        (List.finRange N).countP (fun j =>
          R₀ (stepProg.eval (pairWord (pairWord x (vecToWord yAll)) (unary j.1)))) := by
      refine finRange_countP_le_of_imp _ _ fun j hj => ?_
      have hex : ∃ y : BinVec (p.eval (pairWord x (unary j.1)).length),
          R₀ (pairWord (pairWord x (unary j.1)) (vecToWord y)) = true :=
        (hspec (pairWord x (unary j.1))).mp hj
      rw [hstep_eq yAll j, hblock j]
      dsimp only [ys]
      simp only [hex, ↓reduceDIte, sliceWord_zero_padVec (hW_ge j)]
      exact Classical.choose_spec hex
    dsimp only [N] at hge
    omega
  · rintro ⟨yAll, hgt⟩
    rw [hsz] at hgt
    have hle : (List.finRange N).countP (fun j =>
          R₀ (stepProg.eval (pairWord (pairWord x (vecToWord yAll)) (unary j.1)))) ≤
        (List.finRange N).countP (fun j => R (pairWord x (unary j.1))) := by
      refine finRange_countP_le_of_imp _ _ fun j hj => ?_
      rw [hstep_eq yAll j] at hj
      rw [hspec (pairWord x (unary j.1))]
      set sl := sliceWord (sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length))
        0 (p.eval (pairWord x (unary j.1)).length)
      refine ⟨wordToVec (p.eval (pairWord x (unary j.1)).length) sl, ?_⟩
      have hsl : vecToWord (wordToVec (p.eval (pairWord x (unary j.1)).length) sl) = sl := by
        apply List.ext_getElem
        · simp only [vecToWord_length, sl, sliceWord_length]
        · intro i h1 h2
          have hi : i < sl.length := by simpa only [sl, sliceWord_length] using h2
          simp [vecToWord, wordToVec, List.getD_eq_getElem?_getD, hi]
      simpa [hsl] using hj
    dsimp only [N] at hle
    omega

/-- Helper: `ExistsOp 𝒞` is closed under `allLoop`. -/
private theorem existsOp_allLoop {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞)
    {R : Lang} (tB : PolyBound) (sizeArg : WordProg) (hR : ExistsOp 𝒞 R) :
    ExistsOp 𝒞 (fun x =>
      let t := tB.eval (sizeArg.eval x).length
      (List.finRange t).all (fun j => R (pairWord x (unary j.1)))) := by
  obtain ⟨R₀, p, hR₀, hspec⟩ := hR
  let nB : PolyBound := tB.comp sizeArg.outLenBound
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add nB
  let wB : PolyBound := p.comp pairLenB
  let totB : PolyBound := nB.mul wB
  let xP : WordProg := .fst (.fst .input)
  let yP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let xjP : WordProg := .pair xP jP
  let stepProg : WordProg := .pair xjP (.prefixSlice (.blockSlice yP jP wB xP) p xjP)
  have hAll := h𝒞.allLoop tB (.comp sizeArg (.fst .input)) (h𝒞.precomp stepProg hR₀)
  refine ⟨_, totB, hAll, fun x => ?_⟩
  let t := tB.eval (sizeArg.eval x).length
  have ht_le : t ≤ nB.eval x.length :=
    (tB.eval_mono (WordProg.eval_length_le sizeArg x)).trans
      (PolyBound.le_comp_eval tB sizeArg.outLenBound x.length)
  have hW_ge : ∀ j : Fin t, p.eval (pairWord x (unary j.1)).length ≤ wB.eval x.length := by
    intro j
    have hlen : (pairWord x (unary j.1)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, unary_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) nB x.length
      have hj : j.1 < t := j.2
      dsimp only [pairLenB]; omega
    exact (p.eval_mono hlen).trans (PolyBound.le_comp_eval p pairLenB x.length)
  have htW_le : t * wB.eval x.length ≤ totB.eval x.length :=
    (Nat.mul_le_mul_right _ ht_le).trans (PolyBound.le_mul_eval nB wB x.length)
  have hsz : ∀ w, (WordProg.comp sizeArg (.fst .input)).eval (pairWord x w) = sizeArg.eval x :=
    fun w => by simp [WordProg.eval]
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro hall
    let ys : Fin t → BinVec (wB.eval x.length) := fun j =>
      padVec (Classical.choose ((hspec (pairWord x (unary j.1))).mp (hall j)))
    let yAll : BinVec (totB.eval x.length) := padVec (flattenVec ys)
    refine ⟨yAll, ?_⟩
    rw [hsz]
    intro j
    have hblock : sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length) =
        vecToWord (ys j) := by
      have hsub : sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length) =
          sliceWord (vecToWord (flattenVec ys)) (j.1 * wB.eval x.length) (wB.eval x.length) := by
        apply List.ext_getElem
        · simp [sliceWord]
        · intro i h1 h2
          have hi : i < wB.eval x.length := by simpa [sliceWord] using h2
          have hlt : j.1 * wB.eval x.length + i < t * wB.eval x.length := by
            have hj : j.1 + 1 ≤ t := j.2
            have hm : (j.1 + 1) * wB.eval x.length ≤ t * wB.eval x.length :=
              Nat.mul_le_mul_right _ hj
            have hadd : j.1 * wB.eval x.length + wB.eval x.length =
                (j.1 + 1) * wB.eval x.length := by ring
            omega
          have hlt2 : j.1 * wB.eval x.length + i < totB.eval x.length :=
            Nat.lt_of_lt_of_le hlt htW_le
          simp [sliceWord, vecToWord, yAll, padVec, List.getD_eq_getElem?_getD, hlt, hlt2]
      rw [hsub, sliceWord_flattenVec]
    have hstep : stepProg.eval (pairWord (pairWord x (vecToWord yAll)) (unary j.1)) =
        pairWord (pairWord x (unary j.1))
          (sliceWord (vecToWord (ys j)) 0 (p.eval (pairWord x (unary j.1)).length)) := by
      simp [stepProg, xjP, xP, yP, jP, WordProg.eval, hblock]
    rw [hstep]
    dsimp only [ys]
    rw [sliceWord_zero_padVec (hW_ge j)]
    exact Classical.choose_spec ((hspec (pairWord x (unary j.1))).mp (hall j))
  · rintro ⟨yAll, hall⟩ j
    rw [hsz] at hall
    rw [hspec (pairWord x (unary j.1))]
    have hj := hall j
    simp only [stepProg, xjP, xP, yP, jP, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      unary_length] at hj
    set sl := sliceWord (sliceWord (vecToWord yAll) (j.1 * wB.eval x.length) (wB.eval x.length))
      0 (p.eval (pairWord x (unary j.1)).length)
    refine ⟨wordToVec (p.eval (pairWord x (unary j.1)).length) sl, ?_⟩
    have hsl : vecToWord (wordToVec (p.eval (pairWord x (unary j.1)).length) sl) = sl := by
      apply List.ext_getElem
      · simp only [vecToWord_length, sl, sliceWord_length]
      · intro i h1 h2
        have hi : i < sl.length := by simpa only [sl, sliceWord_length] using h2
        simp [vecToWord, wordToVec, List.getD_eq_getElem?_getD, hi]
    simpa [hsl] using hj

/-- Helper: `ExistsOp 𝒞` is closed under `anyLoop`. -/
private theorem existsOp_anyLoop {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞)
    {R : Lang} (tB : PolyBound) (sizeArg : WordProg) (hR : ExistsOp 𝒞 R) :
    ExistsOp 𝒞 (fun x =>
      let t := tB.eval (sizeArg.eval x).length
      (List.finRange t).any (fun j => R (pairWord x (unary j.1)))) := by
  obtain ⟨R₀, p, hR₀, hspec⟩ := hR
  let nB : PolyBound := tB.comp sizeArg.outLenBound
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add nB
  let wB : PolyBound := p.comp pairLenB
  let xP : WordProg := .fst (.fst .input)
  let yP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let xjP : WordProg := .pair xP jP
  let stepProg : WordProg := .pair xjP (.prefixSlice yP p xjP)
  have hAny := h𝒞.anyLoop tB (.comp sizeArg (.fst .input)) (h𝒞.precomp stepProg hR₀)
  refine ⟨_, wB, hAny, fun x => ?_⟩
  let t := tB.eval (sizeArg.eval x).length
  have ht_le : t ≤ nB.eval x.length :=
    (tB.eval_mono (WordProg.eval_length_le sizeArg x)).trans
      (PolyBound.le_comp_eval tB sizeArg.outLenBound x.length)
  have hW_ge : ∀ j : Fin t, p.eval (pairWord x (unary j.1)).length ≤ wB.eval x.length := by
    intro j
    have hlen : (pairWord x (unary j.1)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, unary_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) nB x.length
      have hj : j.1 < t := j.2
      dsimp only [pairLenB]; omega
    exact (p.eval_mono hlen).trans (PolyBound.le_comp_eval p pairLenB x.length)
  have hsz : ∀ w, (WordProg.comp sizeArg (.fst .input)).eval (pairWord x w) = sizeArg.eval x :=
    fun w => by simp [WordProg.eval]
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨y, hy⟩ := (hspec (pairWord x (unary j.1))).mp hj
    refine ⟨padVec y, ?_⟩
    rw [hsz]
    refine ⟨j, ?_⟩
    simpa [stepProg, xjP, xP, yP, jP, WordProg.eval, sliceWord_zero_padVec (hW_ge j)] using hy
  · rintro ⟨yAll, hall⟩
    rw [hsz] at hall
    rcases hall with ⟨j, hj⟩
    refine ⟨j, (hspec (pairWord x (unary j.1))).mpr ?_⟩
    simp only [stepProg, xjP, xP, yP, jP, WordProg.eval, fstWord_pairWord, sndWord_pairWord] at hj
    refine ⟨fun i => yAll ⟨i.1, Nat.lt_of_lt_of_le i.2 (hW_ge j)⟩, ?_⟩
    simpa [sliceWord_zero_vecToWord (hW_ge j)] using hj

/-- `PolyClosed` is preserved by `ExistsOp`. -/
theorem polyClosed_existsOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    PolyClosed (ExistsOp 𝒞) where
  precomp := fun f hL => existsOp_precomp h𝒞 f hL
  majOddLoop := fun tB sizeArg hR => existsOp_majOddLoop h𝒞 tB sizeArg hR
  allLoop := fun tB sizeArg hR => existsOp_allLoop h𝒞 tB sizeArg hR
  anyLoop := fun tB sizeArg hR => existsOp_anyLoop h𝒞 tB sizeArg hR

/-- `PolyClosed` is preserved by `ForallOp` (immediately via `ComplClass` duality). -/
theorem polyClosed_forallOp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    PolyClosed (ForallOp 𝒞) := by
  have h : ForallOp 𝒞 = ComplClass (ExistsOp (ComplClass 𝒞)) := by
    rw [complClass_existsOp, complClass_involutive]
  rw [h]
  exact polyClosed_complClass (polyClosed_existsOp (polyClosed_complClass h𝒞))

/-- Every level `Σ_k^P` of the Polynomial Hierarchy is `PolyClosed`. -/
theorem polyClosed_classSigmaP : ∀ k : ℕ, PolyClosed (ClassSigmaP k)
  | 0 => polyClosed_classP
  | k + 1 => polyClosed_existsOp (polyClosed_complClass (polyClosed_classSigmaP k))

/-- Every level `Π_k^P` of the Polynomial Hierarchy is `PolyClosed`. -/
theorem polyClosed_classPiP (k : ℕ) : PolyClosed (ClassPiP k) :=
  polyClosed_complClass (polyClosed_classSigmaP k)

/-- `ClassPH` is `PolyClosed`. -/
theorem polyClosed_classPH : PolyClosed ClassPH where
  precomp := fun f ⟨k, hL⟩ => ⟨k, (polyClosed_classSigmaP k).precomp f hL⟩
  majOddLoop := fun tB sizeArg ⟨k, hR⟩ => ⟨k, (polyClosed_classSigmaP k).majOddLoop tB sizeArg hR⟩
  allLoop := fun tB sizeArg ⟨k, hR⟩ => ⟨k, (polyClosed_classSigmaP k).allLoop tB sizeArg hR⟩
  anyLoop := fun tB sizeArg ⟨k, hR⟩ => ⟨k, (polyClosed_classSigmaP k).anyLoop tB sizeArg hR⟩

/-- `ClassNP` is `PolyClosed`. -/
theorem polyClosed_classNP : PolyClosed ClassNP := polyClosed_existsOp polyClosed_classP

/-- `ClassCoNP` is `PolyClosed`. -/
theorem polyClosed_classCoNP : PolyClosed ClassCoNP := polyClosed_forallOp polyClosed_classP

/-! ## Section 3: Exact Pure-`ℚ` MGF Chernoff Majority Amplification -/

/-- Exact integer moment-generating-function Markov inequality for odd-majority voting over
`N = 2 * s + 1` independent `m`-bit trials: for any integer base `α ≥ 1`,
`α^(s + 1) * countTrue (N * m) (maj) ≤ ((α - 1) * countTrue m P + 2^m)^N`. -/
theorem mgf_markov_odd_maj (α s m : ℕ) (hα : 1 ≤ α) (P : BinVec m → Prop) [DecidablePred P] :
    let N := 2 * s + 1
    α ^ (s + 1) * countTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))) ≤
      ((α - 1) * countTrue m P + 2 ^ m) ^ N := by
  intro N
  let w : BinVec m → ℕ := fun b => if P b then α else 1
  -- Exact evaluation of a single-trial MGF sum: `∑ b, w b = (α - 1) * countTrue m P + 2^m`.
  have hsingle : (∑ b : BinVec m, w b) = (α - 1) * countTrue m P + 2 ^ m := by
    have hsplit : (∑ b : BinVec m, w b) =
        (∑ b ∈ Finset.univ.filter P, w b) + (∑ b ∈ Finset.univ.filter (fun b => ¬ P b), w b) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P w]
    have h1 : (∑ b ∈ Finset.univ.filter P, w b) = countTrue m P * α := by
      have : ∀ b ∈ Finset.univ.filter P, w b = α := fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp [w, hb]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, countTrue]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b => ¬ P b), w b) = countTrue m (fun b => ¬ P b) := by
      have : ∀ b ∈ Finset.univ.filter (fun b => ¬ P b), w b = 1 := fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp [w, hb]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one, countTrue]
    have htot := countTrue_add_not m P
    rw [hsplit, h1, h2]
    have hmul : (α - 1) * countTrue m P + countTrue m P = countTrue m P * α := by
      have hsub : (α - 1) + 1 = α := by omega
      calc (α - 1) * countTrue m P + countTrue m P
          = ((α - 1) + 1) * countTrue m P := by ring
        _ = α * countTrue m P := by rw [hsub]
        _ = countTrue m P * α := Nat.mul_comm _ _
    omega
  -- Exact product-space MGF identity via `Fintype.prod_sum`.
  have hprod : (∑ f : Fin N → BinVec m, ∏ j : Fin N, w (f j)) =
      ((α - 1) * countTrue m P + 2 ^ m) ^ N := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : BinVec m) => w b)]
    simp [hsingle]
  -- Lower bound each majority-accepting tuple `f` by `α^(s + 1)`.
  have hhits : ∀ f : Fin N → BinVec m,
      (List.finRange N).countP (fun j => decide (P (f j))) =
        (Finset.univ.filter (fun j : Fin N => P (f j))).card := by
    intro f
    rw [List.countP_eq_length_filter]
    have hnd : (List.finRange N).Nodup := List.nodup_finRange N
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext j
    simp
  have hterm : ∀ f : Fin N → BinVec m,
      ∏ j : Fin N, w (f j) = α ^ (Finset.univ.filter (fun j : Fin N => P (f j))).card := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => P (f j))
      (fun j => w (f j))]
    have hpos : (∏ j ∈ Finset.univ.filter (fun j : Fin N => P (f j)), w (f j)) =
        α ^ (Finset.univ.filter (fun j : Fin N => P (f j))).card := by
      have : ∀ j ∈ Finset.univ.filter (fun j : Fin N => P (f j)), w (f j) = α := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [w, hj]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hneg : (∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬ P (f j)), w (f j)) = 1 := by
      have : ∀ j ∈ Finset.univ.filter (fun j : Fin N => ¬ P (f j)), w (f j) = 1 := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [w, hj]
      rw [Finset.prod_congr rfl this, Finset.prod_const_one]
    rw [hpos, hneg, mul_one]
  -- Transfer the count from `BinVec (N * m)` to `Fin N → BinVec m` via `blockEquiv`.
  let GoodF : Finset (Fin N → BinVec m) :=
    Finset.univ.filter (fun f => N < 2 * (List.finRange N).countP (fun j => decide (P (f j))))
  have hcard_eq : countTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))) = GoodF.card := by
    unfold countTrue
    refine Finset.card_bij (fun r _ => unflattenVec r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodF] at hr ⊢; exact hr
    · intro r₁ _ r₂ _ h; exact (blockEquiv N m).injective h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodF] at hf
      exact ⟨flattenVec f, by simp [hf], unflattenVec_flattenVec f⟩
  rw [hcard_eq, ← hprod]
  calc α ^ (s + 1) * GoodF.card
      = GoodF.card * α ^ (s + 1) := Nat.mul_comm _ _
    _ = ∑ _f ∈ GoodF, α ^ (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ GoodF, ∏ j : Fin N, w (f j) := by
        refine Finset.sum_le_sum fun f hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodF] at hf
        rw [hhits f] at hf
        rw [hterm f]
        have hge : s + 1 ≤ (Finset.univ.filter (fun j : Fin N => P (f j))).card := by
          have hf' : 2 * s + 1 < 2 * (Finset.univ.filter (fun j : Fin N => P (f j))).card := hf
          omega
        exact Nat.pow_le_pow_right hα hge
    _ ≤ ∑ f : Fin N → BinVec m, ∏ j : Fin N, w (f j) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Pure-`ℚ` Chernoff tail bound with `α = 3`: if `probTrue m P ≤ 1/4`, then over `N = 2*s + 1`
independent trials, `probTrue (N * m) (strict majority accepts) ≤ (1/2) * (3/4)^s`. -/
theorem probTrue_odd_maj_le_quarter (s m : ℕ) (P : BinVec m → Prop) [DecidablePred P]
    (hP : probTrue m P ≤ (1 : ℚ) / 4) :
    let N := 2 * s + 1
    probTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))) ≤
      (1 / 2 : ℚ) * ((3 : ℚ) / 4) ^ s := by
  intro N
  have hcount : 4 * countTrue m P ≤ 2 ^ m := by
    have := (probTrue_le_rat_iff (m := m) (a := 1) (b := 4) (by decide) P).mp (by simpa using hP)
    simpa using this
  have hmgf := mgf_markov_odd_maj 3 s m (by decide) P
  dsimp only at hmgf
  have hbase : 2 * (2 * countTrue m P + 2 ^ m) ≤ 3 * 2 ^ m := by omega
  have hpow : (2 * (2 * countTrue m P + 2 ^ m)) ^ N ≤ (3 * 2 ^ m) ^ N :=
    Nat.pow_le_pow_left hbase N
  have hmul : 2 ^ N * (3 ^ (s + 1) * countTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j))))) ≤
      3 ^ N * (2 ^ m) ^ N := by
    calc 2 ^ N * (3 ^ (s + 1) * countTrue (N * m) (fun r =>
            N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))))
        ≤ 2 ^ N * (2 * countTrue m P + 2 ^ m) ^ N := Nat.mul_le_mul_left _ hmgf
      _ = (2 * (2 * countTrue m P + 2 ^ m)) ^ N := (Nat.mul_pow ..).symm
      _ ≤ (3 * 2 ^ m) ^ N := hpow
      _ = 3 ^ N * (2 ^ m) ^ N := Nat.mul_pow ..
  have h3split : 3 ^ N = 3 ^ (s + 1) * 3 ^ s := by
    rw [← pow_add]; congr 1; dsimp [N]; omega
  have hcancel : 2 ^ N * countTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))) ≤
      3 ^ s * 2 ^ (N * m) := by
    have hpos : 0 < 3 ^ (s + 1) := by positivity
    have hmul' : 3 ^ (s + 1) * (2 ^ N * countTrue (N * m) (fun r =>
        N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j))))) ≤
        3 ^ (s + 1) * (3 ^ s * 2 ^ (N * m)) := by
      have h1 : (2 ^ m) ^ N = 2 ^ (N * m) := by rw [← pow_mul, Nat.mul_comm m N]
      rw [h3split, h1] at hmul
      linarith
    exact Nat.le_of_mul_le_mul_left hmul' hpos
  unfold probTrue
  have hQ : ((2 ^ N : ℕ) : ℚ) * (countTrue (N * m) (fun r =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r j)))) : ℚ) ≤
      ((3 ^ s : ℕ) : ℚ) * ((2 ^ (N * m) : ℕ) : ℚ) := by
    exact_mod_cast hcancel
  have h2N : (2 ^ N : ℚ) = 2 * 4 ^ s := by
    dsimp [N]
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hden1 : (0 : ℚ) < (2 ^ (N * m) : ℚ) := by positivity
  have hden2 : (0 : ℚ) < (2 ^ N : ℚ) := by positivity
  rw [div_pow]
  have hrhs : (1 / 2 : ℚ) * (3 ^ s / 4 ^ s) = (3 ^ s : ℚ) / (2 ^ N : ℚ) := by
    rw [h2N]; ring
  rw [hrhs, div_le_div_iff₀ hden1 hden2]
  push_cast at hQ
  linarith

/-- Exponential decay bound: for `s = 3 * q`, `(1/2) * (3/4)^(3*q) ≤ 1 / 2^(q + 1) ≤ 1 / 2^q`. -/
theorem half_three_quarters_pow_le (q : ℕ) :
    (1 / 2 : ℚ) * ((3 : ℚ) / 4) ^ (3 * q) ≤ (1 : ℚ) / (2 ^ q : ℚ) := by
  have h3 : ((3 : ℚ) / 4) ^ 3 ≤ 1 / 2 := by norm_num
  have hpow : (((3 : ℚ) / 4) ^ 3) ^ q ≤ (1 / 2 : ℚ) ^ q :=
    pow_le_pow_left₀ (by positivity) h3 q
  rw [← pow_mul] at hpow
  have h1 : (1 / 2 : ℚ) ^ q = (1 : ℚ) / (2 ^ q : ℚ) := by rw [one_div, inv_pow, one_div]
  rw [h1] at hpow
  have hpos : (0 : ℚ) ≤ (1 : ℚ) / (2 ^ q : ℚ) := by positivity
  linarith

/-- Pure-`ℚ` Chernoff constant-gap booster (`α = 2`): if `probTrue m P ≤ 5/16`, then over
`N = 2 * 8 + 1 = 17` independent trials, `probTrue (17 * m) (strict majority) ≤ 1/4`. -/
theorem probTrue_odd_maj_17_le_quarter (m : ℕ) (P : BinVec m → Prop) [DecidablePred P]
    (hP : probTrue m P ≤ (5 : ℚ) / 16) :
    probTrue (17 * m) (fun r =>
      17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))) ≤
      (1 : ℚ) / 4 := by
  have hcount : 16 * countTrue m P ≤ 5 * 2 ^ m := by
    have := (probTrue_le_rat_iff (m := m) (a := 5) (b := 16) (by decide) P).mp (by simpa using hP)
    simpa using this
  have hmgf := mgf_markov_odd_maj 2 8 m (by decide) P
  dsimp only at hmgf
  have hbase : 16 * (1 * countTrue m P + 2 ^ m) ≤ 21 * 2 ^ m := by omega
  have hpow : (16 * (1 * countTrue m P + 2 ^ m)) ^ 17 ≤ (21 * 2 ^ m) ^ 17 :=
    Nat.pow_le_pow_left hbase 17
  have hmul : 16 ^ 17 * (2 ^ 9 * countTrue (17 * m) (fun r =>
      17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j))))) ≤
      21 ^ 17 * 2 ^ (17 * m) := by
    calc 16 ^ 17 * (2 ^ 9 * countTrue (17 * m) (fun r =>
            17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))))
        ≤ 16 ^ 17 * (1 * countTrue m P + 2 ^ m) ^ 17 := Nat.mul_le_mul_left _ hmgf
      _ = (16 * (1 * countTrue m P + 2 ^ m)) ^ 17 := (Nat.mul_pow ..).symm
      _ ≤ (21 * 2 ^ m) ^ 17 := hpow
      _ = 21 ^ 17 * (2 ^ m) ^ 17 := Nat.mul_pow ..
      _ = 21 ^ 17 * 2 ^ (17 * m) := by rw [← pow_mul, Nat.mul_comm m 17]
  have hnum : 4 * 21 ^ 17 ≤ 16 ^ 17 * 2 ^ 9 := by norm_num
  have h4 : 4 * countTrue (17 * m) (fun r =>
      17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))) ≤
      2 ^ (17 * m) := by
    have hpos : 0 < 16 ^ 17 * 2 ^ 9 := by positivity
    have hstep : (16 ^ 17 * 2 ^ 9) * (4 * countTrue (17 * m) (fun r =>
        17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j))))) ≤
        (16 ^ 17 * 2 ^ 9) * 2 ^ (17 * m) := by
      calc (16 ^ 17 * 2 ^ 9) * (4 * countTrue (17 * m) (fun r =>
              17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))))
          = 4 * (16 ^ 17 * (2 ^ 9 * countTrue (17 * m) (fun r =>
              17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))))) := by
            ring
        _ ≤ 4 * (21 ^ 17 * 2 ^ (17 * m)) := Nat.mul_le_mul_left 4 hmul
        _ = (4 * 21 ^ 17) * 2 ^ (17 * m) := by ring
        _ ≤ (16 ^ 17 * 2 ^ 9) * 2 ^ (17 * m) := Nat.mul_le_mul_right _ hnum
    exact Nat.le_of_mul_le_mul_left hstep hpos
  exact (probTrue_le_rat_iff (m := 17 * m) (a := 1) (b := 4) (by decide) _).mpr (by simpa using h4)

/-- Odd-majority negation symmetry: on `N = 2*s + 1` trials, strict majority of `P` fails iff
strict majority of `¬ P` holds. -/
theorem odd_maj_not_iff (s m : ℕ) (P : BinVec m → Prop) [DecidablePred P] (r : BinVec ((2 * s + 1) * m)) :
    ¬ (2 * s + 1 < 2 * (List.finRange (2 * s + 1)).countP (fun j => decide (P (unflattenVec r j)))) ↔
      2 * s + 1 < 2 * (List.finRange (2 * s + 1)).countP (fun j => decide (¬ P (unflattenVec r j))) := by
  have hsum := list_countP_add_not (List.finRange (2 * s + 1)) (fun j => decide (P (unflattenVec r j)))
  rw [List.length_finRange] at hsum
  have hcongr : (List.finRange (2 * s + 1)).countP (fun j => !decide (P (unflattenVec r j))) =
      (List.finRange (2 * s + 1)).countP (fun j => decide (¬ P (unflattenVec r j))) :=
    List.countP_congr fun j _ => by by_cases h : P (unflattenVec r j) <;> simp [h]
  rw [hcongr] at hsum
  omega

/-- `zf87_bp_amplification` with an explicit coin-length upper bound `m'.eval n ≤ 28 * q.eval n * m.eval n`,
needed by the Zachos–Fürer `k`-tape shift-covering proof (`m' < 2^q`). -/
theorem zf87_bp_amplification_bounded {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    {R : Lang} {m : PolyBound} (hR : 𝒞 R)
    (hspec : ∀ x : Word,
      (L x = true →
        (3 : ℚ) / 4 ≤ probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true)) ∧
      (L x = false →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) ≤ (1 : ℚ) / 4))
    (q : PolyBound) :
    ∃ (R' : Lang) (m' : PolyBound), 𝒞 R' ∧
      (∀ n : ℕ, m'.eval n ≤ 28 * q.eval n * m.eval n) ∧
      ∀ x : Word,
        (L x = true →
          1 - (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ) ≤
            probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true)) ∧
        (L x = false →
          probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) ≤
            (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ)) := by
  let sB : PolyBound := q.scale 3
  let nB : PolyBound := (sB.scale 2).add (PolyBound.const 1)
  let m' : PolyBound := nB.mul m
  have hm'_ub : ∀ n : ℕ, m'.eval n ≤ 28 * q.eval n * m.eval n := by
    intro n
    have hnB_le : nB.eval n ≤ 7 * q.eval n := by
      have hqc : 1 ≤ q.c := q.hc
      have hpow : (n + 1) ^ max q.k 0 = (n + 1) ^ q.k := by simp
      dsimp only [nB, sB]
      unfold PolyBound.eval PolyBound.add PolyBound.scale PolyBound.const
      dsimp only
      rw [hpow]
      have h1 : (2 * (3 * q.c) + 1) * (n + 1) ^ q.k ≤ 7 * q.c * (n + 1) ^ q.k :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 7 * (q.c * (n + 1) ^ q.k + q.c) = 7 * q.c * (n + 1) ^ q.k + 7 * q.c := by ring
      omega
    have hmul_ub : m'.eval n ≤ 4 * nB.eval n * m.eval n := by
      have hprod : nB.eval n * m.eval n =
          (nB.c * (n + 1) ^ nB.k + nB.c) * (m.c * (n + 1) ^ m.k + m.c) := rfl
      have hge : nB.c * m.c * (n + 1) ^ (nB.k + m.k) + nB.c * m.c ≤ nB.eval n * m.eval n := by
        rw [hprod, pow_add]
        have hexp : (nB.c * (n + 1) ^ nB.k + nB.c) * (m.c * (n + 1) ^ m.k + m.c) =
            nB.c * m.c * ((n + 1) ^ nB.k * (n + 1) ^ m.k) + nB.c * m.c +
            (nB.c * m.c * (n + 1) ^ nB.k + nB.c * m.c * (n + 1) ^ m.k) := by ring
        omega
      dsimp only [m']
      unfold PolyBound.eval PolyBound.mul
      dsimp only
      have h4 : 4 * nB.c * m.c * (n + 1) ^ (nB.k + m.k) + 4 * nB.c * m.c =
          4 * (nB.c * m.c * (n + 1) ^ (nB.k + m.k) + nB.c * m.c) := by ring
      have hmul4 : 4 * (nB.c * m.c * (n + 1) ^ (nB.k + m.k) + nB.c * m.c) ≤
          4 * (nB.eval n * m.eval n) := Nat.mul_le_mul_left 4 hge
      rw [hprod] at hmul4
      linarith
    calc m'.eval n ≤ 4 * nB.eval n * m.eval n := hmul_ub
      _ ≤ 4 * (7 * q.eval n) * m.eval n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hnB_le)
      _ = 28 * q.eval n * m.eval n := by ring
  let xP : WordProg := .fst (.fst .input)
  let rP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let stepProg : WordProg := .pair xP (.blockSlice rP jP m xP)
  have hMaj : 𝒞 (fun z =>
      let N := 2 * sB.eval (fstWord z).length + 1
      decide (N < 2 * (List.finRange N).countP (fun j =>
        R (stepProg.eval (pairWord z (unary j.1)))))) :=
    h𝒞.majOddLoop sB (.fst .input) (h𝒞.precomp stepProg hR)
  refine ⟨_, m', hMaj, hm'_ub, fun x => ?_⟩
  set s := sB.eval x.length
  set N := 2 * s + 1
  set mx := m.eval x.length
  have hN_le : N ≤ nB.eval x.length := by
    have h1 := PolyBound.le_add_eval (sB.scale 2) (PolyBound.const 1) x.length
    have h2 := PolyBound.le_const_eval 1 (by decide) x.length
    simp only [PolyBound.scale_eval] at h1
    dsimp only [nB]; omega
  have hNm_le : N * mx ≤ m'.eval x.length :=
    (Nat.mul_le_mul_right mx hN_le).trans (PolyBound.le_mul_eval nB m x.length)
  let P : BinVec mx → Prop := fun b => R (pairWord x (vecToWord b)) = true
  have hproj :
      probTrue (m'.eval x.length) (fun r =>
        (let N' := 2 * sB.eval (fstWord (pairWord x (vecToWord r))).length + 1
         decide (N' < 2 * (List.finRange N').countP (fun j =>
           R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))))) = true) =
      probTrue (N * mx) (fun r0 =>
        N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r0 j)))) := by
    let Q : BinVec (N * mx) → Prop := fun r0 =>
      N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r0 j)))
    have hcongr : probTrue (m'.eval x.length) (fun r =>
        (let N' := 2 * sB.eval (fstWord (pairWord x (vecToWord r))).length + 1
         decide (N' < 2 * (List.finRange N').countP (fun j =>
           R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))))) = true) =
        probTrue (m'.eval x.length)
          (fun r => Q (fun i : Fin (N * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hNm_le⟩)) := by
      refine probTrue_congr fun r => ?_
      dsimp only
      rw [fstWord_pairWord]
      simp only [decide_eq_true_eq, Q]
      have hcnt : ∀ j : Fin N,
          R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1))) =
            decide (P (unflattenVec (fun i : Fin (N * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hNm_le⟩) j)) := by
        intro j
        have hstep : stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)) =
            pairWord x (sliceWord (vecToWord r) (j.1 * mx) mx) := by
          simp [stepProg, xP, rP, jP, WordProg.eval, mx]
        have hsl : sliceWord (vecToWord r) (j.1 * mx) mx =
            vecToWord (unflattenVec (fun i : Fin (N * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hNm_le⟩) j) := by
          apply List.ext_getElem
          · simp [sliceWord, vecToWord]
          · intro i h1 h2
            have hi : i < mx := by simpa [vecToWord] using h2
            have hlt : j.1 * mx + i < N * mx := by
              have hj : j.1 + 1 ≤ N := j.2
              have hm : (j.1 + 1) * mx ≤ N * mx := Nat.mul_le_mul_right mx hj
              have hadd : j.1 * mx + mx = (j.1 + 1) * mx := by ring
              omega
            have hlt2 : j.1 * mx + i < m'.eval x.length := Nat.lt_of_lt_of_le hlt hNm_le
            simp [sliceWord, vecToWord, unflattenVec, List.getD_eq_getElem?_getD, hlt2]
        rw [hstep, hsl]
        simp [P]
      have hcountEq :
          (List.finRange N).countP
            (fun j => R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))) =
          (List.finRange N).countP
            (fun j => decide (P (unflattenVec (fun i : Fin (N * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hNm_le⟩) j))) :=
        List.countP_congr fun j _ => by simp [hcnt j]
      rw [hcountEq]
    rw [hcongr, probTrue_prefix_drop hNm_le Q]
  rw [hproj]
  have hs_eq : s = 3 * q.eval x.length := by
    simp [s, sB]
  constructor
  · intro hLx
    have hyes := (hspec x).1 hLx
    have hnot : probTrue mx (fun b => ¬ P b) ≤ (1 : ℚ) / 4 := by
      rw [probTrue_not]; linarith
    have htail := probTrue_odd_maj_le_quarter s mx (fun b => ¬ P b) hnot
    dsimp only at htail
    have hcomp : 1 - probTrue (N * mx) (fun r0 =>
        N < 2 * (List.finRange N).countP (fun j => decide (P (unflattenVec r0 j)))) =
        probTrue (N * mx) (fun r0 =>
          N < 2 * (List.finRange N).countP (fun j => decide (¬ P (unflattenVec r0 j)))) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r0 => odd_maj_not_iff s mx P r0
    have hdec := half_three_quarters_pow_le (q.eval x.length)
    rw [← hs_eq] at hdec
    linarith
  · intro hLx
    have hno := (hspec x).2 hLx
    have htail := probTrue_odd_maj_le_quarter s mx P hno
    dsimp only at htail
    have hdec := half_three_quarters_pow_le (q.eval x.length)
    rw [← hs_eq] at hdec
    exact htail.trans hdec

/-- **Exact Pure-`ℚ` MGF Chernoff Amplification for `∃⁺ · 𝒞` (`zf87_bp_amplification`):**
For every `PolyClosed` class `𝒞`, every language `L ∈ ProbOp 𝒞`, and every target exponent
polynomial `q : PolyBound`, there exist a predicate `R' ∈ 𝒞` and coin bound `m' : PolyBound`
achieving error `≤ 2^{-q(|x|)}` on BOTH sides:
- `L x = true  → probTrue (m'.eval |x|) (fun r => R' (pairWord x (vecToWord r)) = true) ≥ 1 - 2^{-q(|x|)}`,
- `L x = false → probTrue (m'.eval |x|) (fun r => R' (pairWord x (vecToWord r)) = true) ≤ 2^{-q(|x|)}`. -/
theorem zf87_bp_amplification {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ProbOp 𝒞 L) (q : PolyBound) :
    ∃ (R' : Lang) (m' : PolyBound), 𝒞 R' ∧
      ∀ x : Word,
        (L x = true →
          1 - (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ) ≤
            probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true)) ∧
        (L x = false →
          probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) ≤
            (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ)) := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  obtain ⟨R', m', hR', _, hspec'⟩ := zf87_bp_amplification_bounded h𝒞 hR hspec q
  exact ⟨R', m', hR', hspec'⟩

/-- **Constant-Gap Boosting (`11/16 vs 5/16 → 3/4 vs 1/4`):**
Any `R ∈ 𝒞` (`PolyClosed 𝒞`) separating `L` with probability `≥ 11/16` vs `≤ 5/16` places
`L ∈ ProbOp 𝒞` via `17`-fold odd-majority amplification. -/
theorem zf87_bp_of_gap_5_16 {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (R : Lang) (m : PolyBound) (hR : 𝒞 R)
    (hgap : ∀ x : Word,
      (L x = true →
        (11 : ℚ) / 16 ≤ probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true)) ∧
      (L x = false →
        probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) ≤ (5 : ℚ) / 16)) :
    ProbOp 𝒞 L := by
  -- Use `sB = const 4` whose `eval = 2 * 4 = 8`, so `2 * 8 + 1 = 17`!
  let sB : PolyBound := PolyBound.const 4
  let m' : PolyBound := m.scale 17
  let xP : WordProg := .fst (.fst .input)
  let rP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let stepProg : WordProg := .pair xP (.blockSlice rP jP m xP)
  have hMaj : 𝒞 (fun z =>
      let N := 2 * sB.eval (fstWord z).length + 1
      decide (N < 2 * (List.finRange N).countP (fun j =>
        R (stepProg.eval (pairWord z (unary j.1)))))) :=
    h𝒞.majOddLoop sB (.fst .input) (h𝒞.precomp stepProg hR)
  refine ⟨_, m', hMaj, fun x => ?_⟩
  have hs8 : sB.eval x.length = 8 := by simp [sB, PolyBound.eval, PolyBound.const]
  let P : BinVec (m.eval x.length) → Prop := fun b => R (pairWord x (vecToWord b)) = true
  have hcongr :
      probTrue (m'.eval x.length) (fun r =>
        (let N' := 2 * sB.eval (fstWord (pairWord x (vecToWord r))).length + 1
         decide (N' < 2 * (List.finRange N').countP (fun j =>
           R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))))) = true) =
      probTrue (17 * m.eval x.length) (fun r =>
        17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))) := by
    rw [probTrue_word_cast (PolyBound.scale_eval 17 m (by decide) x.length)
      (fun w =>
        (let N' := 2 * sB.eval (fstWord (pairWord x w)).length + 1
         decide (N' < 2 * (List.finRange N').countP (fun j =>
           R (stepProg.eval (pairWord (pairWord x w) (unary j.1)))))) = true)]
    refine probTrue_congr fun r => ?_
    dsimp only
    rw [fstWord_pairWord, hs8]
    simp only [decide_eq_true_eq]
    have hcnt : ∀ j : Fin 17,
        R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1))) =
          decide (P (unflattenVec r j)) := by
      intro j
      have hst : stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)) =
          pairWord x (sliceWord (vecToWord r) (j.1 * m.eval x.length) (m.eval x.length)) := by
        simp [stepProg, xP, rP, jP, WordProg.eval]
      rw [hst, sliceWord_unflattenVec r j]
      simp [P]
    have hcountEq :
        (List.finRange 17).countP
          (fun j => R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))) =
        (List.finRange 17).countP (fun j => decide (P (unflattenVec r j))) :=
      List.countP_congr fun j _ => by simp [hcnt j]
    rw [hcountEq]
  rw [hcongr]
  constructor
  · intro hLx
    have hyes := (hgap x).1 hLx
    have hnot : probTrue (m.eval x.length) (fun b => ¬ P b) ≤ (5 : ℚ) / 16 := by
      rw [probTrue_not]; linarith
    have htail := probTrue_odd_maj_17_le_quarter (m.eval x.length) (fun b => ¬ P b) hnot
    have hcomp : 1 - probTrue (17 * m.eval x.length) (fun r =>
        17 < 2 * (List.finRange 17).countP (fun j => decide (P (unflattenVec r j)))) =
        probTrue (17 * m.eval x.length) (fun r =>
          17 < 2 * (List.finRange 17).countP (fun j => decide (¬ P (unflattenVec r j)))) := by
      rw [← probTrue_not]
      exact probTrue_congr fun r => odd_maj_not_iff 8 (m.eval x.length) P r
    linarith
  · intro hLx
    exact probTrue_odd_maj_17_le_quarter (m.eval x.length) P ((hgap x).2 hLx)

/-- **One-Sided Exponential Amplification for `∀ᴿ · 𝒞` (`zf87_corp_amplification`):**
`q`-fold conjunction boosts `∀ᴿ · 𝒞` from `(1 vs ≤ 1/2)` to `(1 vs ≤ 2^{-q(|x|)})`. -/
theorem zf87_corp_amplification {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : CoRandomOp 𝒞 L) (q : PolyBound) :
    ∃ (R' : Lang) (m' : PolyBound), 𝒞 R' ∧
      ∀ x : Word,
        (L x = true →
          probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) = 1) ∧
        (L x = false →
          probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) ≤
            (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ)) := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  let m' : PolyBound := q.mul m
  let xP : WordProg := .fst (.fst .input)
  let rP : WordProg := .snd (.fst .input)
  let jP : WordProg := .snd .input
  let stepProg : WordProg := .pair xP (.blockSlice rP jP m xP)
  have hAll : 𝒞 (fun z =>
      let t := q.eval (fstWord z).length
      (List.finRange t).all (fun j => R (stepProg.eval (pairWord z (unary j.1))))) :=
    h𝒞.allLoop q (.fst .input) (h𝒞.precomp stepProg hR)
  refine ⟨_, m', hAll, fun x => ?_⟩
  set t := q.eval x.length
  set mx := m.eval x.length
  have htm_le : t * mx ≤ m'.eval x.length := PolyBound.le_mul_eval q m x.length
  let P : BinVec mx → Prop := fun b => R (pairWord x (vecToWord b)) = true
  have hproj :
      probTrue (m'.eval x.length) (fun r =>
        (let t' := q.eval (fstWord (pairWord x (vecToWord r))).length
         (List.finRange t').all (fun j =>
           R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1))))) = true) =
      probTrue (t * mx) (fun r0 => ∀ j : Fin t, P (unflattenVec r0 j)) := by
    let Q : BinVec (t * mx) → Prop := fun r0 => ∀ j : Fin t, P (unflattenVec r0 j)
    have hcongr : probTrue (m'.eval x.length) (fun r =>
        (let t' := q.eval (fstWord (pairWord x (vecToWord r))).length
         (List.finRange t').all (fun j =>
           R (stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1))))) = true) =
        probTrue (m'.eval x.length)
          (fun r => Q (fun i : Fin (t * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 htm_le⟩)) := by
      refine probTrue_congr fun r => ?_
      dsimp only
      rw [fstWord_pairWord]
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Q]
      refine forall_congr' fun j => ?_
      have hst : stepProg.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)) =
          pairWord x (sliceWord (vecToWord r) (j.1 * mx) mx) := by
        simp [stepProg, xP, rP, jP, WordProg.eval, mx]
      have hsl : sliceWord (vecToWord r) (j.1 * mx) mx =
          vecToWord (unflattenVec (fun i : Fin (t * mx) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 htm_le⟩) j) := by
        apply List.ext_getElem
        · simp [sliceWord, vecToWord]
        · intro i h1 h2
          have hi : i < mx := by simpa [vecToWord] using h2
          have hlt : j.1 * mx + i < t * mx := by
            have hj : j.1 + 1 ≤ t := j.2
            have hm : (j.1 + 1) * mx ≤ t * mx := Nat.mul_le_mul_right mx hj
            have hadd : j.1 * mx + mx = (j.1 + 1) * mx := by ring
            omega
          have hlt2 : j.1 * mx + i < m'.eval x.length := Nat.lt_of_lt_of_le hlt htm_le
          simp [sliceWord, vecToWord, unflattenVec, List.getD_eq_getElem?_getD, hlt2]
      rw [hst, hsl]
    rw [hcongr, probTrue_prefix_drop htm_le Q]
  have hblock : probTrue (t * mx) (fun r0 => ∀ j : Fin t, P (unflattenVec r0 j)) =
      (probTrue mx P) ^ t := probTrue_all_blocks (k := t) (m := mx) P
  rw [hproj, hblock]
  constructor
  · intro hLx
    rw [(hspec x).1 hLx, one_pow]
  · intro hLx
    have hno := (hspec x).2 hLx
    have hpow := pow_le_pow_left₀ (probTrue_nonneg mx P) hno t
    simpa [one_div, inv_pow] using hpow

/-- **One-Sided Exponential Amplification for `∃ᴿ · 𝒞` (`zf87_rp_amplification`):**
Dually boosts `∃ᴿ · 𝒞` from `(≥ 1/2 vs 0)` to `(≥ 1 - 2^{-q(|x|)} vs 0)`. -/
theorem zf87_rp_amplification {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : OneSidedProbOp 𝒞 L) (q : PolyBound) :
    ∃ (R' : Lang) (m' : PolyBound), 𝒞 R' ∧
      ∀ x : Word,
        (L x = true →
          1 - (1 : ℚ) / (2 ^ (q.eval x.length) : ℚ) ≤
            probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true)) ∧
        (L x = false →
          probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) = 0) := by
  have hco : CoRandomOp (ComplClass 𝒞) (fun x => !L x) := by
    have heq := complClass_oneSidedProbOp 𝒞
    have hmem : ComplClass (OneSidedProbOp 𝒞) (fun x => !L x) := by
      simpa [ComplClass] using hL
    rw [heq] at hmem
    exact hmem
  obtain ⟨R', m', hR', hspec⟩ := zf87_corp_amplification (polyClosed_complClass h𝒞) hco q
  refine ⟨fun z => !R' z, m', hR', fun x => ?_⟩
  have hcomp : probTrue (m'.eval x.length) (fun r => (!R' (pairWord x (vecToWord r))) = true) =
      1 - probTrue (m'.eval x.length) (fun r => R' (pairWord x (vecToWord r)) = true) := by
    rw [← probTrue_not]
    exact probTrue_congr fun r => by cases R' (pairWord x (vecToWord r)) <;> simp
  constructor
  · intro hLx
    have hno := (hspec x).2 (by simp [hLx])
    linarith
  · intro hLx
    have hyes := (hspec x).1 (by simp [hLx])
    linarith

/-! ## Section 4: Zachos–Fürer Operator Algebra Identities -/

/-- **Idempotence of `∃` (`∃ · ∃ · 𝒞 = ∃ · 𝒞`):** Merging two polynomial witness blocks into a
single concatenated witness vector via `splitEquiv`. -/
theorem zf87_exists_idempotent {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    ExistsOp (ExistsOp 𝒞) = ExistsOp 𝒞 := by
  funext L
  apply propext
  constructor
  · rintro ⟨R₁, p₁, ⟨R₂, p₂, hR₂, hspec₂⟩, hspec₁⟩
    let pairLenB : PolyBound := (PolyBound.linear 2 1).add p₁
    let p₂' : PolyBound := p₂.comp pairLenB
    let totB : PolyBound := p₁.add p₂'
    let xP : WordProg := .fst .input
    let wP : WordProg := .snd .input
    let y₁P : WordProg := .prefixSlice wP p₁ xP
    let xy₁P : WordProg := .pair xP y₁P
    let y₂P : WordProg := .polySlice wP p₁ xP p₂ xy₁P
    let combProg : WordProg := .pair xy₁P y₂P
    refine ⟨fun z => R₂ (combProg.eval z), totB, h𝒞.precomp combProg hR₂, fun x => ?_⟩
    have hp₁ : p₁.eval x.length + p₂'.eval x.length ≤ totB.eval x.length :=
      PolyBound.le_add_eval p₁ p₂' x.length
    have hlen : ∀ y₁ : BinVec (p₁.eval x.length),
        p₂.eval (pairWord x (vecToWord y₁)).length ≤ p₂'.eval x.length := by
      intro y₁
      have h1 : (pairWord x (vecToWord y₁)).length ≤ pairLenB.eval x.length := by
        rw [pairWord_length, vecToWord_length]
        have hlin := PolyBound.le_linear_eval 2 1 x.length
        have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) p₁ x.length
        dsimp only [pairLenB]; omega
      exact (p₂.eval_mono h1).trans (PolyBound.le_comp_eval p₂ pairLenB x.length)
    rw [hspec₁ x]
    constructor
    · rintro ⟨y₁, hy₁⟩
      obtain ⟨y₂, hy₂⟩ := (hspec₂ (pairWord x (vecToWord y₁))).mp hy₁
      let w : BinVec (totB.eval x.length) := padVec (concatVec y₁ (padVec (m := p₂'.eval x.length) y₂))
      refine ⟨w, ?_⟩
      have hslice₁ : sliceWord (vecToWord w) 0 (p₁.eval x.length) = vecToWord y₁ := by
        have h1 : sliceWord (vecToWord w) 0 (p₁.eval x.length) =
            sliceWord (vecToWord (concatVec y₁ (padVec (m := p₂'.eval x.length) y₂))) 0
              (p₁.eval x.length) := by
          apply List.ext_getElem
          · simp [sliceWord]
          · intro i h1 h2
            have hi : i < p₁.eval x.length := by simpa [sliceWord] using h2
            have hlt1 : i < p₁.eval x.length + p₂'.eval x.length := by omega
            have hlt2 : i < totB.eval x.length := Nat.lt_of_lt_of_le hlt1 hp₁
            simp [sliceWord, vecToWord, w, padVec, List.getD_eq_getElem?_getD, hlt1, hlt2]
        rw [h1, sliceWord_splitLeft, splitLeft_concatVec]
      have hslice₂ : sliceWord (vecToWord w) (p₁.eval x.length)
          (p₂.eval (pairWord x (vecToWord y₁)).length) = vecToWord y₂ := by
        apply List.ext_getElem
        · simp only [sliceWord_length, vecToWord_length]
        · intro i h1 h2
          have hi : i < p₂.eval (pairWord x (vecToWord y₁)).length := by
            simpa only [vecToWord_length] using h2
          have hi' : i < p₂'.eval x.length := Nat.lt_of_lt_of_le hi (hlen y₁)
          have hlt1 : p₁.eval x.length + i < p₁.eval x.length + p₂'.eval x.length := by omega
          have hlt2 : p₁.eval x.length + i < totB.eval x.length := Nat.lt_of_lt_of_le hlt1 hp₁
          simp only [sliceWord, vecToWord, List.getElem_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem, List.length_ofFn, hlt2, Option.getD_some, w, padVec,
            concatVec]
          split_ifs
          · omega
          · simp only [Nat.add_sub_cancel_left]
            exact (List.getElem_ofFn ..).symm
          · dsimp only [vecToWord] at hi; omega
      have hcomb : combProg.eval (pairWord x (vecToWord w)) =
          pairWord (pairWord x (vecToWord y₁)) (vecToWord y₂) := by
        simp only [combProg, xy₁P, y₁P, y₂P, xP, wP, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, hslice₁, hslice₂]
      dsimp only
      rw [hcomb]
      exact hy₂
    · rintro ⟨w, hw⟩
      let y₁ : BinVec (p₁.eval x.length) :=
        fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩
      have hslice₁ : sliceWord (vecToWord w) 0 (p₁.eval x.length) = vecToWord y₁ := by
        rw [sliceWord_zero_vecToWord (by omega)]
      let sl₂ := sliceWord (vecToWord w) (p₁.eval x.length)
        (p₂.eval (pairWord x (vecToWord y₁)).length)
      let y₂ : BinVec (p₂.eval (pairWord x (vecToWord y₁)).length) :=
        wordToVec (p₂.eval (pairWord x (vecToWord y₁)).length) sl₂
      have hsl₂ : vecToWord y₂ = sl₂ := by
        apply List.ext_getElem
        · simp only [vecToWord_length, sl₂, sliceWord_length]
        · intro i h1 h2
          have hi : i < sl₂.length := by simpa [vecToWord_length, sl₂] using h2
          simp [vecToWord, y₂, wordToVec, List.getD_eq_getElem?_getD, hi]
      refine ⟨y₁, (hspec₂ (pairWord x (vecToWord y₁))).mpr ⟨y₂, ?_⟩⟩
      simp only [combProg, xy₁P, y₁P, y₂P, xP, wP, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, hslice₁] at hw
      simpa [hsl₂] using hw
  · exact existsOp_mono (fun _ => class_subset_existsOp h𝒞)

/-- **Idempotence of `∀` (`∀ · ∀ · 𝒞 = ∀ · 𝒞`).** -/
theorem zf87_forall_idempotent {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    ForallOp (ForallOp 𝒞) = ForallOp 𝒞 := by
  have h := zf87_exists_idempotent (polyClosed_complClass h𝒞)
  have h2 := congrArg ComplClass h
  rw [complClass_existsOp, complClass_existsOp, complClass_involutive] at h2
  exact h2

/-- Shared two-stage coin-combining program used by `zf87_bp_idempotent` and
`zf87_corp_idempotent`. -/
private def combCoinProg (m₁ m₂ : PolyBound) : WordProg :=
  let xP : WordProg := .fst .input
  let rP : WordProg := .snd .input
  let r₁P : WordProg := .prefixSlice rP m₁ xP
  let xr₁P : WordProg := .pair xP r₁P
  let r₂P : WordProg := .polySlice rP m₁ xP m₂ xr₁P
  .pair xr₁P r₂P

/-- Combined polynomial coin bound for `combCoinProg m₁ m₂`. -/
private def combCoinBound (m₁ m₂ : PolyBound) : PolyBound :=
  m₁.add (m₂.comp ((PolyBound.linear 2 1).add m₁))

/-- Exact Fubini averaging identity for `combCoinProg m₁ m₂` over `combCoinBound m₁ m₂`. -/
private theorem probTrue_combCoinProg (m₁ m₂ : PolyBound) (R₂ : Lang) (x : Word) :
    probTrue ((combCoinBound m₁ m₂).eval x.length)
      (fun r => R₂ ((combCoinProg m₁ m₂).eval (pairWord x (vecToWord r))) = true) =
    (∑ r₁ : BinVec (m₁.eval x.length),
      probTrue (m₂.eval (pairWord x (vecToWord r₁)).length)
        (fun r₂ => R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true)) /
      (2 ^ (m₁.eval x.length) : ℚ) := by
  let a := m₁.eval x.length
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add m₁
  let m₂' : PolyBound := m₂.comp pairLenB
  let b := m₂'.eval x.length
  have hab : a + b ≤ (combCoinBound m₁ m₂).eval x.length := PolyBound.le_add_eval m₁ m₂' x.length
  have hm₂_le : ∀ r₁ : BinVec a, m₂.eval (pairWord x (vecToWord r₁)).length ≤ b := by
    intro r₁
    have h1 : (pairWord x (vecToWord r₁)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, vecToWord_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) m₁ x.length
      dsimp only [pairLenB]
      omega
    exact (m₂.eval_mono h1).trans (PolyBound.le_comp_eval m₂ pairLenB x.length)
  let Qab : BinVec (a + b) → Prop := fun w =>
    let r₁ := splitLeft w
    let r₂ := fun i : Fin (m₂.eval (pairWord x (vecToWord r₁)).length) =>
      splitRight w ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm₂_le r₁)⟩
    R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true
  have hdrop :
      probTrue ((combCoinBound m₁ m₂).eval x.length)
        (fun r => R₂ ((combCoinProg m₁ m₂).eval (pairWord x (vecToWord r))) = true) =
      probTrue (a + b) Qab := by
    have hcongr :
        probTrue ((combCoinBound m₁ m₂).eval x.length)
          (fun r => R₂ ((combCoinProg m₁ m₂).eval (pairWord x (vecToWord r))) = true) =
        probTrue ((combCoinBound m₁ m₂).eval x.length)
          (fun r => Qab (fun i : Fin (a + b) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)) := by
      refine probTrue_congr fun r => ?_
      set w : BinVec (a + b) := fun i : Fin (a + b) => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩
      have hs1 : sliceWord (vecToWord r) 0 a = vecToWord (splitLeft w) := by
        apply List.ext_getElem
        · simp [sliceWord, vecToWord]
        · intro i h1 h2
          have hi : i < a := by simpa [vecToWord] using h2
          have hlt : i < (combCoinBound m₁ m₂).eval x.length := by omega
          simp [sliceWord, vecToWord, w, splitLeft, List.getD_eq_getElem?_getD, hlt]
      have hs2 : sliceWord (vecToWord r) a
          (m₂.eval (pairWord x (vecToWord (splitLeft w))).length) =
          vecToWord (fun i : Fin (m₂.eval (pairWord x (vecToWord (splitLeft w))).length) =>
            splitRight w ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm₂_le (splitLeft w))⟩) := by
        apply List.ext_getElem
        · simp [sliceWord, vecToWord]
        · intro i h1 h2
          have hi : i < m₂.eval (pairWord x (vecToWord (splitLeft w))).length := by
            simpa [vecToWord] using h2
          have hib : i < b := Nat.lt_of_lt_of_le hi (hm₂_le (splitLeft w))
          have hlt : a + i < (combCoinBound m₁ m₂).eval x.length := by omega
          simp [sliceWord, vecToWord, w, splitRight, List.getD_eq_getElem?_getD, hlt]
      have hev : (combCoinProg m₁ m₂).eval (pairWord x (vecToWord r)) =
          pairWord (pairWord x (vecToWord (splitLeft w)))
            (vecToWord (fun i : Fin (m₂.eval (pairWord x (vecToWord (splitLeft w))).length) =>
              splitRight w ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm₂_le (splitLeft w))⟩)) := by
        simp only [combCoinProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord, a, hs1, hs2]
      rw [hev]
    rw [hcongr, probTrue_prefix_drop hab Qab]
  rw [hdrop, probTrue_split_avg (P := fun r₁ r₂full =>
    let r₂ := fun i : Fin (m₂.eval (pairWord x (vecToWord r₁)).length) =>
      r₂full ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm₂_le r₁)⟩
    R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true)]
  congr 1
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  exact probTrue_prefix_drop (hm₂_le r₁)
    (fun r₂ => R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true)

/-- **Idempotence of `∃⁺` (`∃⁺ · ∃⁺ · 𝒞 = ∃⁺ · 𝒞` — Zachos–Fürer 1987):**
Amplifying the inner `∃⁺` to error `≤ 1/64`, combining independent coin tapes `(r₁, r₂)` via
Fubini averaging yields `≥ 189/256 ≥ 11/16` vs `≤ 17/64 ≤ 5/16`, and `zf87_bp_of_gap_5_16`
boosts back to `3/4 vs 1/4`. -/
theorem zf87_bp_idempotent {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    ProbOp (ProbOp 𝒞) = ProbOp 𝒞 := by
  funext L
  apply propext
  constructor
  · rintro ⟨R₁, m₁, hR₁, hspec₁⟩
    obtain ⟨R₂, m₂, hR₂, hspec₂⟩ := zf87_bp_amplification h𝒞 hR₁ (PolyBound.const 3)
    refine zf87_bp_of_gap_5_16 h𝒞 (fun z => R₂ ((combCoinProg m₁ m₂).eval z))
      (combCoinBound m₁ m₂) (h𝒞.precomp (combCoinProg m₁ m₂) hR₂) fun x => ?_
    rw [probTrue_combCoinProg]
    set a := m₁.eval x.length
    let innerProb : BinVec a → ℚ := fun r₁ =>
      probTrue (m₂.eval (pairWord x (vecToWord r₁)).length)
        (fun r₂ => R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true)
    have herr : ∀ r₁ : BinVec a,
        (1 : ℚ) / (2 ^ ((PolyBound.const 3).eval (pairWord x (vecToWord r₁)).length) : ℚ) =
          (1 : ℚ) / 64 := by
      intro r₁
      have h6 : (PolyBound.const 3).eval (pairWord x (vecToWord r₁)).length = 6 := by
        simp [PolyBound.eval, PolyBound.const]
      rw [h6]; norm_num
    let GoodR₁ : Finset (BinVec a) :=
      Finset.univ.filter (fun r₁ => R₁ (pairWord x (vecToWord r₁)) = true)
    have h2a_pos : (0 : ℚ) < (2 ^ a : ℚ) := by positivity
    constructor
    · intro hLx
      have hyes₁ := (hspec₁ x).1 hLx
      have hlb : (GoodR₁.card : ℚ) * ((63 : ℚ) / 64) ≤ ∑ r₁ : BinVec a, innerProb r₁ := by
        calc (GoodR₁.card : ℚ) * ((63 : ℚ) / 64)
            = ∑ _r₁ ∈ GoodR₁, ((63 : ℚ) / 64) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r₁ ∈ GoodR₁, innerProb r₁ := by
              refine Finset.sum_le_sum fun r₁ hr₁ => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodR₁] at hr₁
              have h2 := (hspec₂ (pairWord x (vecToWord r₁))).1 hr₁
              rw [herr r₁] at h2
              linarith
          _ ≤ ∑ r₁ : BinVec a, innerProb r₁ :=
              Finset.sum_le_univ_sum_of_nonneg fun r₁ => probTrue_nonneg _ _
      have hgood_prob : (3 : ℚ) / 4 ≤ (GoodR₁.card : ℚ) / (2 ^ a : ℚ) := hyes₁
      have hstep : ((GoodR₁.card : ℚ) / (2 ^ a : ℚ)) * ((63 : ℚ) / 64) ≤
          (∑ r₁ : BinVec a, innerProb r₁) / (2 ^ a : ℚ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlb (le_of_lt h2a_pos)
      linarith
    · intro hLx
      have hno₁ := (hspec₁ x).2 hLx
      have hub : (∑ r₁ : BinVec a, innerProb r₁) ≤
          (GoodR₁.card : ℚ) + (2 ^ a : ℚ) * ((1 : ℚ) / 64) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r₁ : BinVec a => R₁ (pairWord x (vecToWord r₁)) = true) innerProb]
        have h1 : (∑ r₁ ∈ GoodR₁, innerProb r₁) ≤ (GoodR₁.card : ℚ) := by
          calc (∑ r₁ ∈ GoodR₁, innerProb r₁)
              ≤ ∑ _r₁ ∈ GoodR₁, (1 : ℚ) := Finset.sum_le_sum fun r₁ _ => probTrue_le_one _ _
            _ = (GoodR₁.card : ℚ) := by simp
        have h2 : (∑ r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
            innerProb r₁) ≤ (2 ^ a : ℚ) * ((1 : ℚ) / 64) := by
          calc (∑ r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
                innerProb r₁)
              ≤ ∑ _r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
                ((1 : ℚ) / 64) := by
                refine Finset.sum_le_sum fun r₁ hr₁ => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁
                have hfalse : R₁ (pairWord x (vecToWord r₁)) = false := by
                  cases h : R₁ (pairWord x (vecToWord r₁)) <;> simp_all
                have h2 := (hspec₂ (pairWord x (vecToWord r₁))).2 hfalse
                rw [herr r₁] at h2
                exact h2
            _ = ((Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true)).card : ℚ) *
                ((1 : ℚ) / 64) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 ^ a : ℚ) * ((1 : ℚ) / 64) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : (Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true)).card ≤
                    2 ^ a := countTrue_le a _
                exact_mod_cast hle
        exact add_le_add h1 h2
      have hdiv := div_le_div_of_nonneg_right hub (le_of_lt h2a_pos)
      have hsimp : ((GoodR₁.card : ℚ) + (2 ^ a : ℚ) * ((1 : ℚ) / 64)) / (2 ^ a : ℚ) =
          (GoodR₁.card : ℚ) / (2 ^ a : ℚ) + (1 : ℚ) / 64 := by
        have hne : (2 ^ a : ℚ) ≠ 0 := ne_of_gt h2a_pos
        field_simp [hne]
      rw [hsimp] at hdiv
      have hbad_prob : (GoodR₁.card : ℚ) / (2 ^ a : ℚ) ≤ (1 : ℚ) / 4 := hno₁
      linarith
  · exact probOp_mono (fun _ => class_subset_probOp h𝒞)

/-- **Idempotence of `∀ᴿ` (`∀ᴿ · ∀ᴿ · 𝒞 = ∀ᴿ · 𝒞`).** -/
theorem zf87_corp_idempotent {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    CoRandomOp (CoRandomOp 𝒞) = CoRandomOp 𝒞 := by
  funext L
  apply propext
  constructor
  · rintro ⟨R₁, m₁, hR₁, hspec₁⟩
    obtain ⟨R₂, m₂, hR₂, hspec₂⟩ := zf87_corp_amplification h𝒞 hR₁ (PolyBound.const 1)
    let totB : PolyBound := combCoinBound m₁ m₂
    let Rcomb : Lang := fun z => R₂ ((combCoinProg m₁ m₂).eval z)
    have hRcomb : 𝒞 Rcomb := h𝒞.precomp (combCoinProg m₁ m₂) hR₂
    let xP2 : WordProg := .fst (.fst .input)
    let rP2 : WordProg := .snd (.fst .input)
    let jP2 : WordProg := .snd .input
    let step2 : WordProg := .pair xP2 (.blockSlice rP2 jP2 totB xP2)
    have hAll2 := h𝒞.allLoop (PolyBound.const 1) (.fst .input) (h𝒞.precomp step2 hRcomb)
    refine ⟨_, totB.scale 2, hAll2, fun x => ?_⟩
    set a := m₁.eval x.length
    have ht2 : (PolyBound.const 1).eval x.length = 2 := by simp [PolyBound.eval, PolyBound.const]
    have h2fold :
        probTrue ((totB.scale 2).eval x.length) (fun r =>
          (List.finRange ((PolyBound.const 1).eval ((WordProg.fst .input).eval (pairWord x (vecToWord r))).length)).all
            (fun j => Rcomb (step2.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)))) = true) =
        (probTrue (totB.eval x.length) (fun r => Rcomb (pairWord x (vecToWord r)) = true)) ^ 2 := by
      rw [probTrue_word_cast (PolyBound.scale_eval 2 totB (by decide) x.length)
        (fun w => (List.finRange ((PolyBound.const 1).eval ((WordProg.fst .input).eval (pairWord x w)).length)).all
          (fun j => Rcomb (step2.eval (pairWord (pairWord x w) (unary j.1)))) = true)]
      rw [← probTrue_all_blocks (k := 2)]
      refine probTrue_congr fun r => ?_
      have hlen2 : (PolyBound.const 1).eval
          ((WordProg.fst .input).eval (pairWord x (vecToWord r))).length = 2 := by
        simp [WordProg.eval, ht2]
      rw [hlen2]
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      refine forall_congr' fun j => ?_
      have hst : step2.eval (pairWord (pairWord x (vecToWord r)) (unary j.1)) =
          pairWord x (sliceWord (vecToWord r) (j.1 * totB.eval x.length) (totB.eval x.length)) := by
        simp [step2, xP2, rP2, jP2, WordProg.eval]
      rw [hst, sliceWord_unflattenVec r j]
    rw [h2fold]
    let innerProb : BinVec a → ℚ := fun r₁ =>
      probTrue (m₂.eval (pairWord x (vecToWord r₁)).length)
        (fun r₂ => R₂ (pairWord (pairWord x (vecToWord r₁)) (vecToWord r₂)) = true)
    have havg : probTrue (totB.eval x.length) (fun r => Rcomb (pairWord x (vecToWord r)) = true) =
        (∑ r₁ : BinVec a, innerProb r₁) / (2 ^ a : ℚ) :=
      probTrue_combCoinProg m₁ m₂ R₂ x
    have herr : ∀ r₁ : BinVec a,
        (1 : ℚ) / (2 ^ ((PolyBound.const 1).eval (pairWord x (vecToWord r₁)).length) : ℚ) =
          (1 : ℚ) / 4 := by
      intro r₁
      have h2 : (PolyBound.const 1).eval (pairWord x (vecToWord r₁)).length = 2 := by
        simp [PolyBound.eval, PolyBound.const]
      rw [h2]; norm_num
    have h2a_pos : (0 : ℚ) < (2 ^ a : ℚ) := by positivity
    constructor
    · intro hLx
      have hall₁ := (probTrue_eq_one_iff _ _).mp ((hspec₁ x).1 hLx)
      have h1 : probTrue (totB.eval x.length) (fun r => Rcomb (pairWord x (vecToWord r)) = true) = 1 := by
        rw [havg]
        have hall₂ : ∀ r₁ : BinVec a, innerProb r₁ = 1 := fun r₁ =>
          (hspec₂ (pairWord x (vecToWord r₁))).1 (hall₁ r₁)
        simp_rw [hall₂]
        simp [ne_of_gt h2a_pos]
      rw [h1, one_pow]
    · intro hLx
      have hno₁ := (hspec₁ x).2 hLx
      let GoodR₁ : Finset (BinVec a) :=
        Finset.univ.filter (fun r₁ => R₁ (pairWord x (vecToWord r₁)) = true)
      have hsingle_le : probTrue (totB.eval x.length) (fun r => Rcomb (pairWord x (vecToWord r)) = true) ≤
          (5 : ℚ) / 8 := by
        rw [havg]
        have hub : (∑ r₁ : BinVec a, innerProb r₁) ≤
            (GoodR₁.card : ℚ) + ((2 ^ a : ℚ) - (GoodR₁.card : ℚ)) * ((1 : ℚ) / 4) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun r₁ : BinVec a => R₁ (pairWord x (vecToWord r₁)) = true) innerProb]
          have h1 : (∑ r₁ ∈ GoodR₁, innerProb r₁) ≤ (GoodR₁.card : ℚ) := by
            calc (∑ r₁ ∈ GoodR₁, innerProb r₁)
                ≤ ∑ _r₁ ∈ GoodR₁, (1 : ℚ) := Finset.sum_le_sum fun r₁ _ => probTrue_le_one _ _
              _ = (GoodR₁.card : ℚ) := by simp
          have h2 : (∑ r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
              innerProb r₁) ≤ ((2 ^ a : ℚ) - (GoodR₁.card : ℚ)) * ((1 : ℚ) / 4) := by
            have htot := countTrue_add_not a (fun r₁ => R₁ (pairWord x (vecToWord r₁)) = true)
            have htotQ : (GoodR₁.card : ℚ) +
                ((Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true)).card : ℚ) =
                (2 ^ a : ℚ) := by exact_mod_cast htot
            calc (∑ r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
                  innerProb r₁)
                ≤ ∑ _r₁ ∈ Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true),
                  ((1 : ℚ) / 4) := by
                  refine Finset.sum_le_sum fun r₁ hr₁ => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁
                  have hfalse : R₁ (pairWord x (vecToWord r₁)) = false := by
                    cases h : R₁ (pairWord x (vecToWord r₁)) <;> simp_all
                  have h2 := (hspec₂ (pairWord x (vecToWord r₁))).2 hfalse
                  rw [herr r₁] at h2
                  exact h2
              _ = ((Finset.univ.filter (fun r₁ : BinVec a => ¬ R₁ (pairWord x (vecToWord r₁)) = true)).card : ℚ) *
                  ((1 : ℚ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((2 ^ a : ℚ) - (GoodR₁.card : ℚ)) * ((1 : ℚ) / 4) := by linarith
          exact add_le_add h1 h2
        have hdiv := div_le_div_of_nonneg_right hub (le_of_lt h2a_pos)
        have hbad : (GoodR₁.card : ℚ) / (2 ^ a : ℚ) ≤ (1 : ℚ) / 2 := hno₁
        have hne : (2 ^ a : ℚ) ≠ 0 := ne_of_gt h2a_pos
        have hsimp : ((GoodR₁.card : ℚ) + ((2 ^ a : ℚ) - (GoodR₁.card : ℚ)) * ((1 : ℚ) / 4)) / (2 ^ a : ℚ) =
            (3 : ℚ) / 4 * ((GoodR₁.card : ℚ) / (2 ^ a : ℚ)) + (1 : ℚ) / 4 := by
          field_simp [hne]; ring
        rw [hsimp] at hdiv
        linarith
      have hsq : (probTrue (totB.eval x.length) (fun r => Rcomb (pairWord x (vecToWord r)) = true)) ^ 2 ≤
          ((5 : ℚ) / 8) ^ 2 :=
        pow_le_pow_left₀ (probTrue_nonneg _ _) hsingle_le 2
      linarith [show ((5 : ℚ) / 8) ^ 2 ≤ (1 : ℚ) / 2 by norm_num]
  · exact coRandomOp_mono (fun _ => class_subset_coRandomOp h𝒞)

/-- **Idempotence of `∃ᴿ` (`∃ᴿ · ∃ᴿ · 𝒞 = ∃ᴿ · 𝒞`).** -/
theorem zf87_rp_idempotent {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    OneSidedProbOp (OneSidedProbOp 𝒞) = OneSidedProbOp 𝒞 := by
  have h := zf87_corp_idempotent (polyClosed_complClass h𝒞)
  have h2 := congrArg ComplClass h
  rw [complClass_coRandomOp, complClass_coRandomOp, complClass_involutive] at h2
  exact h2

/-- **One-Sided Inclusion into Two-Sided (`∃ᴿ · 𝒞 ⊆ ∃⁺ · 𝒞` and `∀ᴿ · 𝒞 ⊆ ∃⁺ · 𝒞`):**
Amplifying one-sided error from `1/2` to `1/4` (`q = const 1`, `eval = 2`) places both
`∃ᴿ · 𝒞` and `∀ᴿ · 𝒞` inside `∃⁺ · 𝒞`. -/
theorem zf87_corp_subset_bp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : CoRandomOp 𝒞 L) : ProbOp 𝒞 L := by
  obtain ⟨R', m', hR', hspec⟩ := zf87_corp_amplification h𝒞 hL (PolyBound.const 1)
  refine ⟨R', m', hR', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := (hspec x).1 hx
    linarith
  · have h2 := (hspec x).2 hx
    have hev : (PolyBound.const 1).eval x.length = 2 := by simp [PolyBound.eval, PolyBound.const]
    rw [hev] at h2
    linarith [show (1 : ℚ) / (2 ^ 2 : ℚ) = (1 : ℚ) / 4 by norm_num]

/-- One-sided inclusion `∃ᴿ · 𝒞 ⊆ ∃⁺ · 𝒞`. -/
theorem zf87_rp_subset_bp {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : OneSidedProbOp 𝒞 L) : ProbOp 𝒞 L := by
  obtain ⟨R', m', hR', hspec⟩ := zf87_rp_amplification h𝒞 hL (PolyBound.const 1)
  refine ⟨R', m', hR', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := (hspec x).1 hx
    have hev : (PolyBound.const 1).eval x.length = 2 := by simp [PolyBound.eval, PolyBound.const]
    rw [hev] at h1
    linarith [show (1 : ℚ) / (2 ^ 2 : ℚ) = (1 : ℚ) / 4 by norm_num]
  · have h2 := (hspec x).2 hx
    linarith

/-- **Zachos–Fürer Operator Algebra Identities (`zf87_operator_identities`):**
Bundles all core operator-calculus identities for any `PolyClosed` class `𝒞` together with the
exact complexity-class identifications over `ClassP`. -/
theorem zf87_operator_identities {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    -- (1) Idempotence of probabilistic and deterministic quantifiers:
    ProbOp (ProbOp 𝒞) = ProbOp 𝒞 ∧
    OneSidedProbOp (OneSidedProbOp 𝒞) = OneSidedProbOp 𝒞 ∧
    CoRandomOp (CoRandomOp 𝒞) = CoRandomOp 𝒞 ∧
    ExistsOp (ExistsOp 𝒞) = ExistsOp 𝒞 ∧
    ForallOp (ForallOp 𝒞) = ForallOp 𝒞 ∧
    -- (2) Self-duality of `∃⁺` and De Morgan dualities of `∃`/`∀` and `∃ᴿ`/`∀ᴿ`:
    ComplClass (ProbOp 𝒞) = ProbOp (ComplClass 𝒞) ∧
    ComplClass (ExistsOp 𝒞) = ForallOp (ComplClass 𝒞) ∧
    ComplClass (OneSidedProbOp 𝒞) = CoRandomOp (ComplClass 𝒞) ∧
    -- (3) Standard complexity-class identifications over `P`:
    (ExistsOp ClassP = ClassNP ∧
      ProbOp ClassP = ClassBPP ∧
      ProbOp ClassNP = ClassAM ∧
      ExistsOp (ProbOp ClassP) = ClassMA) :=
  ⟨zf87_bp_idempotent h𝒞,
   zf87_rp_idempotent h𝒞,
   zf87_corp_idempotent h𝒞,
   zf87_exists_idempotent h𝒞,
   zf87_forall_idempotent h𝒞,
   complClass_probOp 𝒞,
   complClass_existsOp 𝒞,
   complClass_oneSidedProbOp 𝒞,
   ⟨rfl, rfl, rfl, rfl⟩⟩

end PNP.ZF87
