/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beigel–Gill–Hertrampf (1990/1992) Core: Counting-Class Operators & Witness-Polynomial Combinators

This module lays the concrete computational foundation for formalizing Richard Beigel, John Gill,
and Ulrich Hertrampf, *"Counting classes: thresholds, parity, mods, and fewness"*,
*Theoretical Computer Science* **103**(1):3–23, Aug 1992 (`doi:10.1016/0304-3975(92)90084-s`;
preliminary version in *7th STACS '90*, LNCS 415, pp. 49–57, 1990,
`doi:10.1007/3-540-52282-4_31`).

## Contents

1. **Section 1 (Words, Binary Codecs, Pairing, and `PolyBound`):**
   Self-delimiting bit-doubling pairing (`pairWord` / `fstWord` / `sndWord`), fixed-width little-
   endian binary encoding (`natToBits` / `bitsToNat`), and strictly positive monotone polynomial
   bounds `PolyBound` (`c * (n + 1)^k + d`, `0 < d`) closed under `const`, `succ`, `add`, `mul`,
   `scale`, `linear`, and `comp`.
2. **Section 2 (Concrete Clocked Deterministic Word Programs):**
   Finite syntactic ASTs `PolyTransducer` (poly-time word transformers with proved output-length
   bounds), `PolyQueryGen` (poly-time query-list generators with proved cardinality and query-length
   bounds), and `DWordProg` (poly-time deterministic Boolean deciders with explicit step bounds).
3. **Section 3 (Newton Forward-Difference & Binomial-Basis Inversion Engine):**
   Exact integer forward differences `fwdDiff` and modular forward differences `fwdDiffMod`,
   proving `newton_binomial_inversion_int` (`∑_{j ≤ B} Δ^j f(0) · C(a, j) = f(a)` for all
   `0 ≤ a ≤ B`), `fwdDiff_abs_le` (`|Δ^j f(i)| ≤ 2^j`), and `newton_binomial_inversion_mod`.
4. **Section 4 (Concrete Nondeterministic Branching Programs `NWordProg` & Combinators):**
   A finite syntactic AST `NWordProg` with exact accepting-path counter `accCount`, polynomial
   witness-bit bound `witBound`, polynomial per-path time bound `timeBound`, and the unconditional
   tree-capacity bound `accCount_le_two_pow_witBound` (`accCount M x ≤ 2 ^ (M.witBound.eval |x|)`),
   plus executable witness-polynomial AST combinators `compConstProg`, `compAddProg`, `compMulProg`,
   `compPowProg`, `compBinomProg`, `fermatPowProg`, `compNegatePathsProg`, and `majorityPadProg`.
5. **Section 5 (Adaptive Oracle Machines, Reductions, and Counting Complexity Classes):**
   Clocked adaptive polynomial-time oracle programs `PolyOracleProg` (`InPOracle`), polynomial-time
   reductions (`≤_m^p`, `≤_c^p`, `≤_d^p`, `≤_{tt}^p`), parallel modular oracle classes
   (`InModPOracle`, `InParityPOracle`), and the concrete counting classes `InP`, `InNP`, `InCoNP`,
   `InUP`, `InFewP`, `InFew`, `InParityP` (`⊕P`), `InModKP k` (`Mod_k P`), `InCeqP` (`C_=P`),
   `InCoCeqP` (`co-C_=P`), and `InPP` (`PP`), together with exact gap/threshold characterizations
   and baseline containments.
-/

namespace PNP.BGH90

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Words, Binary Codecs, Pairing, and `PolyBound` -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- Fixed-length binary vector of `m` bits. -/
abbrev BinVec (m : ℕ) := Fin m → Bool

/-- A language is a Boolean decision predicate on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class is a predicate on languages. -/
abbrev LangClass := Lang → Prop

/-- Strictly positive monotone polynomial bound `c * (n + 1)^k + d` with `0 < d`. -/
structure PolyBound where
  -- Leading multiplicative coefficient `c`.
  c : ℕ
  -- Polynomial degree `k`.
  k : ℕ
  -- Additive constant `d` (strictly positive).
  d : ℕ
  -- Positivity witness ensuring `eval n ≥ 1` for all `n`.
  hd : 0 < d := by decide
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ :=
  p.c * (n + 1) ^ p.k + p.d

/-- `PolyBound.eval` is always strictly positive. -/
theorem PolyBound.eval_pos (p : PolyBound) (n : ℕ) : 0 < p.eval n := by
  have := p.hd
  unfold PolyBound.eval
  omega

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  have h1 : (a + 1) ^ p.k ≤ (b + 1) ^ p.k := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.k
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.c h1) p.d

/-- Exact constant polynomial bound returning `m` (for `0 < m`). -/
def PolyBound.const (m : ℕ) (hm : 0 < m := by omega) : PolyBound where
  c := 0
  k := 0
  d := m
  hd := hm

/-- `(PolyBound.const m hm).eval n = m`. -/
@[simp] theorem PolyBound.const_eval (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (PolyBound.const m hm).eval n = m := by
  simp [PolyBound.eval, PolyBound.const]

/-- Exact `+ 1` successor of a `PolyBound`. -/
def PolyBound.succ (p : PolyBound) : PolyBound where
  c := p.c
  k := p.k
  d := p.d + 1
  hd := Nat.succ_pos p.d

/-- `(p.succ).eval n = p.eval n + 1`. -/
@[simp] theorem PolyBound.succ_eval (p : PolyBound) (n : ℕ) :
    p.succ.eval n = p.eval n + 1 := by
  simp [PolyBound.eval, PolyBound.succ, Nat.add_assoc]

/-- Exact additive shift by a constant `m`. -/
def PolyBound.addConst (p : PolyBound) (m : ℕ) : PolyBound where
  c := p.c
  k := p.k
  d := p.d + m
  hd := Nat.add_pos_left p.hd m

/-- `(p.addConst m).eval n = p.eval n + m`. -/
@[simp] theorem PolyBound.addConst_eval (p : PolyBound) (m n : ℕ) :
    (p.addConst m).eval n = p.eval n + m := by
  simp [PolyBound.eval, PolyBound.addConst, Nat.add_assoc]

/-- Pointwise sum dominating `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound where
  c := p.c + q.c
  k := max p.k q.k
  d := p.d + q.d
  hd := Nat.add_pos_left p.hd q.d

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

/-- `p.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_left (p q : PolyBound) (n : ℕ) : p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (p.le_add_eval q n)

/-- `q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_right (p q : PolyBound) (n : ℕ) : q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (p.le_add_eval q n)

/-- Exact scalar multiple `a * p.eval n` (for `0 < a`). -/
def PolyBound.scale (a : ℕ) (p : PolyBound) (ha : 0 < a := by decide) : PolyBound where
  c := a * p.c
  k := p.k
  d := a * p.d
  hd := Nat.mul_pos ha p.hd

/-- `(p.scale a ha).eval n = a * p.eval n`. -/
@[simp] theorem PolyBound.scale_eval (a : ℕ) (p : PolyBound) (ha : 0 < a) (n : ℕ) :
    (p.scale a ha).eval n = a * p.eval n := by
  unfold PolyBound.eval PolyBound.scale; ring

/-- Product dominating `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound where
  c := (p.c + p.d) * (q.c + q.d)
  k := p.k + q.k
  d := p.d * q.d
  hd := Nat.mul_pos p.hd q.hd

/-- `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
theorem PolyBound.le_mul_eval (p q : PolyBound) (n : ℕ) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  dsimp only
  have hp1 : 1 ≤ (n + 1) ^ p.k := Nat.one_le_pow p.k (n + 1) (Nat.succ_pos n)
  have hq1 : 1 ≤ (n + 1) ^ q.k := Nat.one_le_pow q.k (n + 1) (Nat.succ_pos n)
  have hpe : p.c * (n + 1) ^ p.k + p.d ≤ (p.c + p.d) * (n + 1) ^ p.k := by
    have h1 : p.d ≤ p.d * (n + 1) ^ p.k := Nat.le_mul_of_pos_right p.d hp1
    have h2 : (p.c + p.d) * (n + 1) ^ p.k =
        p.c * (n + 1) ^ p.k + p.d * (n + 1) ^ p.k := Nat.add_mul ..
    omega
  have hqe : q.c * (n + 1) ^ q.k + q.d ≤ (q.c + q.d) * (n + 1) ^ q.k := by
    have h1 : q.d ≤ q.d * (n + 1) ^ q.k := Nat.le_mul_of_pos_right q.d hq1
    have h2 : (q.c + q.d) * (n + 1) ^ q.k =
        q.c * (n + 1) ^ q.k + q.d * (n + 1) ^ q.k := Nat.add_mul ..
    omega
  calc (p.c * (n + 1) ^ p.k + p.d) * (q.c * (n + 1) ^ q.k + q.d)
      ≤ ((p.c + p.d) * (n + 1) ^ p.k) * ((q.c + q.d) * (n + 1) ^ q.k) :=
        Nat.mul_le_mul hpe hqe
    _ = (p.c + p.d) * (q.c + q.d) * (n + 1) ^ (p.k + q.k) := by rw [pow_add]; ring
    _ ≤ (p.c + p.d) * (q.c + q.d) * (n + 1) ^ (p.k + q.k) + p.d * q.d := Nat.le_add_right ..

/-- Linear polynomial bound dominating `a * n + b`. -/
def PolyBound.linear (a b : ℕ) : PolyBound where
  c := a
  k := 1
  d := b + 1
  hd := Nat.succ_pos b

/-- `a * n + b ≤ (PolyBound.linear a b).eval n`. -/
theorem PolyBound.le_linear_eval (a b n : ℕ) : a * n + b ≤ (PolyBound.linear a b).eval n := by
  unfold PolyBound.eval PolyBound.linear
  dsimp only
  have h : a * (n + 1) ^ 1 = a * n + a := by ring
  omega

/-- Composition bound dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound where
  c := p.c * (q.c + q.d + 1) ^ p.k
  k := p.k * q.k
  d := p.d
  hd := p.hd

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp_eval (p q : PolyBound) (n : ℕ) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have hq1 : 1 ≤ (n + 1) ^ q.k := Nat.one_le_pow q.k (n + 1) (Nat.succ_pos n)
  have hstep : q.c * (n + 1) ^ q.k + q.d + 1 ≤ (q.c + q.d + 1) * (n + 1) ^ q.k := by
    have h1 : q.d + 1 ≤ (q.d + 1) * (n + 1) ^ q.k := Nat.le_mul_of_pos_right (q.d + 1) hq1
    have hmul : (q.c + q.d + 1) * (n + 1) ^ q.k =
        q.c * (n + 1) ^ q.k + (q.d + 1) * (n + 1) ^ q.k := by ring
    omega
  have hpow : (q.c * (n + 1) ^ q.k + q.d + 1) ^ p.k ≤
      ((q.c + q.d + 1) * (n + 1) ^ q.k) ^ p.k := Nat.pow_le_pow_left hstep p.k
  have hrew : ((q.c + q.d + 1) * (n + 1) ^ q.k) ^ p.k =
      (q.c + q.d + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm q.k p.k]
  have h1 : p.c * (q.c * (n + 1) ^ q.k + q.d + 1) ^ p.k ≤
      p.c * (q.c + q.d + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by
    calc p.c * (q.c * (n + 1) ^ q.k + q.d + 1) ^ p.k
        ≤ p.c * ((q.c + q.d + 1) ^ p.k * (n + 1) ^ (p.k * q.k)) := by
          rw [← hrew]; exact Nat.mul_le_mul_left p.c hpow
      _ = p.c * (q.c + q.d + 1) ^ p.k * (n + 1) ^ (p.k * q.k) := by ring
  omega

/-- Self-delimiting bit-doubling pairing of two words: each bit `b` of `u` is encoded as
`[true, b]`, terminated by `[false]`, followed by `v`. -/
def pairWord (u v : Word) : Word :=
  u.flatMap (fun b => [true, b]) ++ (false :: v)

/-- First projection inverse of `pairWord`. -/
def fstWord : Word → Word
  | true :: b :: rest => b :: fstWord rest
  | _ => []

/-- Second projection inverse of `pairWord`. -/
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

/-- `fstWord w` never exceeds `w` in length. -/
theorem fstWord_length_le : ∀ w : Word, (fstWord w).length ≤ w.length
  | [] => by simp [fstWord]
  | [a] => by cases a <;> simp [fstWord]
  | true :: b :: rest => by
    have := fstWord_length_le rest
    simp only [fstWord, List.length_cons]
    omega
  | false :: _ :: _ => by simp [fstWord]

/-- `sndWord w` never exceeds `w` in length. -/
theorem sndWord_length_le : ∀ w : Word, (sndWord w).length ≤ w.length
  | [] => by simp [sndWord]
  | [a] => by cases a <;> simp [sndWord]
  | true :: _ :: rest => by
    have := sndWord_length_le rest
    simp only [sndWord, List.length_cons]
    omega
  | false :: b :: rest => by simp [sndWord]

/-- Little-endian binary encoding of `n` in exactly `k` bits. -/
def natToBits : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, n => (decide (n % 2 = 1)) :: natToBits k (n / 2)

/-- Little-endian binary decoding of a `Word` into `ℕ`. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits k n` has exact length `k`. -/
@[simp] theorem natToBits_length (k n : ℕ) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Decoding `natToBits k n` yields `n % 2 ^ k`. -/
theorem bitsToNat_natToBits (k n : ℕ) : bitsToNat (natToBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToBits, bitsToNat, ih]
    have hmod : n % 2 ^ (k + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
      rw [pow_succ, Nat.mul_comm, Nat.mod_mul]
    rw [hmod]
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h]

/-- Exact round-trip decoding when `n < 2 ^ k`. -/
theorem bitsToNat_natToBits_of_lt {k n : ℕ} (h : n < 2 ^ k) :
    bitsToNat (natToBits k n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- Tagging a word `x` with a fixed natural-number index `i` (encoded in `w` bits) via `pairWord`. -/
def tagWord (w i : ℕ) (x : Word) : Word :=
  pairWord (natToBits w i) x

/-- Exact length of `tagWord w i x`. -/
theorem tagWord_length (w i : ℕ) (x : Word) : (tagWord w i x).length = 2 * w + 1 + x.length := by
  simp [tagWord, pairWord_length]

/-! ## Section 2: Concrete Clocked Deterministic Word Programs -/

/-- Concrete syntactic AST for deterministic polynomial-time word-to-word transducers. -/
inductive PolyTransducer where
  -- Identity transducer `x ↦ x`.
  | id : PolyTransducer
  -- Constant output word `x ↦ u`.
  | const (u : Word) : PolyTransducer
  -- First projection `x ↦ fstWord x`.
  | fst : PolyTransducer
  -- Second projection `x ↦ sndWord x`.
  | snd : PolyTransducer
  -- Self-delimiting pair `x ↦ pairWord (f.eval x) (g.eval x)`.
  | pair (f g : PolyTransducer) : PolyTransducer
  -- Word concatenation `x ↦ f.eval x ++ g.eval x`.
  | append (f g : PolyTransducer) : PolyTransducer
  -- Sequential composition `x ↦ g.eval (f.eval x)`.
  | comp (f g : PolyTransducer) : PolyTransducer
  -- Fixed-width tagging `x ↦ tagWord w i (f.eval x)`.
  | tag (w i : ℕ) (f : PolyTransducer) : PolyTransducer
  -- Initial binary-search interval `pairWord (natToBits (m(|x|)+1) 0) (natToBits (m(|x|)+1) (2^(m(|x|))))`.
  | binSearchInit (m : PolyBound) : PolyTransducer
  -- Binary-search midpoint query: on `pairWord x (pairWord lo hi)` emits `pairWord x (mid lo hi)`.
  | binSearchQuery : PolyTransducer
  -- Binary-search interval update: on `pairWord (pairWord x (pairWord lo hi)) [ans]` updates `[lo, hi]`.
  | binSearchStep : PolyTransducer
  -- Query-loop state initializer: outputs `pairWord (natToBits 1 0) []` (index 0, empty answer log).
  | ttInit : PolyTransducer
  -- Tagged-disjunction loop initializer: `pairWord (natToBits w 0) [false]`.
  | tagDisjInit (w : ℕ) : PolyTransducer
  -- Tagged-disjunction query: on `pairWord x (pairWord idx acc)` emits `tagWord w (bitsToNat idx) x`.
  | tagDisjQuery (w : ℕ) : PolyTransducer
  -- Tagged-disjunction step: increments `idx` (in `w` bits) and ORs oracle answer into `acc`.
  | tagDisjStep (w : ℕ) : PolyTransducer
  deriving DecidableEq, Repr

/-- Midpoint `(lo + hi + 1) / 2` encoded in `lo.length` little-endian bits. -/
def midWord (lo hi : Word) : Word :=
  natToBits lo.length ((bitsToNat lo + bitsToNat hi + 1) / 2)

/-- Predecessor `w - 1` encoded in `w.length` little-endian bits. -/
def decWord (w : Word) : Word :=
  natToBits w.length (bitsToNat w - 1)

/-- Evaluates a `PolyTransducer` on an input word `x`. -/
def PolyTransducer.eval : PolyTransducer → Word → Word
  | .id, x => x
  | .const u, _ => u
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .pair f g, x => pairWord (f.eval x) (g.eval x)
  | .append f g, x => f.eval x ++ g.eval x
  | .comp f g, x => g.eval (f.eval x)
  | .tag w i f, x => tagWord w i (f.eval x)
  | .binSearchInit m, x =>
    let b := m.eval x.length
    pairWord (natToBits (b + 1) 0) (natToBits (b + 1) (2 ^ b))
  | .binSearchQuery, x =>
    let inp := fstWord x
    let st := sndWord x
    pairWord inp (midWord (fstWord st) (sndWord st))
  | .binSearchStep, x =>
    let xs := fstWord x
    let ans := (sndWord x).headD false
    let st := sndWord xs
    let lo := fstWord st
    let hi := sndWord st
    let mid := midWord lo hi
    if ans then pairWord mid hi else pairWord lo (decWord mid)
  | .ttInit, _ => []
  | .tagDisjInit w, _ => pairWord (natToBits w 0) [false]
  | .tagDisjQuery w, x =>
    let inp := fstWord x
    let idx := fstWord (sndWord x)
    tagWord w (bitsToNat idx) inp
  | .tagDisjStep w, x =>
    let xs := fstWord x
    let ans := (sndWord x).headD false
    let st := sndWord xs
    let idx := bitsToNat (fstWord st)
    let acc := (sndWord st).headD false
    pairWord (natToBits w (idx + 1)) [acc || ans]

/-- Explicit polynomial output-length bound computed structurally from `PolyTransducer`. -/
def PolyTransducer.outBound : PolyTransducer → PolyBound
  | .id => PolyBound.linear 1 0
  | .const u => PolyBound.const (u.length + 1)
  | .fst => PolyBound.linear 1 0
  | .snd => PolyBound.linear 1 0
  | .pair f g => ((f.outBound.scale 2).add g.outBound).succ
  | .append f g => f.outBound.add g.outBound
  | .comp f g => g.outBound.comp f.outBound
  | .tag w _ f => (f.outBound.addConst (2 * w + 1))
  | .binSearchInit m => (m.succ.scale 3).succ
  | .binSearchQuery => PolyBound.linear 3 2
  | .binSearchStep => PolyBound.linear 3 2
  | .ttInit => PolyBound.const 1
  | .tagDisjInit w => PolyBound.const (2 * w + 3)
  | .tagDisjQuery w => PolyBound.linear 1 (2 * w + 2)
  | .tagDisjStep w => PolyBound.const (2 * w + 3)

/-- Every `PolyTransducer` respects its polynomial output-length bound `outBound`. -/
theorem PolyTransducer.eval_length_le (f : PolyTransducer) (x : Word) :
    (f.eval x).length ≤ f.outBound.eval x.length := by
  induction f generalizing x with
  | id =>
    simpa [PolyTransducer.eval, PolyTransducer.outBound] using
      PolyBound.le_linear_eval 1 0 x.length
  | const u =>
    simp [PolyTransducer.eval, PolyTransducer.outBound]
  | fst =>
    exact Nat.le_trans (fstWord_length_le x) (by
      simpa [PolyTransducer.outBound] using PolyBound.le_linear_eval 1 0 x.length)
  | snd =>
    exact Nat.le_trans (sndWord_length_le x) (by
      simpa [PolyTransducer.outBound] using PolyBound.le_linear_eval 1 0 x.length)
  | pair f g ihf ihg =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, pairWord_length, PolyBound.succ_eval]
    have h1 := ihf x
    have h2 := ihg x
    have hadd := (f.outBound.scale 2).le_add_eval g.outBound x.length
    simp only [PolyBound.scale_eval] at hadd
    omega
  | append f g ihf ihg =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, List.length_append]
    exact Nat.le_trans (Nat.add_le_add (ihf x) (ihg x)) (f.outBound.le_add_eval g.outBound x.length)
  | comp f g ihf ihg =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound]
    exact Nat.le_trans (ihg (f.eval x))
      (Nat.le_trans (g.outBound.eval_mono (ihf x)) (g.outBound.le_comp_eval f.outBound x.length))
  | tag w i f ihf =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, tagWord_length, PolyBound.addConst_eval]
    have := ihf x
    omega
  | binSearchInit m =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, pairWord_length, natToBits_length,
      PolyBound.succ_eval, PolyBound.scale_eval]
    omega
  | binSearchQuery =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, pairWord_length, midWord,
      natToBits_length]
    have h1 := fstWord_length_le x
    have h2 := Nat.le_trans (fstWord_length_le (sndWord x)) (sndWord_length_le x)
    have hlin := PolyBound.le_linear_eval 3 2 x.length
    omega
  | binSearchStep =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound]
    have hst : (sndWord (fstWord x)).length ≤ x.length :=
      Nat.le_trans (sndWord_length_le _) (fstWord_length_le x)
    have hlo : (fstWord (sndWord (fstWord x))).length ≤ x.length :=
      Nat.le_trans (fstWord_length_le _) hst
    have hhi : (sndWord (sndWord (fstWord x))).length ≤ x.length :=
      Nat.le_trans (sndWord_length_le _) hst
    have hlin := PolyBound.le_linear_eval 3 2 x.length
    split_ifs <;> simp only [pairWord_length, midWord, decWord, natToBits_length] <;> omega
  | ttInit =>
    simp [PolyTransducer.eval, PolyTransducer.outBound]
  | tagDisjInit w =>
    simp [PolyTransducer.eval, PolyTransducer.outBound, pairWord_length]
  | tagDisjQuery w =>
    simp only [PolyTransducer.eval, PolyTransducer.outBound, tagWord_length]
    have h1 := fstWord_length_le x
    have hlin := PolyBound.le_linear_eval 1 (2 * w + 2) x.length
    omega
  | tagDisjStep w =>
    simp [PolyTransducer.eval, PolyTransducer.outBound, pairWord_length]

/-- Concrete syntactic AST for polynomial-time query-list generators. -/
inductive PolyQueryGen where
  -- Empty query list `x ↦ []`.
  | nil : PolyQueryGen
  -- Prepend a single transducer query `x ↦ f.eval x :: Q.eval x`.
  | cons (f : PolyTransducer) (Q : PolyQueryGen) : PolyQueryGen
  -- Concatenate two query lists `x ↦ Q₁.eval x ++ Q₂.eval x`.
  | append (Q₁ Q₂ : PolyQueryGen) : PolyQueryGen
  -- Map a transducer over every generated query.
  | map (f : PolyTransducer) (Q : PolyQueryGen) : PolyQueryGen
  -- Pre-compose the input with a transducer.
  | precomp (f : PolyTransducer) (Q : PolyQueryGen) : PolyQueryGen
  deriving DecidableEq, Repr

/-- Evaluates a `PolyQueryGen` on input `x`. -/
def PolyQueryGen.eval : PolyQueryGen → Word → List Word
  | .nil, _ => []
  | .cons f Q, x => f.eval x :: Q.eval x
  | .append Q₁ Q₂, x => Q₁.eval x ++ Q₂.eval x
  | .map f Q, x => (Q.eval x).map f.eval
  | .precomp f Q, x => Q.eval (f.eval x)

/-- Polynomial upper bound on the number of queries emitted by `Q`. -/
def PolyQueryGen.countBound : PolyQueryGen → PolyBound
  | .nil => PolyBound.const 1
  | .cons _ Q => Q.countBound.succ
  | .append Q₁ Q₂ => Q₁.countBound.add Q₂.countBound
  | .map _ Q => Q.countBound
  | .precomp f Q => Q.countBound.comp f.outBound

/-- Polynomial upper bound on the length of every query emitted by `Q`. -/
def PolyQueryGen.lenBound : PolyQueryGen → PolyBound
  | .nil => PolyBound.const 1
  | .cons f Q => f.outBound.add Q.lenBound
  | .append Q₁ Q₂ => Q₁.lenBound.add Q₂.lenBound
  | .map f Q => f.outBound.comp Q.lenBound
  | .precomp f Q => Q.lenBound.comp f.outBound

/-- Every `PolyQueryGen` emits at most `Q.countBound.eval x.length` queries. -/
theorem PolyQueryGen.eval_length_le (Q : PolyQueryGen) (x : Word) :
    (Q.eval x).length ≤ Q.countBound.eval x.length := by
  induction Q generalizing x with
  | nil => simp [PolyQueryGen.eval, PolyQueryGen.countBound]
  | cons f Q ih =>
    simp only [PolyQueryGen.eval, PolyQueryGen.countBound, List.length_cons, PolyBound.succ_eval]
    have := ih x; omega
  | append Q₁ Q₂ ih1 ih2 =>
    simp only [PolyQueryGen.eval, PolyQueryGen.countBound, List.length_append]
    exact Nat.le_trans (Nat.add_le_add (ih1 x) (ih2 x))
      (Q₁.countBound.le_add_eval Q₂.countBound x.length)
  | map f Q ih =>
    simp only [PolyQueryGen.eval, PolyQueryGen.countBound, List.length_map]
    exact ih x
  | precomp f Q ih =>
    simp only [PolyQueryGen.eval, PolyQueryGen.countBound]
    exact Nat.le_trans (ih (f.eval x))
      (Nat.le_trans (Q.countBound.eval_mono (f.eval_length_le x))
        (Q.countBound.le_comp_eval f.outBound x.length))

/-- Every query emitted by `Q` has length at most `Q.lenBound.eval x.length`. -/
theorem PolyQueryGen.eval_mem_length_le (Q : PolyQueryGen) (x y : Word) (hy : y ∈ Q.eval x) :
    y.length ≤ Q.lenBound.eval x.length := by
  induction Q generalizing x y with
  | nil => simp [PolyQueryGen.eval] at hy
  | cons f Q ih =>
    simp only [PolyQueryGen.eval, List.mem_cons] at hy
    simp only [PolyQueryGen.lenBound]
    rcases hy with rfl | hy
    · exact Nat.le_trans (f.eval_length_le x) (f.outBound.le_add_left Q.lenBound x.length)
    · exact Nat.le_trans (ih x y hy) (f.outBound.le_add_right Q.lenBound x.length)
  | append Q₁ Q₂ ih1 ih2 =>
    simp only [PolyQueryGen.eval, List.mem_append] at hy
    simp only [PolyQueryGen.lenBound]
    rcases hy with h1 | h2
    · exact Nat.le_trans (ih1 x y h1) (Q₁.lenBound.le_add_left Q₂.lenBound x.length)
    · exact Nat.le_trans (ih2 x y h2) (Q₁.lenBound.le_add_right Q₂.lenBound x.length)
  | map f Q ih =>
    simp only [PolyQueryGen.eval, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    simp only [PolyQueryGen.lenBound]
    exact Nat.le_trans (f.eval_length_le z)
      (Nat.le_trans (f.outBound.eval_mono (ih x z hz))
        (f.outBound.le_comp_eval Q.lenBound x.length))
  | precomp f Q ih =>
    simp only [PolyQueryGen.eval] at hy
    simp only [PolyQueryGen.lenBound]
    exact Nat.le_trans (ih (f.eval x) y hy)
      (Nat.le_trans (Q.lenBound.eval_mono (f.eval_length_le x))
        (Q.lenBound.le_comp_eval f.outBound x.length))

/-- Helper building a `PolyQueryGen` from a finite list of `PolyTransducer`s. -/
def PolyQueryGen.ofList : List PolyTransducer → PolyQueryGen
  | [] => .nil
  | f :: fs => .cons f (PolyQueryGen.ofList fs)

/-- `PolyQueryGen.ofList fs` evaluates to `fs.map (·.eval x)`. -/
@[simp] theorem PolyQueryGen.eval_ofList (fs : List PolyTransducer) (x : Word) :
    (PolyQueryGen.ofList fs).eval x = fs.map (fun f => f.eval x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [PolyQueryGen.ofList, PolyQueryGen.eval, ih]

/-- Concrete syntactic AST for deterministic polynomial-time word predicates. -/
inductive DWordProg where
  -- Constant Boolean predicate.
  | const (b : Bool) : DWordProg
  -- Reads bit `i` of input (`false` if out of bounds).
  | bitAt (i : ℕ) : DWordProg
  -- Exact equality against a fixed finite literal word `u`.
  | eqConst (u : Word) : DWordProg
  -- Logical negation.
  | not (p : DWordProg) : DWordProg
  -- Logical conjunction.
  | and (p q : DWordProg) : DWordProg
  -- Logical disjunction.
  | or (p q : DWordProg) : DWordProg
  -- Logical exclusive-or.
  | xor (p q : DWordProg) : DWordProg
  -- Pre-composition with a concrete `PolyTransducer`.
  | mapInput (f : PolyTransducer) (p : DWordProg) : DWordProg
  -- Universal evaluation over a concrete `PolyQueryGen`.
  | allQueries (Q : PolyQueryGen) (p : DWordProg) : DWordProg
  -- Existential evaluation over a concrete `PolyQueryGen`.
  | anyQueries (Q : PolyQueryGen) (p : DWordProg) : DWordProg
  -- Checks `0 < bitsToNat x` (at least one `true` bit in `x`).
  | anyBitTrue : DWordProg
  -- Checks `bitsToNat x % k ≠ 0` (used for binary-search final remainder check).
  | bitsModNeZero (k : ℕ) : DWordProg
  -- Checks `bitsToNat x < c`.
  | bitsLtConst (c : ℕ) : DWordProg
  deriving DecidableEq, Repr

/-- Evaluates a `DWordProg` on input `x`. -/
def DWordProg.eval : DWordProg → Word → Bool
  | .const b, _ => b
  | .bitAt i, x => x.getD i false
  | .eqConst u, x => decide (x = u)
  | .not p, x => !(p.eval x)
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x
  | .xor p q, x => Bool.xor (p.eval x) (q.eval x)
  | .mapInput f p, x => p.eval (f.eval x)
  | .allQueries Q p, x => (Q.eval x).all p.eval
  | .anyQueries Q p, x => (Q.eval x).any p.eval
  | .anyBitTrue, x => x.any id
  | .bitsModNeZero k, x => decide (bitsToNat x % k ≠ 0)
  | .bitsLtConst c, x => decide (bitsToNat x < c)

/-- Explicit deterministic polynomial step bound computed structurally from `DWordProg`. -/
def DWordProg.stepBound : DWordProg → PolyBound
  | .const _ => PolyBound.const 1
  | .bitAt i => PolyBound.const (i + 1)
  | .eqConst u => PolyBound.linear 1 (u.length + 1)
  | .not p => p.stepBound.succ
  | .and p q => (p.stepBound.add q.stepBound).succ
  | .or p q => (p.stepBound.add q.stepBound).succ
  | .xor p q => (p.stepBound.add q.stepBound).succ
  | .mapInput f p => f.outBound.add (p.stepBound.comp f.outBound)
  | .allQueries Q p => Q.countBound.mul (p.stepBound.comp Q.lenBound)
  | .anyQueries Q p => Q.countBound.mul (p.stepBound.comp Q.lenBound)
  | .anyBitTrue => PolyBound.linear 1 1
  | .bitsModNeZero k => PolyBound.linear (k + 2) 2
  | .bitsLtConst c => PolyBound.linear 1 (c + 1)

/-- Encodes a finite word list `words : List Word` as a concrete `DWordProg` deciding `x ∈ words`. -/
def DWordProg.memList : List Word → DWordProg
  | [] => .const false
  | w :: ws => .or (.eqConst w) (DWordProg.memList ws)

/-- `DWordProg.memList words` accepts `x` iff `x ∈ words`. -/
theorem DWordProg.eval_memList (words : List Word) (x : Word) :
    (DWordProg.memList words).eval x = true ↔ x ∈ words := by
  induction words with
  | nil => simp [DWordProg.memList, DWordProg.eval]
  | cons w ws ih =>
    simp only [DWordProg.memList, DWordProg.eval, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, ih]

/-! ## Section 3: Newton Forward-Difference & Binomial-Basis Inversion Engine -/

/-- Exact integer `j`-th forward difference of `f : ℕ → ℤ` starting at index `i`:
`Δ⁰ f(i) = f(i)` and `Δ^{j+1} f(i) = Δ^j f(i+1) - Δ^j f(i)`. -/
def fwdDiff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => f i
  | j + 1, i => fwdDiff f j (i + 1) - fwdDiff f j i

/-- Shifting the index of `fwdDiff` equals taking `fwdDiff` of the shifted function. -/
theorem fwdDiff_shift (f : ℕ → ℤ) (j i : ℕ) :
    fwdDiff f j (i + 1) = fwdDiff (fun t => f (t + 1)) j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [fwdDiff, ih]

/-- Core recurrence `Δ^j f(0) + Δ^{j+1} f(0) = Δ^j (t ↦ f(t+1))(0)`. -/
theorem fwdDiff_add_succ (f : ℕ → ℤ) (j : ℕ) :
    fwdDiff f j 0 + fwdDiff f (j + 1) 0 = fwdDiff (fun t => f (t + 1)) j 0 := by
  simp only [fwdDiff, fwdDiff_shift]
  ring

/-- **Exact Integer Newton-Binomial Inversion (`newton_binomial_inversion_exact`):**
For every `f : ℕ → ℤ` and every `a : ℕ`,
`∑ j ∈ range (a + 1), fwdDiff f j 0 * C(a, j) = f a`. -/
theorem newton_binomial_inversion_exact :
    ∀ (a : ℕ) (f : ℕ → ℤ),
      (∑ j ∈ Finset.range (a + 1), fwdDiff f j 0 * (Nat.choose a j : ℤ)) = f a
  | 0, f => by simp [fwdDiff]
  | a + 1, f => by
    have hsplit :
        (∑ j ∈ Finset.range (a + 2), fwdDiff f j 0 * (Nat.choose (a + 1) j : ℤ)) =
          fwdDiff f 0 0 * (Nat.choose (a + 1) 0 : ℤ) +
          ∑ j ∈ Finset.range (a + 1),
            fwdDiff f (j + 1) 0 * (Nat.choose (a + 1) (j + 1) : ℤ) := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit]
    have hpascal :
        (∑ j ∈ Finset.range (a + 1),
          fwdDiff f (j + 1) 0 * (Nat.choose (a + 1) (j + 1) : ℤ)) =
        (∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a j : ℤ)) +
        (∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a (j + 1) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpascal]
    have htail :
        fwdDiff f 0 0 * (Nat.choose (a + 1) 0 : ℤ) +
        (∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a (j + 1) : ℤ)) =
        ∑ j ∈ Finset.range (a + 1), fwdDiff f j 0 * (Nat.choose a j : ℤ) := by
      have htop : fwdDiff f (a + 1) 0 * (Nat.choose a (a + 1) : ℤ) = 0 := by
        simp
      rw [Finset.sum_range_succ, htop, add_zero, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one]
      ring
    have hcomb :
        fwdDiff f 0 0 * (Nat.choose (a + 1) 0 : ℤ) +
        ((∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a j : ℤ)) +
         (∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a (j + 1) : ℤ))) =
        (∑ j ∈ Finset.range (a + 1), fwdDiff f j 0 * (Nat.choose a j : ℤ)) +
        (∑ j ∈ Finset.range (a + 1), fwdDiff f (j + 1) 0 * (Nat.choose a j : ℤ)) := by
      linarith [htail]
    rw [hcomb, ← Finset.sum_add_distrib]
    have hstep :
        (∑ j ∈ Finset.range (a + 1),
          (fwdDiff f j 0 * (Nat.choose a j : ℤ) + fwdDiff f (j + 1) 0 * (Nat.choose a j : ℤ))) =
        ∑ j ∈ Finset.range (a + 1),
          fwdDiff (fun t => f (t + 1)) j 0 * (Nat.choose a j : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, fwdDiff_add_succ]
    rw [hstep]
    exact newton_binomial_inversion_exact a (fun t => f (t + 1))

/-- **Bounded-Degree Integer Newton Inversion (`newton_binomial_inversion_int`):**
For any upper bound `B` and any `a ≤ B`, summing up to `B` recovers `f a` identically. -/
theorem newton_binomial_inversion_int (f : ℕ → ℤ) {a B : ℕ} (haB : a ≤ B) :
    (∑ j ∈ Finset.range (B + 1), fwdDiff f j 0 * (Nat.choose a j : ℤ)) = f a := by
  have hsub : Finset.range (a + 1) ⊆ Finset.range (B + 1) :=
    Finset.range_mono (Nat.succ_le_succ haB)
  rw [← Finset.sum_subset hsub]
  · exact newton_binomial_inversion_exact a f
  · intro j _ hj
    have hgt : a < j := by
      simp only [Finset.mem_range] at hj
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- Magnitude bound `|fwdDiff f j i| ≤ 2 ^ j` whenever `f` takes values in `[-1, 1]`. -/
theorem fwdDiff_abs_le (f : ℕ → ℤ) (hf : ∀ t, |f t| ≤ 1) (j i : ℕ) :
    |fwdDiff f j i| ≤ (2 : ℤ) ^ j := by
  induction j generalizing i with
  | zero => simpa [fwdDiff] using hf i
  | succ j ih =>
    simp only [fwdDiff, pow_succ]
    have h1 := ih (i + 1)
    have h2 := ih i
    have htri : |fwdDiff f j (i + 1) - fwdDiff f j i| ≤
        |fwdDiff f j (i + 1)| + |fwdDiff f j i| := abs_sub _ _
    linarith

/-- Nonnegative positive part of `fwdDiff f j 0`. -/
def fwdDiffPos (f : ℕ → ℤ) (j : ℕ) : ℕ :=
  (fwdDiff f j 0).toNat

/-- Nonnegative negative part of `fwdDiff f j 0`. -/
def fwdDiffNeg (f : ℕ → ℤ) (j : ℕ) : ℕ :=
  (-fwdDiff f j 0).toNat

/-- Decomposition `(fwdDiffPos f j : ℤ) - (fwdDiffNeg f j : ℤ) = fwdDiff f j 0`. -/
theorem fwdDiffPos_sub_fwdDiffNeg (f : ℕ → ℤ) (j : ℕ) :
    (fwdDiffPos f j : ℤ) - (fwdDiffNeg f j : ℤ) = fwdDiff f j 0 := by
  unfold fwdDiffPos fwdDiffNeg
  omega

/-- Upper bound `fwdDiffPos f j ≤ 2 ^ j` for `{0, 1}`-valued functions. -/
theorem fwdDiffPos_le (f : ℕ → ℤ) (hf : ∀ t, |f t| ≤ 1) (j : ℕ) :
    fwdDiffPos f j ≤ 2 ^ j := by
  have h := fwdDiff_abs_le f hf j 0
  have hle : fwdDiff f j 0 ≤ ((2 ^ j : ℕ) : ℤ) := by
    have h1 : fwdDiff f j 0 ≤ (2 : ℤ) ^ j := le_trans (le_abs_self _) h
    exact_mod_cast h1
  exact Int.toNat_le.mpr hle

/-- Upper bound `fwdDiffNeg f j ≤ 2 ^ j` for `{0, 1}`-valued functions. -/
theorem fwdDiffNeg_le (f : ℕ → ℤ) (hf : ∀ t, |f t| ≤ 1) (j : ℕ) :
    fwdDiffNeg f j ≤ 2 ^ j := by
  have h := fwdDiff_abs_le f hf j 0
  have hle : -fwdDiff f j 0 ≤ ((2 ^ j : ℕ) : ℤ) := by
    have h1 : -fwdDiff f j 0 ≤ (2 : ℤ) ^ j := le_trans (neg_le_abs _) h
    exact_mod_cast h1
  exact Int.toNat_le.mpr hle

/-- Executable modular forward difference `Δ^j f(i) mod p` in `ℕ` for `2 ≤ p`. -/
def fwdDiffMod (p : ℕ) (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, i => (if f i then 1 else 0) % p
  | j + 1, i => (fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) % p

/-- `fwdDiffMod p f j i` is strictly less than `p` when `0 < p`. -/
theorem fwdDiffMod_lt {p : ℕ} (hp : 0 < p) (f : ℕ → Bool) (j i : ℕ) :
    fwdDiffMod p f j i < p := by
  cases j <;> exact Nat.mod_lt _ hp

/-- `fwdDiffMod p f j i` agrees with `fwdDiff (0/1-cast f) j i` modulo `p`. -/
theorem fwdDiffMod_cast_modEq {p : ℕ} (hp : 2 ≤ p) (f : ℕ → Bool) (j i : ℕ) :
    ((fwdDiffMod p f j i : ℤ) - fwdDiff (fun t => if f t then 1 else 0) j i) % (p : ℤ) = 0 := by
  induction j generalizing i with
  | zero =>
    simp only [fwdDiffMod, fwdDiff]
    cases f i
    · simp
    · have hp1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt (by omega)
      simp [hp1]
  | succ j ih =>
    simp only [fwdDiffMod, fwdDiff]
    have hpz : (p : ℤ) ≠ 0 := by omega
    have h1 := Int.dvd_of_emod_eq_zero (ih (i + 1))
    have h2 := Int.dvd_of_emod_eq_zero (ih i)
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    apply Int.emod_eq_zero_of_dvd
    have hmod :
        (((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) % p : ℕ) : ℤ) =
        ((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i : ℕ) : ℤ) -
          (p : ℤ) * (((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) / p : ℕ) : ℤ) := by
      have hdiv := Nat.div_add_mod (fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) p
      omega
    rw [hmod]
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hrew :
        ((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i : ℕ) : ℤ) -
          (p : ℤ) * (((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) / p : ℕ) : ℤ) -
          (fwdDiff (fun t => if f t then 1 else 0) j (i + 1) -
            fwdDiff (fun t => if f t then 1 else 0) j i) =
        ((fwdDiffMod p f j (i + 1) : ℤ) - fwdDiff (fun t => if f t then 1 else 0) j (i + 1)) -
        ((fwdDiffMod p f j i : ℤ) - fwdDiff (fun t => if f t then 1 else 0) j i) +
        (p : ℤ) * ((fwdDiffMod p f j i : ℤ) -
          (((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) / p : ℕ) : ℤ)) := by
      push_cast
      rw [hp_sub]
      ring
    rw [hrew, hk1, hk2]
    refine ⟨k1 - k2 + ((fwdDiffMod p f j i : ℤ) -
      (((fwdDiffMod p f j (i + 1) + (p - 1) * fwdDiffMod p f j i) / p : ℕ) : ℤ)), ?_⟩
    ring

/-- **Modular Newton-Binomial Inversion (`newton_binomial_inversion_mod`):**
For any `2 ≤ p`, any Boolean predicate `f : ℕ → Bool`, and any `a ≤ B`,
`(∑ j ∈ range (B + 1), fwdDiffMod p f j 0 * C(a, j)) % p = if f a then 1 else 0`. -/
theorem newton_binomial_inversion_mod {p : ℕ} (hp : 2 ≤ p) (f : ℕ → Bool) {a B : ℕ} (haB : a ≤ B) :
    (∑ j ∈ Finset.range (B + 1), fwdDiffMod p f j 0 * Nat.choose a j) % p =
      if f a then 1 else 0 := by
  let fi : ℕ → ℤ := fun t => if f t then 1 else 0
  have hinv := newton_binomial_inversion_int fi haB
  have hdvd : (p : ℤ) ∣
      ((∑ j ∈ Finset.range (B + 1), fwdDiffMod p f j 0 * Nat.choose a j : ℕ) : ℤ) - fi a := by
    rw [← hinv]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    have hj : (p : ℤ) ∣ (fwdDiffMod p f j 0 : ℤ) - fwdDiff fi j 0 :=
      Int.dvd_of_emod_eq_zero (fwdDiffMod_cast_modEq hp f j 0)
    have hfac :
        (fwdDiffMod p f j 0 : ℤ) * (Nat.choose a j : ℤ) -
          fwdDiff fi j 0 * (Nat.choose a j : ℤ) =
        ((fwdDiffMod p f j 0 : ℤ) - fwdDiff fi j 0) * (Nat.choose a j : ℤ) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hj _
  have hmodZ :
      (((∑ j ∈ Finset.range (B + 1), fwdDiffMod p f j 0 * Nat.choose a j : ℕ) : ℤ)) % (p : ℤ) =
        fi a % (p : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hfi : fi a % (p : ℤ) = ((if f a then 1 else 0 : ℕ) : ℤ) := by
    dsimp [fi]
    cases f a
    · simp
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hfi] at hmodZ
  have hcast :
      (((∑ j ∈ Finset.range (B + 1), fwdDiffMod p f j 0 * Nat.choose a j) % p : ℕ) : ℤ) =
      ((if f a then 1 else 0 : ℕ) : ℤ) := by
    simpa [Int.natCast_emod] using hmodZ
  exact Int.ofNat.inj hcast

/-! ## Section 4: Concrete Nondeterministic Branching Programs (`NWordProg`) & Combinators -/

/-- Fermat single-query verification factor for modulus `p` and guessed answer bit `b`:
`c^(p - 1)` when `b = true`, and `1 + (p - 1) * c^(p - 1)` when `b = false`. -/
def fermatCheckVal (p c : ℕ) (b : Bool) : ℕ :=
  if b then c ^ (p - 1) else 1 + (p - 1) * c ^ (p - 1)

/-- Evaluates a deterministic `DWordProg` predicate `R` on input `x` and count `t ≤ B`
encoded in `B + 1` little-endian bits paired with `x`. -/
def evalFewPred (R : DWordProg) (B : ℕ) (x : Word) (t : ℕ) : Bool :=
  R.eval (pairWord x (natToBits (B + 1) t))

/-- Concrete syntactic AST for clocked polynomial-time nondeterministic branching word programs.
Every constructor carries an explicit polynomial witness-bit bound `witBound` and polynomial
per-path time bound `timeBound`, with exact accepting-path count `accCount M x ≤ 2^(M.witBound.eval |x|)`. -/
inductive NWordProg where
  -- Deterministic leaf program: `1` accepting path if `D.eval x`, else `0`.
  | det (D : DWordProg) : NWordProg
  -- Constant `c` accepting paths (guesses `c` bits, accepts prefixes `< c`).
  | constPaths (c : ℕ) : NWordProg
  -- Nondeterministic witness guess of length `m.eval |x|` verified by `V` on `pairWord x w`.
  | guess (m : PolyBound) (V : DWordProg) : NWordProg
  -- Pads witness space by an extra polynomial bound `r` (preserving `accCount` identically).
  | padWit (M : NWordProg) (r : PolyBound) : NWordProg
  -- Exact path-tree complement inside `2^(M.witBound.eval |x|)`:
  -- `accCount = 2^(M.witBound.eval |x|) - accCount M x`.
  | complPaths (M : NWordProg) : NWordProg
  -- Nondeterministic binary choice (`accCount = accCount M₁ x + accCount M₂ x`).
  | add (M₁ M₂ : NWordProg) : NWordProg
  -- Sequential composition (`accCount = accCount M₁ x * accCount M₂ x`).
  | mul (M₁ M₂ : NWordProg) : NWordProg
  -- Strictly-increasing `k`-tuple of accepting paths (`accCount = Nat.choose (accCount M x) k`).
  | chooseConst (M : NWordProg) (k : ℕ) : NWordProg
  -- Input pre-composition with a `PolyTransducer` (`accCount = accCount M (f.eval x)`).
  | mapInput (f : PolyTransducer) (M : NWordProg) : NWordProg
  -- Nondeterministic sum over all queries emitted by `Q` (`∑ y ∈ Q.eval x, accCount M y`).
  | sumQueries (Q : PolyQueryGen) (M : NWordProg) : NWordProg
  -- Sequential product over all queries emitted by `Q` (`∏ y ∈ Q.eval x, accCount M y`).
  | prodQueries (Q : PolyQueryGen) (M : NWordProg) : NWordProg
  -- Modular Newton-binomial combination for `Few ⊆ Mod_p P`:
  -- `∑ j ≤ b(|x|), fwdDiffMod p (evalFewPred R b(|x|) x) j 0 * C(accCount M x, j)`.
  | binomNewtonMod (M : NWordProg) (b : PolyBound) (R : DWordProg) (p : ℕ) (hp : 2 ≤ p) : NWordProg
  -- Positive-part integer Newton-binomial combination for `Few ⊆ C_=P` and `Few ⊆ PP`.
  | binomNewtonPos (M : NWordProg) (b : PolyBound) (R : DWordProg) : NWordProg
  -- Negative-part integer Newton-binomial combination for `Few ⊆ C_=P` and `Few ⊆ PP`.
  | binomNewtonNeg (M : NWordProg) (b : PolyBound) (R : DWordProg) : NWordProg
  -- Papadimitriou–Zachos / BGH90 parallel modular-oracle simulator (`Mod_p P^{Mod_p P[||]}`).
  | modOracleSim (Q : PolyQueryGen) (M_O M_base : NWordProg) (p : ℕ) (hp : 2 ≤ p) : NWordProg
  -- Exact binary-value branching on `sndWord x` capped at `2^(m.eval |x|)`.
  | sndCount (m : PolyBound) : NWordProg

/-- Exact polynomial witness-bit bound `M.witBound` ensuring `accCount M x ≤ 2^(M.witBound.eval |x|)`. -/
def NWordProg.witBound : NWordProg → PolyBound
  | .det _ => PolyBound.const 1
  | .constPaths c => PolyBound.const (c + 1)
  | .guess m _ => m
  | .padWit M r => M.witBound.add r
  | .complPaths M => M.witBound
  | .add M₁ M₂ => (M₁.witBound.add M₂.witBound).succ
  | .mul M₁ M₂ => M₁.witBound.add M₂.witBound
  | .chooseConst M k => M.witBound.scale (k + 1) (Nat.succ_pos k)
  | .mapInput f M => M.witBound.comp f.outBound
  | .sumQueries Q M => Q.countBound.add (M.witBound.comp Q.lenBound)
  | .prodQueries Q M => Q.countBound.mul (M.witBound.comp Q.lenBound)
  | .binomNewtonMod M b _ p _ =>
    ((b.succ.add (PolyBound.const (p + 1))).add (b.mul M.witBound))
  | .binomNewtonPos M b _ =>
    ((b.succ.add b).add (b.mul M.witBound))
  | .binomNewtonNeg M b _ =>
    ((b.succ.add b).add (b.mul M.witBound))
  | .modOracleSim Q M_O M_base p _ =>
    let qBits := Q.countBound
    let oFactor := (M_O.witBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)
    let oAll := qBits.mul (oFactor.addConst (p + 1))
    let pairBound := ((PolyBound.linear 2 1).add qBits)
    (qBits.add oAll).add (M_base.witBound.comp pairBound)
  | .sndCount m => m

/-- Explicit polynomial per-path deterministic time bound computed structurally from `NWordProg`. -/
def NWordProg.timeBound : NWordProg → PolyBound
  | .det D => D.stepBound
  | .constPaths c => PolyBound.const (c + 1)
  | .guess m V => m.add (V.stepBound.comp ((PolyBound.linear 2 1).add m))
  | .padWit M r => M.timeBound.add r
  | .complPaths M => M.timeBound.succ
  | .add M₁ M₂ => (M₁.timeBound.add M₂.timeBound).succ
  | .mul M₁ M₂ => (M₁.timeBound.add M₂.timeBound).succ
  | .chooseConst M k => M.timeBound.scale (k + 1) (Nat.succ_pos k)
  | .mapInput f M => f.outBound.add (M.timeBound.comp f.outBound)
  | .sumQueries Q M => Q.countBound.add (M.timeBound.comp Q.lenBound)
  | .prodQueries Q M => Q.countBound.mul (M.timeBound.comp Q.lenBound)
  | .binomNewtonMod M b R p _ =>
    let b3 := b.mul (b.mul b)
    let rBound := R.stepBound.comp ((PolyBound.linear 2 1).add b.succ)
    (b3.scale (p + 1) (Nat.succ_pos p)).add (b.mul (M.timeBound.add rBound))
  | .binomNewtonPos M b R =>
    let b3 := b.mul (b.mul b)
    let rBound := R.stepBound.comp ((PolyBound.linear 2 1).add b.succ)
    b3.add (b.mul (M.timeBound.add rBound))
  | .binomNewtonNeg M b R =>
    let b3 := b.mul (b.mul b)
    let rBound := R.stepBound.comp ((PolyBound.linear 2 1).add b.succ)
    b3.add (b.mul (M.timeBound.add rBound))
  | .modOracleSim Q M_O M_base p _ =>
    let qBits := Q.countBound
    let oStep := (M_O.timeBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)
    let pairBound := (PolyBound.linear 2 1).add qBits
    (qBits.mul oStep).add (M_base.timeBound.comp pairBound)
  | .sndCount m => m.succ

/-- Exact accepting-path counter `accCount M x : ℕ` for a concrete `NWordProg`. -/
noncomputable def accCount : NWordProg → Word → ℕ
  | .det D, x => if D.eval x then 1 else 0
  | .constPaths c, _ => c
  | .guess m V, x =>
    (Finset.univ.filter fun w : BinVec (m.eval x.length) =>
      V.eval (pairWord x (List.ofFn w)) = true).card
  | .padWit M _, x => accCount M x
  | .complPaths M, x => 2 ^ (M.witBound.eval x.length) - accCount M x
  | .add M₁ M₂, x => accCount M₁ x + accCount M₂ x
  | .mul M₁ M₂, x => accCount M₁ x * accCount M₂ x
  | .chooseConst M k, x => Nat.choose (accCount M x) k
  | .mapInput f M, x => accCount M (f.eval x)
  | .sumQueries Q M, x => ((Q.eval x).map (accCount M)).sum
  | .prodQueries Q M, x => ((Q.eval x).map (accCount M)).prod
  | .binomNewtonMod M b R p _, x =>
    let B := b.eval x.length
    ∑ j ∈ Finset.range (B + 1),
      fwdDiffMod p (evalFewPred R B x) j 0 * Nat.choose (accCount M x) j
  | .binomNewtonPos M b R, x =>
    let B := b.eval x.length
    let fi : ℕ → ℤ := fun t => if evalFewPred R B x t then 1 else 0
    ∑ j ∈ Finset.range (B + 1), fwdDiffPos fi j * Nat.choose (accCount M x) j
  | .binomNewtonNeg M b R, x =>
    let B := b.eval x.length
    let fi : ℕ → ℤ := fun t => if evalFewPred R B x t then 1 else 0
    ∑ j ∈ Finset.range (B + 1), fwdDiffNeg fi j * Nat.choose (accCount M x) j
  | .modOracleSim Q M_O M_base p _, x =>
    let qs := Q.eval x
    ∑ a : BinVec qs.length,
      (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) *
        accCount M_base (pairWord x (List.ofFn a))
  | .sndCount m, x => min (bitsToNat (sndWord x)) (2 ^ (m.eval x.length))

/-- Elementary bound `n ≤ 2 ^ n` for all `n : ℕ`. -/
private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt (Nat.lt_two_pow_self)

/-- Elementary binomial upper bound `Nat.choose a k ≤ a ^ k` for all `a, k : ℕ`. -/
private theorem choose_le_pow (a k : ℕ) : Nat.choose a k ≤ a ^ k := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ a ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h1 : Nat.choose a k ≤ a ^ k := ih k
      have h2 : Nat.choose a (k + 1) ≤ a ^ (k + 1) := ih (k + 1)
      have h3 : a ^ k + a ^ (k + 1) = (a + 1) * a ^ k := by rw [pow_succ']; ring
      have h4 : (a + 1) * a ^ k ≤ (a + 1) * (a + 1) ^ k :=
        Nat.mul_le_mul_left (a + 1) (Nat.pow_le_pow_left (Nat.le_succ a) k)
      have h5 : (a + 1) * (a + 1) ^ k = (a + 1) ^ (k + 1) := (pow_succ' ..).symm
      calc Nat.choose a k + Nat.choose a (k + 1)
          ≤ a ^ k + a ^ (k + 1) := Nat.add_le_add h1 h2
        _ = (a + 1) * a ^ k := h3
        _ ≤ (a + 1) * (a + 1) ^ k := h4
        _ = (a + 1) ^ (k + 1) := h5

/-- Helper bound for `List.sum` when every element is bounded by `B`. -/
private theorem list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Helper bound for `List.prod` when every element is bounded by `B`. -/
private theorem list_prod_le_pow_length {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- **Tree-Capacity Upper Bound (`accCount_le_two_pow_witBound`):**
For every `NWordProg` `M` and every input `x : Word`, the accepting-path count satisfies
`accCount M x ≤ 2 ^ (M.witBound.eval x.length)`. -/
theorem accCount_le_two_pow_witBound (M : NWordProg) (x : Word) :
    accCount M x ≤ 2 ^ (M.witBound.eval x.length) := by
  induction M generalizing x with
  | det D =>
    simp only [accCount, NWordProg.witBound, PolyBound.const_eval]
    split_ifs <;> omega
  | constPaths c =>
    simp only [accCount, NWordProg.witBound, PolyBound.const_eval]
    exact Nat.le_trans (nat_le_two_pow c) (Nat.pow_le_pow_right (by omega) (Nat.le_succ c))
  | guess m V =>
    simp only [accCount, NWordProg.witBound]
    calc (Finset.univ.filter fun w : BinVec (m.eval x.length) =>
            V.eval (pairWord x (List.ofFn w)) = true).card
        ≤ (Finset.univ : Finset (BinVec (m.eval x.length))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (m.eval x.length) := by
          simp [BinVec, Fintype.card_pi, Fintype.card_bool]
  | padWit M r ih =>
    simp only [accCount, NWordProg.witBound]
    exact Nat.le_trans (ih x)
      (Nat.pow_le_pow_right (by omega) (M.witBound.le_add_left r x.length))
  | complPaths M _ =>
    simp only [accCount, NWordProg.witBound]
    exact Nat.sub_le _ _
  | add M₁ M₂ ih1 ih2 =>
    simp only [accCount, NWordProg.witBound, PolyBound.succ_eval, pow_succ]
    have h1 := Nat.le_trans (ih1 x)
      (Nat.pow_le_pow_right (by omega) (M₁.witBound.le_add_left M₂.witBound x.length))
    have h2 := Nat.le_trans (ih2 x)
      (Nat.pow_le_pow_right (by omega) (M₁.witBound.le_add_right M₂.witBound x.length))
    omega
  | mul M₁ M₂ ih1 ih2 =>
    simp only [accCount, NWordProg.witBound]
    calc accCount M₁ x * accCount M₂ x
        ≤ 2 ^ (M₁.witBound.eval x.length) * 2 ^ (M₂.witBound.eval x.length) :=
          Nat.mul_le_mul (ih1 x) (ih2 x)
      _ = 2 ^ (M₁.witBound.eval x.length + M₂.witBound.eval x.length) := (pow_add ..).symm
      _ ≤ 2 ^ ((M₁.witBound.add M₂.witBound).eval x.length) :=
          Nat.pow_le_pow_right (by omega) (M₁.witBound.le_add_eval M₂.witBound x.length)
  | chooseConst M k ih =>
    simp only [accCount, NWordProg.witBound, PolyBound.scale_eval]
    calc Nat.choose (accCount M x) k
        ≤ (accCount M x) ^ k := choose_le_pow _ _
      _ ≤ (2 ^ (M.witBound.eval x.length)) ^ k := Nat.pow_le_pow_left (ih x) k
      _ = 2 ^ (M.witBound.eval x.length * k) := (pow_mul ..).symm
      _ ≤ 2 ^ ((k + 1) * M.witBound.eval x.length) := by
          apply Nat.pow_le_pow_right (by omega)
          rw [Nat.mul_comm (M.witBound.eval x.length) k]
          exact Nat.mul_le_mul_right _ (Nat.le_succ k)
  | mapInput f M ih =>
    simp only [accCount, NWordProg.witBound]
    exact Nat.le_trans (ih (f.eval x))
      (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (M.witBound.eval_mono (f.eval_length_le x))
          (M.witBound.le_comp_eval f.outBound x.length)))
  | sumQueries Q M ih =>
    simp only [accCount, NWordProg.witBound]
    set W := (M.witBound.comp Q.lenBound).eval x.length
    have helem : ∀ v ∈ (Q.eval x).map (accCount M), v ≤ 2 ^ W := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact Nat.le_trans (ih y) (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (M.witBound.eval_mono (Q.eval_mem_length_le x y hy))
          (M.witBound.le_comp_eval Q.lenBound x.length)))
    calc ((Q.eval x).map (accCount M)).sum
        ≤ ((Q.eval x).map (accCount M)).length * 2 ^ W := list_sum_le_length_mul helem
      _ = (Q.eval x).length * 2 ^ W := by simp
      _ ≤ Q.countBound.eval x.length * 2 ^ W :=
          Nat.mul_le_mul_right _ (Q.eval_length_le x)
      _ ≤ 2 ^ (Q.countBound.eval x.length) * 2 ^ W :=
          Nat.mul_le_mul_right _ (nat_le_two_pow _)
      _ = 2 ^ (Q.countBound.eval x.length + W) := (pow_add ..).symm
      _ ≤ 2 ^ ((Q.countBound.add (M.witBound.comp Q.lenBound)).eval x.length) :=
          Nat.pow_le_pow_right (by omega) (Q.countBound.le_add_eval _ x.length)
  | prodQueries Q M ih =>
    simp only [accCount, NWordProg.witBound]
    set W := (M.witBound.comp Q.lenBound).eval x.length
    have helem : ∀ v ∈ (Q.eval x).map (accCount M), v ≤ 2 ^ W := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact Nat.le_trans (ih y) (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (M.witBound.eval_mono (Q.eval_mem_length_le x y hy))
          (M.witBound.le_comp_eval Q.lenBound x.length)))
    calc ((Q.eval x).map (accCount M)).prod
        ≤ (2 ^ W) ^ ((Q.eval x).map (accCount M)).length := list_prod_le_pow_length helem
      _ = 2 ^ (W * (Q.eval x).length) := by rw [List.length_map, ← pow_mul]
      _ ≤ 2 ^ (Q.countBound.eval x.length * W) := by
          apply Nat.pow_le_pow_right (by omega)
          rw [Nat.mul_comm W]
          exact Nat.mul_le_mul_right W (Q.eval_length_le x)
      _ ≤ 2 ^ ((Q.countBound.mul (M.witBound.comp Q.lenBound)).eval x.length) :=
          Nat.pow_le_pow_right (by omega) (Q.countBound.le_mul_eval _ x.length)
  | binomNewtonMod M b R p hp ih =>
    simp only [accCount, NWordProg.witBound]
    set B := b.eval x.length
    set W := M.witBound.eval x.length
    have hterm : ∀ j ∈ Finset.range (B + 1),
        fwdDiffMod p (evalFewPred R B x) j 0 * Nat.choose (accCount M x) j ≤
          2 ^ (p + 1) * 2 ^ (B * W) := by
      intro j hj
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc1 : fwdDiffMod p (evalFewPred R B x) j 0 ≤ 2 ^ (p + 1) :=
        Nat.le_trans (Nat.le_of_lt (fwdDiffMod_lt (by omega) _ j 0))
          (Nat.le_trans (nat_le_two_pow p) (Nat.pow_le_pow_right (by omega) (Nat.le_succ p)))
      have hc2 : Nat.choose (accCount M x) j ≤ 2 ^ (B * W) := by
        calc Nat.choose (accCount M x) j
            ≤ (accCount M x) ^ j := choose_le_pow _ _
          _ ≤ (2 ^ W) ^ j := Nat.pow_le_pow_left (ih x) j
          _ = 2 ^ (W * j) := (pow_mul ..).symm
          _ ≤ 2 ^ (B * W) := by
              apply Nat.pow_le_pow_right (by omega)
              rw [Nat.mul_comm W j]
              exact Nat.mul_le_mul_right W hjB
      exact Nat.mul_le_mul hc1 hc2
    calc ∑ j ∈ Finset.range (B + 1),
            fwdDiffMod p (evalFewPred R B x) j 0 * Nat.choose (accCount M x) j
        ≤ ∑ _j ∈ Finset.range (B + 1), (2 ^ (p + 1) * 2 ^ (B * W)) := Finset.sum_le_sum hterm
      _ = (B + 1) * (2 ^ (p + 1) * 2 ^ (B * W)) := by simp
      _ ≤ 2 ^ (B + 1) * (2 ^ (p + 1) * 2 ^ (B * W)) :=
          Nat.mul_le_mul_right _ (nat_le_two_pow (B + 1))
      _ = 2 ^ ((B + 1 + (p + 1)) + B * W) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (((b.succ.add (PolyBound.const (p + 1))).add (b.mul M.witBound)).eval x.length) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : B + 1 + (p + 1) ≤ (b.succ.add (PolyBound.const (p + 1))).eval x.length := by
            simpa [B, PolyBound.succ_eval, PolyBound.const_eval] using
              b.succ.le_add_eval (PolyBound.const (p + 1)) x.length
          have h2 : B * W ≤ (b.mul M.witBound).eval x.length := b.le_mul_eval M.witBound x.length
          exact Nat.le_trans (Nat.add_le_add h1 h2)
            ((b.succ.add (PolyBound.const (p + 1))).le_add_eval (b.mul M.witBound) x.length)
  | binomNewtonPos M b R ih =>
    simp only [accCount, NWordProg.witBound]
    set B := b.eval x.length
    set W := M.witBound.eval x.length
    let fi : ℕ → ℤ := fun t => if evalFewPred R B x t then 1 else 0
    have hfi : ∀ t, |fi t| ≤ 1 := fun t => by dsimp [fi]; split_ifs <;> simp
    have hterm : ∀ j ∈ Finset.range (B + 1),
        fwdDiffPos fi j * Nat.choose (accCount M x) j ≤ 2 ^ B * 2 ^ (B * W) := by
      intro j hj
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc1 : fwdDiffPos fi j ≤ 2 ^ B :=
        Nat.le_trans (fwdDiffPos_le fi hfi j) (Nat.pow_le_pow_right (by omega) hjB)
      have hc2 : Nat.choose (accCount M x) j ≤ 2 ^ (B * W) := by
        calc Nat.choose (accCount M x) j
            ≤ (accCount M x) ^ j := choose_le_pow _ _
          _ ≤ (2 ^ W) ^ j := Nat.pow_le_pow_left (ih x) j
          _ = 2 ^ (W * j) := (pow_mul ..).symm
          _ ≤ 2 ^ (B * W) := by
              apply Nat.pow_le_pow_right (by omega)
              rw [Nat.mul_comm W j]
              exact Nat.mul_le_mul_right W hjB
      exact Nat.mul_le_mul hc1 hc2
    calc ∑ j ∈ Finset.range (B + 1), fwdDiffPos fi j * Nat.choose (accCount M x) j
        ≤ ∑ _j ∈ Finset.range (B + 1), (2 ^ B * 2 ^ (B * W)) := Finset.sum_le_sum hterm
      _ = (B + 1) * (2 ^ B * 2 ^ (B * W)) := by simp
      _ ≤ 2 ^ (B + 1) * (2 ^ B * 2 ^ (B * W)) :=
          Nat.mul_le_mul_right _ (nat_le_two_pow (B + 1))
      _ = 2 ^ ((B + 1 + B) + B * W) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (((b.succ.add b).add (b.mul M.witBound)).eval x.length) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : B + 1 + B ≤ (b.succ.add b).eval x.length := by
            simpa [B, PolyBound.succ_eval] using b.succ.le_add_eval b x.length
          have h2 : B * W ≤ (b.mul M.witBound).eval x.length := b.le_mul_eval M.witBound x.length
          exact Nat.le_trans (Nat.add_le_add h1 h2)
            ((b.succ.add b).le_add_eval (b.mul M.witBound) x.length)
  | binomNewtonNeg M b R ih =>
    simp only [accCount, NWordProg.witBound]
    set B := b.eval x.length
    set W := M.witBound.eval x.length
    let fi : ℕ → ℤ := fun t => if evalFewPred R B x t then 1 else 0
    have hfi : ∀ t, |fi t| ≤ 1 := fun t => by dsimp [fi]; split_ifs <;> simp
    have hterm : ∀ j ∈ Finset.range (B + 1),
        fwdDiffNeg fi j * Nat.choose (accCount M x) j ≤ 2 ^ B * 2 ^ (B * W) := by
      intro j hj
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc1 : fwdDiffNeg fi j ≤ 2 ^ B :=
        Nat.le_trans (fwdDiffNeg_le fi hfi j) (Nat.pow_le_pow_right (by omega) hjB)
      have hc2 : Nat.choose (accCount M x) j ≤ 2 ^ (B * W) := by
        calc Nat.choose (accCount M x) j
            ≤ (accCount M x) ^ j := choose_le_pow _ _
          _ ≤ (2 ^ W) ^ j := Nat.pow_le_pow_left (ih x) j
          _ = 2 ^ (W * j) := (pow_mul ..).symm
          _ ≤ 2 ^ (B * W) := by
              apply Nat.pow_le_pow_right (by omega)
              rw [Nat.mul_comm W j]
              exact Nat.mul_le_mul_right W hjB
      exact Nat.mul_le_mul hc1 hc2
    calc ∑ j ∈ Finset.range (B + 1), fwdDiffNeg fi j * Nat.choose (accCount M x) j
        ≤ ∑ _j ∈ Finset.range (B + 1), (2 ^ B * 2 ^ (B * W)) := Finset.sum_le_sum hterm
      _ = (B + 1) * (2 ^ B * 2 ^ (B * W)) := by simp
      _ ≤ 2 ^ (B + 1) * (2 ^ B * 2 ^ (B * W)) :=
          Nat.mul_le_mul_right _ (nat_le_two_pow (B + 1))
      _ = 2 ^ ((B + 1 + B) + B * W) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (((b.succ.add b).add (b.mul M.witBound)).eval x.length) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : B + 1 + B ≤ (b.succ.add b).eval x.length := by
            simpa [B, PolyBound.succ_eval] using b.succ.le_add_eval b x.length
          have h2 : B * W ≤ (b.mul M.witBound).eval x.length := b.le_mul_eval M.witBound x.length
          exact Nat.le_trans (Nat.add_le_add h1 h2)
            ((b.succ.add b).le_add_eval (b.mul M.witBound) x.length)
  | modOracleSim Q M_O M_base p hp ihO ihB =>
    simp only [accCount, NWordProg.witBound]
    set qs := Q.eval x
    set qB := Q.countBound.eval x.length
    set wO := (M_O.witBound.comp Q.lenBound).eval x.length
    set oExp := (p + 1) * wO + (p + 1)
    set pairB := ((PolyBound.linear 2 1).add Q.countBound).eval x.length
    set wB := (M_base.witBound.comp ((PolyBound.linear 2 1).add Q.countBound)).eval x.length
    have hqLen : qs.length ≤ qB := Q.eval_length_le x
    have hterm : ∀ a : BinVec qs.length,
        (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) *
          accCount M_base (pairWord x (List.ofFn a)) ≤
          2 ^ (qB * oExp) * 2 ^ wB := by
      intro a
      have hprod :
          (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) ≤
            2 ^ (qB * oExp) := by
        have hfac : ∀ i : Fin qs.length,
            fermatCheckVal p (accCount M_O (qs.get i)) (a i) ≤ 2 ^ oExp := by
          intro i
          have hy : qs.get i ∈ qs := List.get_mem qs i
          have hc : accCount M_O (qs.get i) ≤ 2 ^ wO :=
            Nat.le_trans (ihO (qs.get i))
              (Nat.pow_le_pow_right (by omega)
                (Nat.le_trans (M_O.witBound.eval_mono (Q.eval_mem_length_le x _ hy))
                  (M_O.witBound.le_comp_eval Q.lenBound x.length)))
          have hpow : (accCount M_O (qs.get i)) ^ (p - 1) ≤ 2 ^ ((p + 1) * wO) := by
            calc (accCount M_O (qs.get i)) ^ (p - 1)
                ≤ (2 ^ wO) ^ (p - 1) := Nat.pow_le_pow_left hc (p - 1)
              _ = 2 ^ (wO * (p - 1)) := (pow_mul ..).symm
              _ ≤ 2 ^ ((p + 1) * wO) := by
                  apply Nat.pow_le_pow_right (by omega)
                  rw [Nat.mul_comm wO]
                  exact Nat.mul_le_mul_right wO (by omega)
          have h1le : 1 ≤ 2 ^ ((p + 1) * wO) := Nat.one_le_pow _ _ (by omega)
          have hp_le : p ≤ 2 ^ (p + 1) :=
            Nat.le_trans (nat_le_two_pow p) (Nat.pow_le_pow_right (by omega) (Nat.le_succ p))
          unfold fermatCheckVal
          split_ifs
          · exact Nat.le_trans hpow (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
          · calc 1 + (p - 1) * (accCount M_O (qs.get i)) ^ (p - 1)
                ≤ 2 ^ ((p + 1) * wO) + (p - 1) * 2 ^ ((p + 1) * wO) :=
                  Nat.add_le_add h1le (Nat.mul_le_mul_left (p - 1) hpow)
              _ = p * 2 ^ ((p + 1) * wO) := by
                  have : 1 + (p - 1) = p := by omega
                  calc 2 ^ ((p + 1) * wO) + (p - 1) * 2 ^ ((p + 1) * wO)
                      = (1 + (p - 1)) * 2 ^ ((p + 1) * wO) := by ring
                    _ = p * 2 ^ ((p + 1) * wO) := by rw [this]
              _ ≤ 2 ^ (p + 1) * 2 ^ ((p + 1) * wO) := Nat.mul_le_mul_right _ hp_le
              _ = 2 ^ oExp := by rw [← pow_add, Nat.add_comm]
        calc (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i))
            ≤ ∏ _i : Fin qs.length, (2 ^ oExp) :=
              Finset.prod_le_prod (fun i _ => hfac i)
          _ = (2 ^ oExp) ^ qs.length := by simp
          _ = 2 ^ (oExp * qs.length) := (pow_mul ..).symm
          _ ≤ 2 ^ (qB * oExp) := by
              apply Nat.pow_le_pow_right (by omega)
              rw [Nat.mul_comm oExp]
              exact Nat.mul_le_mul_right oExp hqLen
      have hbase : accCount M_base (pairWord x (List.ofFn a)) ≤ 2 ^ wB := by
        have hplen : (pairWord x (List.ofFn a)).length ≤ pairB := by
          rw [pairWord_length, List.length_ofFn]
          have hlin := PolyBound.le_linear_eval 2 1 x.length
          have hadd := (PolyBound.linear 2 1).le_add_eval Q.countBound x.length
          omega
        exact Nat.le_trans (ihB _) (Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (M_base.witBound.eval_mono hplen)
            (M_base.witBound.le_comp_eval _ x.length)))
      exact Nat.mul_le_mul hprod hbase
    calc ∑ a : BinVec qs.length,
            (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) *
              accCount M_base (pairWord x (List.ofFn a))
        ≤ ∑ _a : BinVec qs.length, (2 ^ (qB * oExp) * 2 ^ wB) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = 2 ^ qs.length * (2 ^ (qB * oExp) * 2 ^ wB) := by
          simp [BinVec, Fintype.card_pi, Fintype.card_bool]
      _ ≤ 2 ^ qB * (2 ^ (qB * oExp) * 2 ^ wB) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hqLen)
      _ = 2 ^ ((qB + qB * oExp) + wB) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
      _ ≤ 2 ^ ((Q.countBound.add (Q.countBound.mul
            (((M_O.witBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)).addConst (p + 1)))).add
            (M_base.witBound.comp ((PolyBound.linear 2 1).add Q.countBound))).eval x.length := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : qB * oExp ≤
              (Q.countBound.mul
                (((M_O.witBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)).addConst (p + 1))).eval
                x.length := by
            simpa [qB, oExp, wO, PolyBound.scale_eval, PolyBound.addConst_eval] using
              Q.countBound.le_mul_eval
                (((M_O.witBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)).addConst (p + 1))
                x.length
          have h2 : qB + qB * oExp ≤
              (Q.countBound.add (Q.countBound.mul
                (((M_O.witBound.comp Q.lenBound).scale (p + 1) (Nat.succ_pos p)).addConst (p + 1)))).eval
                x.length :=
            Nat.le_trans (Nat.add_le_add_left h1 qB) (Q.countBound.le_add_eval _ x.length)
          exact Nat.le_trans (Nat.add_le_add_right h2 wB)
            ((Q.countBound.add _).le_add_eval _ x.length)
  | sndCount m =>
    simp only [accCount, NWordProg.witBound]
    exact Nat.min_le_right _ _

/-! ### Executable Witness-Polynomial AST Combinators -/

/-- Constant `c`-path program (`accCount = c`). -/
def compConstProg (c : ℕ) : NWordProg := NWordProg.constPaths c

/-- Exact accepting-path count of `compConstProg c`. -/
@[simp] theorem accCount_compConstProg (c : ℕ) (x : Word) :
    accCount (compConstProg c) x = c := rfl

/-- Nondeterministic sum combinator (`accCount = accCount M₁ x + accCount M₂ x`). -/
def compAddProg (M₁ M₂ : NWordProg) : NWordProg := NWordProg.add M₁ M₂

/-- Exact accepting-path count of `compAddProg M₁ M₂`. -/
@[simp] theorem accCount_compAddProg (M₁ M₂ : NWordProg) (x : Word) :
    accCount (compAddProg M₁ M₂) x = accCount M₁ x + accCount M₂ x := rfl

/-- Sequential product combinator (`accCount = accCount M₁ x * accCount M₂ x`). -/
def compMulProg (M₁ M₂ : NWordProg) : NWordProg := NWordProg.mul M₁ M₂

/-- Exact accepting-path count of `compMulProg M₁ M₂`. -/
@[simp] theorem accCount_compMulProg (M₁ M₂ : NWordProg) (x : Word) :
    accCount (compMulProg M₁ M₂) x = accCount M₁ x * accCount M₂ x := rfl

/-- Iterated power combinator (`accCount = (accCount M x) ^ d`). -/
def compPowProg (M : NWordProg) : ℕ → NWordProg
  | 0 => compConstProg 1
  | d + 1 => compMulProg M (compPowProg M d)

/-- Exact accepting-path count of `compPowProg M d`. -/
@[simp] theorem accCount_compPowProg (M : NWordProg) (d : ℕ) (x : Word) :
    accCount (compPowProg M d) x = (accCount M x) ^ d := by
  induction d with
  | zero => simp [compPowProg]
  | succ d ih => simp [compPowProg, ih, pow_succ']

/-- Fermat power combinator `fermatPowProg M p := compPowProg M (p - 1)`
(`accCount = (accCount M x) ^ (p - 1)`). -/
def fermatPowProg (M : NWordProg) (p : ℕ) : NWordProg :=
  compPowProg M (p - 1)

/-- Exact accepting-path count of `fermatPowProg M p`. -/
@[simp] theorem accCount_fermatPowProg (M : NWordProg) (p : ℕ) (x : Word) :
    accCount (fermatPowProg M p) x = (accCount M x) ^ (p - 1) :=
  accCount_compPowProg M (p - 1) x

/-- Binomial witness-selection combinator (`accCount = Nat.choose (accCount M x) k`). -/
def compBinomProg (M : NWordProg) (k : ℕ) : NWordProg :=
  NWordProg.chooseConst M k

/-- Exact accepting-path count of `compBinomProg M k`. -/
@[simp] theorem accCount_compBinomProg (M : NWordProg) (k : ℕ) (x : Word) :
    accCount (compBinomProg M k) x = Nat.choose (accCount M x) k := rfl

/-- Input pre-composition combinator (`accCount = accCount M (f.eval x)`). -/
def compMapProg (f : PolyTransducer) (M : NWordProg) : NWordProg :=
  NWordProg.mapInput f M

/-- Exact accepting-path count of `compMapProg f M`. -/
@[simp] theorem accCount_compMapProg (f : PolyTransducer) (M : NWordProg) (x : Word) :
    accCount (compMapProg f M) x = accCount M (f.eval x) := rfl

/-- Query-sum combinator (`accCount = ∑ y ∈ Q.eval x, accCount M y`). -/
def compSumQueriesProg (Q : PolyQueryGen) (M : NWordProg) : NWordProg :=
  NWordProg.sumQueries Q M

/-- Exact accepting-path count of `compSumQueriesProg Q M`. -/
@[simp] theorem accCount_compSumQueriesProg (Q : PolyQueryGen) (M : NWordProg) (x : Word) :
    accCount (compSumQueriesProg Q M) x = ((Q.eval x).map (accCount M)).sum := rfl

/-- Query-product combinator (`accCount = ∏ y ∈ Q.eval x, accCount M y`). -/
def compProdQueriesProg (Q : PolyQueryGen) (M : NWordProg) : NWordProg :=
  NWordProg.prodQueries Q M

/-- Exact accepting-path count of `compProdQueriesProg Q M`. -/
@[simp] theorem accCount_compProdQueriesProg (Q : PolyQueryGen) (M : NWordProg) (x : Word) :
    accCount (compProdQueriesProg Q M) x = ((Q.eval x).map (accCount M)).prod := rfl

/-- Path-tree complement combinator (`accCount = 2^(M.witBound.eval |x|) - accCount M x`). -/
def compNegatePathsProg (M : NWordProg) : NWordProg :=
  NWordProg.complPaths M

/-- Exact accepting-path count of `compNegatePathsProg M`. -/
@[simp] theorem accCount_compNegatePathsProg (M : NWordProg) (x : Word) :
    accCount (compNegatePathsProg M) x = 2 ^ (M.witBound.eval x.length) - accCount M x := rfl

/-- Gap-to-majority padding combinator `majorityPadProg P₁ P₂`:
embeds `accCount P₁ x > accCount P₂ x` into strict majority `2 * accCount M x > 2 ^ (q.eval |x|)`
over the balanced witness exponent `q = (P₂.witBound.add P₁.witBound).succ`. -/
def majorityPadProg (P₁ P₂ : NWordProg) : NWordProg :=
  compAddProg P₁ (compNegatePathsProg (NWordProg.padWit P₂ P₁.witBound))

/-- Exponent bound paired with `majorityPadProg P₁ P₂`. -/
def majorityPadBound (P₁ P₂ : NWordProg) : PolyBound :=
  (P₂.witBound.add P₁.witBound).succ

/-- Exact capacity and strict-majority equivalence for `majorityPadProg P₁ P₂`. -/
theorem majorityPadProg_spec (P₁ P₂ : NWordProg) (x : Word) :
    accCount (majorityPadProg P₁ P₂) x ≤ 2 ^ ((majorityPadBound P₁ P₂).eval x.length) ∧
    (2 * accCount (majorityPadProg P₁ P₂) x > 2 ^ ((majorityPadBound P₁ P₂).eval x.length) ↔
      accCount P₁ x > accCount P₂ x) := by
  set W := (P₂.witBound.add P₁.witBound).eval x.length
  have h1 : accCount P₁ x ≤ 2 ^ W :=
    Nat.le_trans (accCount_le_two_pow_witBound P₁ x)
      (Nat.pow_le_pow_right (by omega) (P₂.witBound.le_add_right P₁.witBound x.length))
  have h2 : accCount P₂ x ≤ 2 ^ W :=
    Nat.le_trans (accCount_le_two_pow_witBound P₂ x)
      (Nat.pow_le_pow_right (by omega) (P₂.witBound.le_add_left P₁.witBound x.length))
  have hacc : accCount (majorityPadProg P₁ P₂) x = accCount P₁ x + (2 ^ W - accCount P₂ x) := rfl
  have hpow : 2 ^ ((majorityPadBound P₁ P₂).eval x.length) = 2 * 2 ^ W := by
    simp only [majorityPadBound, PolyBound.succ_eval, pow_succ, W]
    ring
  rw [hacc, hpow]
  constructor <;> omega

/-- Exact equality characterization of `majorityPadProg`: `accCount = 2^W ↔ accCount P₁ = accCount P₂`. -/
theorem majorityPadProg_eq_half_iff (P₁ P₂ : NWordProg) (x : Word) :
    accCount (majorityPadProg P₁ P₂) x = 2 ^ ((P₂.witBound.add P₁.witBound).eval x.length) ↔
      accCount P₁ x = accCount P₂ x := by
  set W := (P₂.witBound.add P₁.witBound).eval x.length
  have h2 : accCount P₂ x ≤ 2 ^ W :=
    Nat.le_trans (accCount_le_two_pow_witBound P₂ x)
      (Nat.pow_le_pow_right (by omega) (P₂.witBound.le_add_left P₁.witBound x.length))
  change accCount P₁ x + (2 ^ W - accCount P₂ x) = 2 ^ W ↔ accCount P₁ x = accCount P₂ x
  omega

/-! ## Section 5: Adaptive Oracle Programs, Reductions, and Counting Complexity Classes -/

/-- Concrete clocked adaptive polynomial-time deterministic oracle program `P^O`.
Runs `rounds.eval |x|` adaptive oracle rounds starting from `init.eval x`, querying
`O (queryFn.eval (pairWord x state))` and updating `state := stepFn.eval (pairWord (pairWord x state) [ans])`,
and finally deciding acceptance via `acceptFn.eval (pairWord x state)`. -/
structure PolyOracleProg where
  -- Polynomial bound on the number of adaptive oracle rounds.
  rounds : PolyBound
  -- Initial state generator `x ↦ state₀`.
  init : PolyTransducer
  -- Query generator `pairWord x state ↦ q`.
  queryFn : PolyTransducer
  -- State transition `pairWord (pairWord x state) [ans] ↦ state'`.
  stepFn : PolyTransducer
  -- Final decision predicate on `pairWord x finalState`.
  acceptFn : DWordProg
  deriving DecidableEq, Repr

/-- Executes `r` adaptive oracle rounds of `M` against oracle `O`. -/
def PolyOracleProg.runLoop (M : PolyOracleProg) (O : Lang) (x : Word) : ℕ → Word → Word
  | 0, st => st
  | r + 1, st =>
    let q := M.queryFn.eval (pairWord x st)
    let ans := O q
    let st' := M.stepFn.eval (pairWord (pairWord x st) [ans])
    M.runLoop O x r st'

/-- Evaluates a `PolyOracleProg` against oracle `O` on input `x`. -/
def PolyOracleProg.eval (M : PolyOracleProg) (O : Lang) (x : Word) : Bool :=
  let finalSt := M.runLoop O x (M.rounds.eval x.length) (M.init.eval x)
  M.acceptFn.eval (pairWord x finalSt)

/-- Deterministic polynomial-time oracle class `P^O`: languages decided by a `PolyOracleProg`
with access to oracle `O`. -/
def InPOracle (O : Lang) (L : Lang) : Prop :=
  ∃ M : PolyOracleProg, ∀ x : Word, L x = M.eval O x

/-- Non-adaptive polynomial-time truth-table oracle program over `PolyQueryGen`:
queries `Q.eval x` in parallel and evaluates `D` on `pairWord x answers`. -/
structure PolyTTProg where
  -- Parallel query generator.
  queries : PolyQueryGen
  -- Deterministic polynomial-time truth-table evaluator.
  evalPred : DWordProg
  deriving DecidableEq, Repr

/-- Evaluates a `PolyTTProg` against oracle `O`. -/
def PolyTTProg.eval (T : PolyTTProg) (O : Lang) (x : Word) : Bool :=
  T.evalPred.eval (pairWord x ((T.queries.eval x).map O))

/-- Polynomial-time many-one reduction `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : PolyTransducer, ∀ x : Word, A x = B (f.eval x)

/-- Polynomial-time conjunctive truth-table reduction `A ≤_c^p B`. -/
def PolyConjRed (A B : Lang) : Prop :=
  ∃ Q : PolyQueryGen, ∀ x : Word, A x = true ↔ ∀ y ∈ Q.eval x, B y = true

/-- Polynomial-time disjunctive truth-table reduction `A ≤_d^p B`. -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ Q : PolyQueryGen, ∀ x : Word, A x = true ↔ ∃ y ∈ Q.eval x, B y = true

/-- Polynomial-time non-adaptive truth-table reduction `A ≤_{tt}^p B`. -/
def PolyTTRed (A B : Lang) : Prop :=
  ∃ T : PolyTTProg, ∀ x : Word, A x = T.eval B x

/-- Deterministic polynomial time `P`. -/
def InP (L : Lang) : Prop :=
  ∃ D : DWordProg, ∀ x : Word, L x = D.eval x

/-- Nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ M : NWordProg, ∀ x : Word, L x = true ↔ 0 < accCount M x

/-- Co-nondeterministic polynomial time `coNP`. -/
def InCoNP (L : Lang) : Prop :=
  ∃ M : NWordProg, ∀ x : Word, L x = true ↔ accCount M x = 0

/-- Unambiguous polynomial time `UP` (at most `1` accepting path on every input). -/
def InUP (L : Lang) : Prop :=
  ∃ M : NWordProg, (∀ x : Word, accCount M x ≤ 1) ∧ ∀ x : Word, L x = true ↔ 0 < accCount M x

/-- Bounded-ambiguity nondeterministic polynomial time `FewP`
(at most `b(|x|)` accepting paths on every input). -/
def InFewP (L : Lang) : Prop :=
  ∃ (M : NWordProg) (b : PolyBound),
    (∀ x : Word, accCount M x ≤ b.eval x.length) ∧
    ∀ x : Word, L x = true ↔ 0 < accCount M x

/-- Cai–Hemachandra / BGH90 counting class `Few`:
`accCount M x ≤ b(|x|)` and acceptance is determined by a poly-time predicate `R` on `(x, accCount M x)`. -/
def InFew (L : Lang) : Prop :=
  ∃ (M : NWordProg) (b : PolyBound) (R : DWordProg),
    (∀ x : Word, accCount M x ≤ b.eval x.length) ∧
    ∀ x : Word, L x = evalFewPred R (b.eval x.length) x (accCount M x)

/-- Modular counting class `Mod_k P` (`k ≥ 2`): `x ∈ L ↔ ¬ (k ∣ accCount M x)`. -/
def InModKP (k : ℕ) (L : Lang) : Prop :=
  ∃ M : NWordProg, ∀ x : Word, L x = true ↔ ¬ (k ∣ accCount M x)

/-- Parity polynomial time `⊕P` (`Mod_2 P`): `x ∈ L ↔ accCount M x % 2 = 1`. -/
def InParityP (L : Lang) : Prop :=
  ∃ M : NWordProg, ∀ x : Word, L x = true ↔ accCount M x % 2 = 1

/-- Parallel modular-oracle class `Mod_p P^{O[||]}`: a `Mod_p P` base machine `M_base` receives
`pairWord x answers` where `answers = (Q.eval x).map O`. -/
def InModPOracle (p : ℕ) (O : Lang) (L : Lang) : Prop :=
  ∃ (Q : PolyQueryGen) (M_base : NWordProg),
    ∀ x : Word, L x = true ↔ ¬ (p ∣ accCount M_base (pairWord x ((Q.eval x).map O)))

/-- Parallel parity-oracle class `⊕P^{O[||]}`. -/
def InParityPOracle (O : Lang) (L : Lang) : Prop :=
  InModPOracle 2 O L

/-- Exact-counting class `C_=P` (Wagner 1986 / BGH90):
`x ∈ L ↔ accCount M₁ x = accCount M₂ x` for two `NWordProg`s `M₁, M₂`. -/
def InCeqP (L : Lang) : Prop :=
  ∃ M₁ M₂ : NWordProg, ∀ x : Word, L x = true ↔ accCount M₁ x = accCount M₂ x

/-- Complementary exact-counting class `co-C_=P`:
`x ∈ L ↔ accCount M₁ x ≠ accCount M₂ x`. -/
def InCoCeqP (L : Lang) : Prop :=
  ∃ M₁ M₂ : NWordProg, ∀ x : Word, L x = true ↔ accCount M₁ x ≠ accCount M₂ x

/-- Probabilistic polynomial time `PP` (strict majority threshold):
`accCount M x ≤ 2 ^ (q.eval |x|)` and `x ∈ L ↔ 2 * accCount M x > 2 ^ (q.eval |x|)`. -/
def InPP (L : Lang) : Prop :=
  ∃ (M : NWordProg) (q : PolyBound),
    (∀ x : Word, accCount M x ≤ 2 ^ (q.eval x.length)) ∧
    ∀ x : Word, L x = true ↔ 2 * accCount M x > 2 ^ (q.eval x.length)

/-! ### Exact Characterizations & Baseline Inclusions -/

/-- `InParityP L` is identical to `InModKP 2 L`. -/
theorem inParityP_iff_inModKP_two (L : Lang) : InParityP L ↔ InModKP 2 L := by
  constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun x => (hM x).trans ?_⟩
  · omega
  · omega

/-- Equivalent half-threshold characterization of `C_=P`:
`InCeqP L ↔ ∃ M q, (∀ x, accCount M x ≤ 2^(q(|x|)+1)) ∧ (L x ↔ accCount M x = 2^(q(|x|)))`. -/
theorem inCeqP_iff_eq_pow2 (L : Lang) :
    InCeqP L ↔
      ∃ (M : NWordProg) (q : PolyBound),
        (∀ x : Word, accCount M x ≤ 2 ^ (q.succ.eval x.length)) ∧
        ∀ x : Word, L x = true ↔ accCount M x = 2 ^ (q.eval x.length) := by
  constructor
  · rintro ⟨M₁, M₂, hM⟩
    refine ⟨majorityPadProg M₁ M₂, M₂.witBound.add M₁.witBound,
      fun x => (majorityPadProg_spec M₁ M₂ x).1,
      fun x => (hM x).trans (majorityPadProg_eq_half_iff M₁ M₂ x).symm⟩
  · rintro ⟨M, q, _, hM⟩
    refine ⟨M, NWordProg.guess q (DWordProg.const true), fun x => ?_⟩
    have hcount : accCount (NWordProg.guess q (DWordProg.const true)) x = 2 ^ (q.eval x.length) := by
      simp [accCount, DWordProg.eval, BinVec, Fintype.card_pi, Fintype.card_bool]
    rw [hcount]
    exact hM x

/-- Equivalent gap-comparison characterization of `PP`:
`InPP L ↔ ∃ P₁ P₂ : NWordProg, ∀ x, L x = true ↔ accCount P₁ x > accCount P₂ x`. -/
theorem inPP_iff_gt (L : Lang) :
    InPP L ↔ ∃ P₁ P₂ : NWordProg, ∀ x : Word, L x = true ↔ accCount P₁ x > accCount P₂ x := by
  constructor
  · rintro ⟨M, q, _, hM⟩
    refine ⟨compMulProg (compConstProg 2) M, NWordProg.guess q (DWordProg.const true), fun x => ?_⟩
    have hcount : accCount (NWordProg.guess q (DWordProg.const true)) x = 2 ^ (q.eval x.length) := by
      simp [accCount, DWordProg.eval, BinVec, Fintype.card_pi, Fintype.card_bool]
    simp only [accCount_compMulProg, accCount_compConstProg, hcount]
    exact hM x
  · rintro ⟨P₁, P₂, hP⟩
    refine ⟨majorityPadProg P₁ P₂, majorityPadBound P₁ P₂,
      fun x => (majorityPadProg_spec P₁ P₂ x).1,
      fun x => (hP x).trans (majorityPadProg_spec P₁ P₂ x).2.symm⟩

/-- `PP` is closed under complement. -/
theorem inPP_compl {L : Lang} (hL : InPP L) : InPP (fun x => !L x) := by
  rw [inPP_iff_gt] at hL ⊢
  rcases hL with ⟨P₁, P₂, hP⟩
  refine ⟨compAddProg P₂ (compConstProg 1), P₁, fun x => ?_⟩
  simp only [accCount_compAddProg, accCount_compConstProg, Bool.not_eq_true']
  have hx := hP x
  cases h : L x
  · rw [h] at hx
    simp only [Bool.false_eq_true, false_iff, true_iff] at hx ⊢
    omega
  · rw [h] at hx
    simp only [true_iff, Bool.true_eq_false, false_iff] at hx ⊢
    omega

/-- `P ⊆ UP`. -/
theorem inP_subset_inUP {L : Lang} (hL : InP L) : InUP L := by
  rcases hL with ⟨D, hD⟩
  refine ⟨NWordProg.det D, fun x => by simp [accCount]; split_ifs <;> omega, fun x => ?_⟩
  rw [hD x]
  simp only [accCount]
  by_cases h : D.eval x = true <;> simp [h]

/-- `UP ⊆ FewP`. -/
theorem inUP_subset_inFewP {L : Lang} (hL : InUP L) : InFewP L := by
  rcases hL with ⟨M, h1, hacc⟩
  exact ⟨M, PolyBound.const 1, fun x => by simpa using h1 x, hacc⟩

/-- `FewP ⊆ Few`. -/
theorem inFewP_subset_inFew {L : Lang} (hL : InFewP L) : InFew L := by
  rcases hL with ⟨M, b, hb, hacc⟩
  refine ⟨M, b, DWordProg.mapInput PolyTransducer.snd DWordProg.anyBitTrue, hb, fun x => ?_⟩
  have hany : ∀ w : Word, w.any id = true ↔ 0 < bitsToNat w := by
    intro w
    induction w with
    | nil => simp [bitsToNat]
    | cons bit bs ih =>
      simp only [List.any_cons, id_eq, Bool.or_eq_true, bitsToNat]
      cases bit
      · simp only [Bool.false_eq_true, false_or, ↓reduceIte, zero_add]
        constructor
        · intro h; have := ih.mp h; omega
        · intro h; exact ih.mpr (by omega)
      · simp
  have hlt : accCount M x < 2 ^ (b.eval x.length + 1) :=
    Nat.lt_of_le_of_lt (hb x)
      (Nat.lt_of_le_of_lt (nat_le_two_pow _) (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hpred : evalFewPred (DWordProg.mapInput PolyTransducer.snd DWordProg.anyBitTrue)
      (b.eval x.length) x (accCount M x) = true ↔ 0 < accCount M x := by
    simp only [evalFewPred, DWordProg.eval, PolyTransducer.eval, sndWord_pairWord]
    rw [hany, bitsToNat_natToBits_of_lt hlt]
  cases hLx : L x <;> cases hR : evalFewPred
      (DWordProg.mapInput PolyTransducer.snd DWordProg.anyBitTrue)
      (b.eval x.length) x (accCount M x)
  · rfl
  · exfalso
    have h1 := hpred.mp hR
    have h2 := (hacc x).mpr h1
    rw [hLx] at h2
    exact Bool.noConfusion h2
  · exfalso
    have h1 := (hacc x).mp hLx
    have h2 := hpred.mpr h1
    rw [hR] at h2
    exact Bool.noConfusion h2
  · rfl

/-- `FewP ⊆ NP`. -/
theorem inFewP_subset_inNP {L : Lang} (hL : InFewP L) : InNP L := by
  rcases hL with ⟨M, _, _, hacc⟩
  exact ⟨M, hacc⟩

/-- `NP ⊆ PP`. -/
theorem inNP_subset_inPP {L : Lang} (hL : InNP L) : InPP L := by
  rw [inPP_iff_gt]
  rcases hL with ⟨M, hM⟩
  exact ⟨M, compConstProg 0, fun x => by simpa [accCount_compConstProg] using hM x⟩

/-- `coNP ⊆ C_=P`. -/
theorem inCoNP_subset_inCeqP {L : Lang} (hL : InCoNP L) : InCeqP L := by
  rcases hL with ⟨M, hM⟩
  exact ⟨M, compConstProg 0, fun x => by simpa [accCount_compConstProg] using hM x⟩

/-- `NP ⊆ co-C_=P`. -/
theorem inNP_subset_inCoCeqP {L : Lang} (hL : InNP L) : InCoCeqP L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨M, compConstProg 0, fun x => (hM x).trans ?_⟩
  simp only [accCount_compConstProg]
  omega

/-- `L ∈ C_=P` iff its complement lies in `co-C_=P`. -/
theorem inCeqP_compl_iff_inCoCeqP (L : Lang) : InCeqP (fun x => !L x) ↔ InCoCeqP L := by
  constructor <;> rintro ⟨M₁, M₂, hM⟩ <;> refine ⟨M₁, M₂, fun x => ?_⟩
  · have hx := hM x
    cases h : L x <;> simp_all
  · have hx := hM x
    cases h : L x <;> simp_all

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L :=
  inFewP_subset_inNP (inUP_subset_inFewP (inP_subset_inUP hL))

/-- `P ⊆ coNP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L := by
  rcases hL with ⟨D, hD⟩
  refine ⟨NWordProg.det (DWordProg.not D), fun x => ?_⟩
  rw [hD x]
  simp only [accCount, DWordProg.eval]
  by_cases h : D.eval x = true <;> simp [h]

end PNP.BGH90
