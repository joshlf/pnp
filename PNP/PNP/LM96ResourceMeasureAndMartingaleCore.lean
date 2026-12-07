/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Resource-Bounded `p`-Measure, Exact Rational Martingales, and Clocked Machine Core

This module establishes the foundational computational model and exact rational resource-bounded
measure theory required for the formalization of Jack H. Lutz and Elvira Mayordomo,
*"Cook versus Karp–Levin: Separating completeness notions if `NP` is not small"*
(*Theoretical Computer Science* **164**(1–2):141–163, 1996,
`doi:10.1016/0304-3975(95)00189-1`).

## Main Components

1. **Binary Words, Self-Delimiting Pairing, Word Lists, and Lexicographic Enumeration (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `unary`/`parseUnary`, `pairWord`/`unpairWord`,
     `encodeWordList`/`decodeWordList`, LSB-first `bitsToNat`/`natToBits`, and exact slice
     enumerations `wordsOfLen` / `wordsOfLenLE`.
   - Bijective standard length-lexicographic enumeration `lexIndex`/`lexWord`, strict order
     `lexOrder`, exact power-of-two index bounds, adjacent-extension laws
     `lexIndex (x ++ [false]) = 2 * lexIndex x + 1` and
     `lexIndex (x ++ [true]) = 2 * lexIndex x + 2`, and characteristic prefixes `charPrefix A k`.
2. **Concrete Bit-Charged Clocked Machine (`WordProg`) and Universal Simulation (`Section 2`):**
   - Concrete syntactic language `WordProg` with bit-charged unary and binary primitives,
     bounded counting loops (`loopCount`), oracle queries (`oracleQuery`), and step-charged
     oracle-free universal simulation (`simProg`) via Cantor Gödel numbering
     `encodeProg`/`decodeProg`.
   - Verified fuel monotonicity, output-length bounds, scope-closedness, and oracle independence.
3. **Concrete Complexity Classes (`PolyFn`, `InP`, `InNP`, `InE`, `InNE`) and Reducibilities (`Section 3`):**
   - Composable `PolyFn` combinator algebra including bounded iteration (`PolyFn.loopNat`) and
     exponential-padding lifting (`InE_of_PolyFn_expPad`, `InNE_of_PolyFn_expPad`).
   - Concrete universal bounded nondeterministic halting language `npUnivLang`, proved to lie in
     `InNP ∩ InE` and to be `≤_m^p`-hard for `InNP`.
   - Concrete polynomial-time many-one (`PolyManyOneRed`), truth-table (`PolyTTRed`), and Turing
     (`PolyTuringRed`) reducibilities with exact completeness predicates.
4. **Exact Rational Martingales (`RatCode`, `RatMartingale`) and `p`-Measure Zero (`Section 4`):**
   - Exact nonnegative rational representation `RatCode` (`num / (denPred + 1) ∈ ℚ`), exact
     conservation over `k`-bit extensions (`∑_{|y|=k} d (w ++ y) = 2^k * d w`), multiplicative
     gambling strategies (`martingaleOfStrategy`), and `HasPMeasureZero`.
5. **Lutz Measure Machinery, Conservation, and `P ≠ NP ∧ E ≠ NE` (`Section 5`):**
   - Closure of `HasPMeasureZero` under subsets, finite unions, uniform `p`-unions
     (`hasPMeasureZero_pUnion` via exact delayed martingales), and constructive Borel–Cantelli
     (`hasPMeasureZero_borelCantelli`).
   - Measure conservation (`not_hasPMeasureZero_inE` via `E`-diagonalization `diagLang`),
     singleton `E`-nullity (`hasPMeasureZero_singleton_of_inE`), `hasPMeasureZero_inP`, and the
     consequence `¬ HasPMeasureZero InNP → (∃ L, InNP L ∧ ¬ InP L) ∧ (∃ L, InNE L ∧ ¬ InE L)`.
-/

set_option autoImplicit false

namespace PNP.LM96ResourceMeasureAndMartingaleCore

/-! ## Section 1: Binary Words, Pairing, Lists, Nat-Bits, and Lexicographic Enumeration -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Empty (all-`false`) oracle language used for oracle-free evaluation. -/
def emptyOracle : Lang := fun _ => false

/-- Leading-bit truthiness convention for Boolean outputs encoded as words. -/
def isTrueHead : Word → Bool
  | true :: _ => true
  | _ => false

/-- `isTrueHead` on a single-bit word `[b]` returns `b`. -/
@[simp] theorem isTrueHead_singleton (b : Bool) : isTrueHead [b] = b := by cases b <;> rfl

/-- Self-delimiting unary prefix: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]; rfl

/-- `parseUnary` recovers `(n, [])` from `unary n`. -/
@[simp] theorem parseUnary_unary (n : Nat) : parseUnary (unary n) = some (n, []) := by
  simpa using parseUnary_append n []

/-- Any word parsed by `parseUnary` has canonical form `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false => simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) : (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- `pairWord x y` is never empty. -/
@[simp] theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h; have hl := pairWord_length x y; rw [h] at hl; simp at hl

/-- Inverse of `pairWord`, returning `none` on malformed inputs. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Round-trip law: `unpairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_append]; simp

/-- Soundness of `unpairWord`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) : xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩; simp only [hp] at h; split at h
      · rename_i hle; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
        rw [parseUnary_sound hp, pairWord, htake, List.append_assoc, List.take_append_drop]
      · simp at h

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- First projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def fstWord (xs : Word) : Word := match unpairWord xs with | none => [] | some p => p.1

/-- Second projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def sndWord (xs : Word) : Word := match unpairWord xs with | none => [] | some p => p.2

/-- First projection on `pairWord x y`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by simp [fstWord]

/-- Second projection on `pairWord x y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord; cases hu : unpairWord xs with
  | none => simp | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord; cases hu : unpairWord xs with
  | none => simp | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- LSB-first binary decoding of a word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- LSB-first binary encoding of a natural number into a minimal word. -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Round-trip law: `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          rw [natToBits, bitsToNat,
            ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Upper bound `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- Bit-length bound: `n < 2 ^ k → (natToBits n).length ≤ k`. -/
theorem natToBits_length_le_of_lt {n k : Nat} (h : n < 2 ^ k) :
    (natToBits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by simp at h; omega
      subst this; simp [natToBits]
  | succ k ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have hdiv : (m + 1) / 2 < 2 ^ k := by
            rw [Nat.pow_succ] at h; omega
          have := ih hdiv; omega

/-- Bit-length of `natToBits n` is at most `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          omega

/-- Exact bit-length bound for `natToBits (bitsToNat w)`: at most `w.length`. -/
theorem natToBits_bitsToNat_length_le (w : Word) :
    (natToBits (bitsToNat w)).length ≤ w.length :=
  natToBits_length_le_of_lt (bitsToNat_lt_two_pow w)

/-- Bit-length bound for `natToBits (bitsToNat w + 1)`: at most `w.length + 1`. -/
theorem natToBits_succ_length_le (w : Word) :
    (natToBits (bitsToNat w + 1)).length ≤ w.length + 1 := by
  apply natToBits_length_le_of_lt
  have h := bitsToNat_lt_two_pow w
  have hp : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  rw [Nat.pow_succ]; omega

/-- Bit-length bound for `natToBits (bitsToNat u + bitsToNat v)`. -/
theorem natToBits_add_length_le (u v : Word) :
    (natToBits (bitsToNat u + bitsToNat v)).length ≤ max u.length v.length + 1 := by
  apply natToBits_length_le_of_lt
  have hu : bitsToNat u < 2 ^ max u.length v.length :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow u) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hv : bitsToNat v < 2 ^ max u.length v.length :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow v) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [Nat.pow_succ]; omega

/-- Bit-length bound for `natToBits (bitsToNat u * bitsToNat v)`. -/
theorem natToBits_mul_length_le (u v : Word) :
    (natToBits (bitsToNat u * bitsToNat v)).length ≤ u.length + v.length := by
  apply natToBits_length_le_of_lt
  have hu := bitsToNat_lt_two_pow u
  have hv := bitsToNat_lt_two_pow v
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul'' hu hv

/-- Bit-length bound for `natToBits (bitsToNat u * 2 ^ k)`. -/
theorem natToBits_shiftL_length_le (u : Word) (k : Nat) :
    (natToBits (bitsToNat u * 2 ^ k)).length ≤ u.length + k := by
  apply natToBits_length_le_of_lt
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (bitsToNat_lt_two_pow u) (Nat.two_pow_pos k)

/-- Bijective `Nat` encoding of a binary word for Gödel numbering of syntax trees. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Left inverse of `encodeWordNat`. -/
def decodeWordNat : Nat → Word
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      (p.1 != 0) :: decodeWordNat p.2
termination_by n => n
decreasing_by
  have := Nat.unpair_right_le n; omega

/-- Round-trip law: `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) :
    decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => simp [encodeWordNat, decodeWordNat]
  | cons b bs ih =>
      rw [encodeWordNat, decodeWordNat]; simp only [Nat.unpair_pair]
      cases b <;> simp [ih]

/-- Exact finite enumeration of all `2 ^ n` binary words of length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has length `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsOfLen, ih, Nat.pow_succ]; omega

/-- Membership in `wordsOfLen n` is equivalent to having length `n`. -/
theorem mem_wordsOfLen_iff (n : Nat) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      cases w with
      | nil => simp [wordsOfLen]
      | cons b bs =>
          cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` has no duplicate words. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      simp only [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      simp at hxy

/-- Exact finite enumeration of all binary words of length `≤ m`. -/
def wordsOfLenLE : Nat → List Word
  | 0 => wordsOfLen 0
  | m + 1 => wordsOfLenLE m ++ wordsOfLen (m + 1)

/-- Membership in `wordsOfLenLE m` is equivalent to having length `≤ m`. -/
theorem mem_wordsOfLenLE_iff (m : Nat) (w : Word) : w ∈ wordsOfLenLE m ↔ w.length ≤ m := by
  induction m with
  | zero => simp [wordsOfLenLE, mem_wordsOfLen_iff]
  | succ m ih =>
      simp only [wordsOfLenLE, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- `wordsOfLenLE m` has no duplicate words. -/
theorem wordsOfLenLE_nodup (m : Nat) : (wordsOfLenLE m).Nodup := by
  induction m with
  | zero => exact wordsOfLen_nodup 0
  | succ m ih =>
      rw [wordsOfLenLE, List.nodup_append]
      refine ⟨ih, wordsOfLen_nodup (m + 1), ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := (mem_wordsOfLenLE_iff m x).mp hx
      have h2 := (mem_wordsOfLen_iff (m + 1) x).mp hy
      omega

/-- Accumulator helper for bijective standard length-lexicographic indexing. -/
def lexIndexAux : Nat → Word → Nat
  | acc, [] => acc
  | acc, b :: bs => lexIndexAux (2 * acc + (if b then 2 else 1)) bs

/-- Standard bijective length-lexicographic index of a binary word (`[] ↦ 0`, `[false] ↦ 1`,
`[true] ↦ 2`, `[false, false] ↦ 3`, ...). -/
def lexIndex (w : Word) : Nat := lexIndexAux 0 w

private theorem lexIndexAux_append (acc : Nat) (u v : Word) :
    lexIndexAux acc (u ++ v) = lexIndexAux (lexIndexAux acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons b bs ih => simp [lexIndexAux, ih]

/-- Appending a single bit `b` shifts `lexIndex` to `2 * lexIndex w + (if b then 2 else 1)`. -/
@[simp] theorem lexIndex_append_singleton (w : Word) (b : Bool) :
    lexIndex (w ++ [b]) = 2 * lexIndex w + (if b then 2 else 1) := by
  unfold lexIndex; rw [lexIndexAux_append]; rfl

/-- Appending `false` gives index `2 * lexIndex w + 1`. -/
@[simp] theorem lexIndex_append_false (w : Word) : lexIndex (w ++ [false]) = 2 * lexIndex w + 1 := by simp

/-- Appending `true` gives index `2 * lexIndex w + 2`. -/
@[simp] theorem lexIndex_append_true (w : Word) : lexIndex (w ++ [true]) = 2 * lexIndex w + 2 := by simp

/-- Inverse of `lexIndex`, mapping `n : Nat` to the `n`-th word in length-lexicographic order. -/
def lexWord : Nat → Word
  | 0 => [] | n + 1 => lexWord (n / 2) ++ [n % 2 == 1]
termination_by n => n

/-- Round-trip law: `lexIndex (lexWord n) = n`. -/
@[simp] theorem lexIndex_lexWord (n : Nat) : lexIndex (lexWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [lexWord, lexIndex, lexIndexAux]
      | succ m =>
          rw [lexWord, lexIndex_append_singleton, ih (m / 2) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> (simp [hm]; omega)

/-- Round-trip law: `lexWord (lexIndex w) = w`. -/
@[simp] theorem lexWord_lexIndex (w : Word) : lexWord (lexIndex w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [lexWord, lexIndex, lexIndexAux]
  | append_singleton u b ih =>
      cases b with
      | false =>
          rw [lexIndex_append_false, lexWord]
          simp [show (2 * lexIndex u) / 2 = lexIndex u by omega, show (2 * lexIndex u) % 2 = 0 by omega, ih]
      | true =>
          rw [lexIndex_append_true]; change lexWord ((2 * lexIndex u + 1) + 1) = u ++ [true]; rw [lexWord]
          simp [show (2 * lexIndex u + 1) / 2 = lexIndex u by omega,
            show (2 * lexIndex u + 1) % 2 = 1 by omega, ih]

/-- Injectivity of `lexIndex`. -/
theorem lexIndex_injective {u v : Word} (h : lexIndex u = lexIndex v) : u = v := by
  have := congrArg lexWord h; simpa using this

/-- Exact exponential bounds relating word length and `lexIndex`. -/
theorem lexIndex_bounds (w : Word) :
    2 ^ w.length ≤ lexIndex w + 1 ∧ lexIndex w + 1 < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [lexIndex, lexIndexAux]
  | append_singleton u b ih =>
      rw [lexIndex_append_singleton, List.length_append, List.length_singleton]
      rcases ih with ⟨h1, h2⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_succ] <;> omega

/-- Exact length bound for `lexWord n`: `2 ^ (lexWord n).length ≤ n + 1`. -/
theorem two_pow_lexWord_length_le (n : Nat) : 2 ^ (lexWord n).length ≤ n + 1 := by
  have h := (lexIndex_bounds (lexWord n)).1; rwa [lexIndex_lexWord] at h

/-- Strict upper bound `n + 1 < 2 ^ ((lexWord n).length + 1)`. -/
theorem lt_two_pow_lexWord_length_succ (n : Nat) : n + 1 < 2 ^ ((lexWord n).length + 1) := by
  have h := (lexIndex_bounds (lexWord n)).2; rwa [lexIndex_lexWord] at h

/-- Bit-length of `natToBits (lexIndex w)` is at most `w.length + 1`. -/
theorem natToBits_lexIndex_length_le (w : Word) : (natToBits (lexIndex w)).length ≤ w.length + 1 := by
  apply natToBits_length_le_of_lt; have h := (lexIndex_bounds w).2; omega

/-- Length of `lexWord (bitsToNat w)` is at most `w.length`. -/
theorem lexWord_bitsToNat_length_le (w : Word) : (lexWord (bitsToNat w)).length ≤ w.length := by
  have h1 := two_pow_lexWord_length_le (bitsToNat w); have h2 := bitsToNat_lt_two_pow w
  by_contra hgt
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (lexWord (bitsToNat w)).length :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hpow; have : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow; omega

/-- Standard strict length-lexicographic order on binary words. -/
def lexOrder (u v : Word) : Prop := lexIndex u < lexIndex v

/-- Strictly shorter words always precede strictly longer words in `lexOrder`. -/
theorem lexIndex_lt_of_length_lt {u v : Word} (h : u.length < v.length) : lexIndex u < lexIndex v := by
  have hu := (lexIndex_bounds u).2; have hv := (lexIndex_bounds v).1
  have hp : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) h; omega

/-- Length monotonicity of `lexOrder`: `lexIndex u ≤ lexIndex v → u.length ≤ v.length`. -/
theorem length_le_of_lexIndex_le {u v : Word} (h : lexIndex u ≤ lexIndex v) : u.length ≤ v.length := by
  by_contra hgt; have := lexIndex_lt_of_length_lt (u := v) (v := u) (by omega); omega

/-- Characteristic prefix of length `k` of a language `A` in standard lexicographic order. -/
def charPrefix (A : Lang) (k : Nat) : Word := (List.range k).map fun i => A (lexWord i)

/-- Length of `charPrefix A k` is `k`. -/
@[simp] theorem charPrefix_length (A : Lang) (k : Nat) : (charPrefix A k).length = k := by simp [charPrefix]

/-- `charPrefix A 0 = []`. -/
@[simp] theorem charPrefix_zero (A : Lang) : charPrefix A 0 = [] := rfl

/-- Step recurrence for `charPrefix`: `charPrefix A (k + 1) = charPrefix A k ++ [A (lexWord k)]`. -/
theorem charPrefix_succ (A : Lang) (k : Nat) : charPrefix A (k + 1) = charPrefix A k ++ [A (lexWord k)] := by
  simp [charPrefix, List.range_succ]

/-- Taking the first `m` bits of `charPrefix A k` (for `m ≤ k`) yields `charPrefix A m`. -/
theorem charPrefix_take (A : Lang) {m k : Nat} (h : m ≤ k) : (charPrefix A k).take m = charPrefix A m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i _ _; simp [charPrefix]

/-- Bit `i` of `charPrefix A k` (for `i < k`) is `A (lexWord i)`. -/
theorem charPrefix_getElem? (A : Lang) {i k : Nat} (h : i < k) :
    (charPrefix A k)[i]? = some (A (lexWord i)) := by simp [charPrefix, List.getElem?_range h]

/-- Bit `lexIndex w` of `charPrefix A k` (for `lexIndex w < k`) is `A w`. -/
theorem charPrefix_getElem?_lexIndex (A : Lang) {w : Word} {k : Nat} (h : lexIndex w < k) :
    (charPrefix A k)[lexIndex w]? = some (A w) := by rw [charPrefix_getElem? A h, lexWord_lexIndex]

/-! ## Section 2: Concrete Bit-Charged Clocked Machine (`WordProg`) and Universal Simulation -/

/-- Unary bit-word primitive operations of `WordProg`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | fstW
  | sndW
  | lenUnary
  | lexIndexW
  | lexWordW
  | isAllTrue
  | dropLast
  | lastBit
  | incBits
  | decBits
  deriving DecidableEq, Repr

/-- Semantics of unary primitives on binary words. -/
def evalUnaryOp : UnaryOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .lenUnary, v => unary v.length
  | .lexIndexW, v => natToBits (lexIndex v)
  | .lexWordW, v => lexWord (bitsToNat v)
  | .isAllTrue, v => [v.all id]
  | .dropLast, v => v.dropLast
  | .lastBit, v => match v.getLast? with | none => [] | some b => [b]
  | .incBits, v => natToBits (bitsToNat v + 1)
  | .decBits, v => natToBits (bitsToNat v - 1)

/-- Explicit bit-level step cost of unary primitives beyond the `1`-step dispatch charge. -/
def unaryOpCost (_op : UnaryOp) (v : Word) : Nat := v.length

/-- Every unary primitive increases word length by at most `1`. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ => simp [evalUnaryOp]
  | headBit => cases v <;> simp [evalUnaryOp]
  | tailW => cases v with
      | nil => simp [evalUnaryOp]
      | cons _ _ => simp [evalUnaryOp]; omega
  | isNil => simp [evalUnaryOp]
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp]; omega
  | lenUnary => simp [evalUnaryOp]
  | lexIndexW => exact natToBits_lexIndex_length_le v
  | lexWordW => have := lexWord_bitsToNat_length_le v; simp [evalUnaryOp]; omega
  | isAllTrue => simp [evalUnaryOp]
  | dropLast => simp [evalUnaryOp]; omega
  | lastBit => cases h : v.getLast? <;> simp [evalUnaryOp, h]
  | incBits => exact natToBits_succ_length_le v
  | decBits =>
      apply le_trans (natToBits_length_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ 1)
        (bitsToNat_lt_two_pow v))) (Nat.le_succ _)

/-- Binary bit-word primitive operations of `WordProg`. -/
inductive BinOp : Type where
  | eqWord
  | appendW
  | pairW
  | nthBit
  | takeBits
  | ltNat
  | addNat
  | subNat
  | mulNat
  | shiftL
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .nthBit, v₁, v₂ => match v₁[bitsToNat v₂]? with | none => [] | some b => [b]
  | .takeBits, v₁, v₂ => v₁.take (bitsToNat v₂)
  | .ltNat, v₁, v₂ => [decide (bitsToNat v₁ < bitsToNat v₂)]
  | .addNat, v₁, v₂ => natToBits (bitsToNat v₁ + bitsToNat v₂)
  | .subNat, v₁, v₂ => natToBits (bitsToNat v₁ - bitsToNat v₂)
  | .mulNat, v₁, v₂ => natToBits (bitsToNat v₁ * bitsToNat v₂)
  | .shiftL, v₁, v₂ => natToBits (bitsToNat v₁ * 2 ^ v₂.length)

/-- Explicit bit-level step cost of binary primitives beyond the `1`-step dispatch charge. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length
  | .nthBit, v₁, v₂ => v₁.length + v₂.length
  | .takeBits, v₁, v₂ => v₁.length + v₂.length
  | .ltNat, v₁, v₂ => v₁.length + v₂.length
  | .addNat, v₁, v₂ => v₁.length + v₂.length
  | .subNat, v₁, v₂ => v₁.length + v₂.length
  | .mulNat, v₁, v₂ => (v₁.length + 1) * (v₂.length + 1)
  | .shiftL, v₁, v₂ => v₁.length + v₂.length

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op with
  | eqWord => simp [evalBinOp, binOpCost]
  | appendW => simp [evalBinOp, binOpCost]
  | pairW => simp [evalBinOp, binOpCost]
  | nthBit => cases h : v₁[bitsToNat v₂]? <;> simp [evalBinOp, binOpCost, h]
  | takeBits => simp [evalBinOp, binOpCost]; omega
  | ltNat => simp [evalBinOp, binOpCost]
  | addNat =>
      have := natToBits_add_length_le v₁ v₂
      simp only [evalBinOp, binOpCost]; omega
  | subNat =>
      have := natToBits_length_le_of_lt (lt_of_le_of_lt (Nat.sub_le (bitsToNat v₁) (bitsToNat v₂))
        (bitsToNat_lt_two_pow v₁))
      simp only [evalBinOp, binOpCost]; omega
  | mulNat =>
      have h1 := natToBits_mul_length_le v₁ v₂
      simp only [evalBinOp, binOpCost]
      nlinarith
  | shiftL =>
      have := natToBits_shiftL_length_le v₁ v₂.length
      simp only [evalBinOp, binOpCost]; omega

/-- Concrete syntactic clocked oracle word-machine program over binary strings.
Every instruction carries an explicit bit-level step cost in `evalProg`, `loopCount` iterates
over indices `0, ..., cnt.length - 1`, `oracleQuery` queries the oracle `O`, and `simProg`
executes a step-charged oracle-free universal simulation with unary budget `bud.length`. -/
inductive WordProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : WordProg)
  | binary (op : BinOp) (e₁ e₂ : WordProg)
  | ite (c t f : WordProg)
  | letE (v body : WordProg)
  | loopCount (cnt init step : WordProg)
  | oracleQuery (q : WordProg)
  | simProg (codeE argE budE : WordProg)
  deriving DecidableEq, Repr

/-- Syntactic predicate asserting that a `WordProg` contains no `oracleQuery` instruction. -/
def OracleFree : WordProg → Bool
  | .var _ => true
  | .const _ => true
  | .unary _ e => OracleFree e
  | .binary _ e₁ e₂ => OracleFree e₁ && OracleFree e₂
  | .ite c t f => OracleFree c && OracleFree t && OracleFree f
  | .letE v b => OracleFree v && OracleFree b
  | .loopCount c i s => OracleFree c && OracleFree i && OracleFree s
  | .oracleQuery _ => false
  | .simProg c a b => OracleFree c && OracleFree a && OracleFree b

/-- Syntactic scope-closedness predicate: every variable index referenced is `< depth`. -/
def ClosedAt : Nat → WordProg → Bool
  | d, .var idx => decide (idx < d)
  | _, .const _ => true
  | d, .unary _ e => ClosedAt d e
  | d, .binary _ e₁ e₂ => ClosedAt d e₁ && ClosedAt d e₂
  | d, .ite c t f => ClosedAt d c && ClosedAt d t && ClosedAt d f
  | d, .letE v b => ClosedAt d v && ClosedAt (d + 1) b
  | d, .loopCount c i s => ClosedAt d c && ClosedAt d i && ClosedAt (d + 2) s
  | d, .oracleQuery q => ClosedAt d q
  | d, .simProg c a b => ClosedAt d c && ClosedAt d a && ClosedAt d b

/-- Numeric encoding of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0 | .consBit true => 1 | .headBit => 2 | .tailW => 3 | .isNil => 4
  | .fstW => 5 | .sndW => 6 | .lenUnary => 7 | .lexIndexW => 8 | .lexWordW => 9
  | .isAllTrue => 10 | .dropLast => 11 | .lastBit => 12 | .incBits => 13 | .decBits => 14

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false | 1 => .consBit true | 2 => .headBit | 3 => .tailW | 4 => .isNil
  | 5 => .fstW | 6 => .sndW | 7 => .lenUnary | 8 => .lexIndexW | 9 => .lexWordW
  | 10 => .isAllTrue | 11 => .dropLast | 12 => .lastBit | 13 => .incBits | _ => .decBits

/-- Round-trip law for `UnaryOp`. -/
@[simp] theorem decodeUnaryOp_encode (op : UnaryOp) : decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with | consBit b => cases b <;> rfl | _ => rfl

/-- Numeric encoding of `BinOp`. -/
def encodeBinOp : BinOp → Nat
  | .eqWord => 0 | .appendW => 1 | .pairW => 2 | .nthBit => 3 | .takeBits => 4
  | .ltNat => 5 | .addNat => 6 | .subNat => 7 | .mulNat => 8 | .shiftL => 9

/-- Left inverse of `encodeBinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqWord | 1 => .appendW | 2 => .pairW | 3 => .nthBit | 4 => .takeBits
  | 5 => .ltNat | 6 => .addNat | 7 => .subNat | 8 => .mulNat | _ => .shiftL

/-- Round-trip law for `BinOp`. -/
@[simp] theorem decodeBinOp_encode (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Effective Gödel numbering `encodeProg : WordProg → Nat` via Cantor pairing. -/
def encodeProg : WordProg → Nat
  | .var idx => Nat.pair 0 idx
  | .const w => Nat.pair 1 (encodeWordNat w)
  | .unary op e => Nat.pair 2 (Nat.pair (encodeUnaryOp op) (encodeProg e))
  | .binary op e₁ e₂ =>
      Nat.pair 3 (Nat.pair (encodeBinOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)))
  | .ite c t f => Nat.pair 4 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)))
  | .letE v body => Nat.pair 5 (Nat.pair (encodeProg v) (encodeProg body))
  | .loopCount c i s =>
      Nat.pair 6 (Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg s)))
  | .oracleQuery q => Nat.pair 7 (encodeProg q)
  | .simProg c a b =>
      Nat.pair 8 (Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b)))

private theorem unpair_right_lt_of_left_pos {n : Nat} (h : 0 < (Nat.unpair n).1) :
    (Nat.unpair n).2 < n := by
  have heq : Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 = n := Nat.pair_unpair n
  rcases hpair : Nat.unpair n with ⟨a, b⟩
  rw [hpair] at h heq
  dsimp only at h heq ⊢
  rw [← heq]; unfold Nat.pair
  split_ifs with hlt
  · have : 1 ≤ a := h; have : 1 ≤ b := by omega
    nlinarith
  · have : 1 ≤ a := h; nlinarith

/-- Total effective decoder inverting `encodeProg` on every `n : Nat`. -/
def decodeProg (n : Nat) : WordProg :=
  let tag := (Nat.unpair n).1
  let pay := (Nat.unpair n).2
  if _h0 : tag = 0 then .var pay
  else if _h1 : tag = 1 then .const (decodeWordNat pay)
  else if _h2 : tag = 2 then .unary (decodeUnaryOp (Nat.unpair pay).1) (decodeProg (Nat.unpair pay).2)
  else if _h3 : tag = 3 then
    let r := (Nat.unpair pay).2
    .binary (decodeBinOp (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if _h4 : tag = 4 then
    let r := (Nat.unpair pay).2
    .ite (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if _h5 : tag = 5 then .letE (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair pay).2)
  else if _h6 : tag = 6 then
    let r := (Nat.unpair pay).2
    .loopCount (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if _h7 : tag = 7 then .oracleQuery (decodeProg pay)
  else
    let r := (Nat.unpair pay).2
    .simProg (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
termination_by n
decreasing_by
  all_goals
    have hlt := unpair_right_lt_of_left_pos (n := n) (by omega)
    have hl1 := Nat.unpair_left_le (Nat.unpair n).2
    have hr1 := Nat.unpair_right_le (Nat.unpair n).2
    have hl2 := Nat.unpair_left_le (Nat.unpair (Nat.unpair n).2).2
    have hr2 := Nat.unpair_right_le (Nat.unpair (Nat.unpair n).2).2
    omega

/-- Round-trip Gödel decoding law: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : WordProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | var idx => rw [encodeProg, decodeProg]; simp
  | const w => rw [encodeProg, decodeProg]; simp
  | unary op e ih => rw [encodeProg, decodeProg]; simp [ih]
  | binary op e₁ e₂ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [ih₁, ih₂]
  | ite c t f ihc iht ihf => rw [encodeProg, decodeProg]; simp [ihc, iht, ihf]
  | letE v b ihv ihb => rw [encodeProg, decodeProg]; simp [ihv, ihb]
  | loopCount c i s ihc ihi ihs => rw [encodeProg, decodeProg]; simp [ihc, ihi, ihs]
  | oracleQuery q ih => rw [encodeProg, decodeProg]; simp [ih]
  | simProg c a b ihc iha ihb => rw [encodeProg, decodeProg]; simp [ihc, iha, ihb]

/-- Maximum bit-length of words stored in an evaluation environment. -/
def envMax : List Word → Nat
  | [] => 0
  | w :: env => max w.length (envMax env)

/-- Environment lookup never exceeds `envMax`. -/
theorem env_getD_length_le (env : List Word) (idx : Nat) :
    (env.getD idx []).length ≤ envMax env := by
  induction env generalizing idx with
  | nil => simp [envMax]
  | cons w env ih =>
      cases idx with
      | zero => simp [envMax]
      | succ i =>
          have := ih i
          simp only [List.getD_cons_succ, envMax]
          omega

mutual
/-- Concrete bit-charged, fuel-bounded evaluator for `WordProg`.
Returns `some (value, remainingFuel)` on termination within `fuel` steps, or `none` on timeout. -/
def evalProg (fuel : Nat) (O : Lang) (env : List Word) (p : WordProg) : Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match p with
      | .var idx => some (env.getD idx [], fuel')
      | .const w =>
          if w.length ≤ fuel' then some (w, fuel' - w.length) else none
      | .unary op e =>
          match evalProg fuel' O env e with
          | none => none
          | some (v, r) =>
              let cost := unaryOpCost op v
              if cost ≤ r then some (evalUnaryOp op v, r - cost) else none
      | .binary op e₁ e₂ =>
          match evalProg fuel' O env e₁ with
          | none => none
          | some (v₁, r₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalProg r₁ O env e₂ with
                | none => none
                | some (v₂, r₂) =>
                    let cost := binOpCost op v₁ v₂
                    if cost ≤ r₂ then some (evalBinOp op v₁ v₂, r₂ - cost) else none
              else none
      | .ite c t f =>
          match evalProg fuel' O env c with
          | none => none
          | some (vc, r₁) =>
              if _h₁ : r₁ ≤ fuel' then
                evalProg r₁ O env (if isTrueHead vc then t else f)
              else none
      | .letE vE body =>
          match evalProg fuel' O env vE with
          | none => none
          | some (val, r₁) =>
              if _h₁ : r₁ ≤ fuel' then
                evalProg r₁ O (val :: env) body
              else none
      | .loopCount cntE initE step =>
          match evalProg fuel' O env cntE with
          | none => none
          | some (cnt, r₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalProg r₁ O env initE with
                | none => none
                | some (acc₀, r₂) =>
                    if _h₂ : r₂ ≤ fuel' then
                      evalLoopCount r₂ O env step 0 cnt.length acc₀
                    else none
              else none
      | .oracleQuery qE =>
          match evalProg fuel' O env qE with
          | none => none
          | some (q, r₁) =>
              if q.length ≤ r₁ then some ([O q], r₁ - q.length) else none
      | .simProg codeE argE budE =>
          match evalProg fuel' O env codeE with
          | none => none
          | some (c, r₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalProg r₁ O env argE with
                | none => none
                | some (a, r₂) =>
                    if _h₂ : r₂ ≤ fuel' then
                      match evalProg r₂ O env budE with
                      | none => none
                      | some (bud, r₃) =>
                          let b := bud.length
                          if _h₃ : b ≤ r₃ ∧ r₃ ≤ fuel' then
                            let out :=
                              match evalProg b emptyOracle [a] (decodeProg (bitsToNat c)) with
                              | none => [false]
                              | some (res, _) => true :: res
                            some (out, r₃ - b)
                          else none
                    else none
              else none
termination_by fuel
decreasing_by all_goals omega

/-- Fuel-bounded counting loop helper paired mutually with `evalProg`.
Iterates `idx = 0, 1, ..., total - 1`, binding `natToBits idx` at `var 0` and `acc` at `var 1`. -/
def evalLoopCount (fuel : Nat) (O : Lang) (env : List Word) (step : WordProg)
    (idx total : Nat) (acc : Word) : Option (Word × Nat) :=
  if idx ≥ total then
    some (acc, fuel)
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match evalProg fuel' O (natToBits idx :: acc :: env) step with
        | none => none
        | some (acc', r) =>
            if _h : r ≤ fuel' then
              evalLoopCount r O env step (idx + 1) total acc'
            else none
termination_by fuel
decreasing_by all_goals omega
end

/-- Combined fuel-decrease and output-length bounds for `evalProg` and `evalLoopCount`. -/
theorem evalProg_and_loop_bounds (fuel : Nat) :
    (∀ O env p v r, evalProg fuel O env p = some (v, r) →
      r ≤ fuel ∧ v.length ≤ envMax env + (fuel - r)) ∧
    (∀ O env step idx total acc v r, evalLoopCount fuel O env step idx total acc = some (v, r) →
      r ≤ fuel ∧ v.length ≤ max acc.length (max total (envMax env)) + (fuel - r)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O env p v r hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var idx =>
                simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩; have := env_getD_length_le env idx; omega
            | const w =>
                simp only [evalProg] at hev; split at hev <;> simp at hev
                rcases hev with ⟨rfl, rfl⟩; omega
            | unary op e =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env e with _ | ⟨v₁, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev <;> simp at hev; rcases hev with ⟨rfl, rfl⟩
                obtain ⟨_, _⟩ := ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ h1
                have := evalUnaryOp_length_le op v₁; omega
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env e₁ with _ | ⟨v₁, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env e₂ with _ | ⟨v₂, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev; rcases hev with ⟨rfl, rfl⟩
                obtain ⟨_, _⟩ := ihE (Nat.lt_succ_self fuel') O env e₁ v₁ r₁ h1
                obtain ⟨_, _⟩ := ihE (by omega) O env e₂ v₂ r₂ h2
                have := evalBinOp_length_le op v₁ v₂; omega
            | ite c t f =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env c with _ | ⟨vc, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; obtain ⟨_, _⟩ := ihE (by omega) O env _ v r hev; omega
            | letE vE body =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env vE with _ | ⟨val, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                obtain ⟨_, hv₁⟩ := ihE (Nat.lt_succ_self fuel') O env vE val r₁ h1
                obtain ⟨_, hv₂⟩ := ihE (by omega) O (val :: env) body v r hev
                have : envMax (val :: env) ≤ envMax env + (fuel' - r₁) := by simp only [envMax]; omega
                omega
            | loopCount cntE initE step =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env cntE with _ | ⟨cnt, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env initE with _ | ⟨acc₀, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                obtain ⟨_, _⟩ := ihE (Nat.lt_succ_self fuel') O env cntE cnt r₁ h1
                obtain ⟨_, _⟩ := ihE (by omega) O env initE acc₀ r₂ h2
                obtain ⟨_, _⟩ := ihL (by omega) O env step 0 cnt.length acc₀ v r hev; omega
            | oracleQuery qE =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env qE with _ | ⟨q, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev <;> simp at hev; rcases hev with ⟨rfl, rfl⟩
                obtain ⟨_, _⟩ := ihE (Nat.lt_succ_self fuel') O env qE q r₁ h1; simp; omega
            | simProg cE aE bE =>
                simp only [evalProg] at hev
                rcases h1 : evalProg fuel' O env cE with _ | ⟨c, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env aE with _ | ⟨a, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂; rcases h3 : evalProg r₂ O env bE with _ | ⟨bud, r₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases hev with ⟨rfl, rfl⟩
                obtain ⟨_, _⟩ := ihE (Nat.lt_succ_self fuel') O env cE c r₁ h1
                obtain ⟨_, _⟩ := ihE (by omega) O env aE a r₂ h2
                obtain ⟨_, _⟩ := ihE (by omega) O env bE bud r₃ h3
                refine ⟨by omega, ?_⟩
                rcases hsim : evalProg bud.length emptyOracle [a] (decodeProg (bitsToNat c)) with
                  _ | ⟨res, remIn⟩
                · simp; omega
                · obtain ⟨_, hvIn⟩ := ihE (by omega) emptyOracle [a] _ res remIn hsim
                  simp only [envMax] at hvIn; simp; omega
      · intro O env step idx total acc v r hev
        by_cases hge : idx ≥ total
        · rw [evalLoopCount.eq_def] at hev
          simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩; omega
        · cases fuel with
          | zero => simp [evalLoopCount, hge] at hev
          | succ fuel' =>
              simp only [evalLoopCount, hge, ↓reduceIte] at hev
              rcases h1 : evalProg fuel' O (natToBits idx :: acc :: env) step with _ | ⟨acc', r₁⟩
              · simp [h1] at hev
              simp only [h1] at hev; split at hev; swap; · simp at hev
              rename_i hr₁
              obtain ⟨_, _⟩ := (ih fuel' (Nat.lt_succ_self fuel')).1 O _ step acc' r₁ h1
              obtain ⟨_, _⟩ := (ih r₁ (by omega)).2 O env step (idx + 1) total acc' v r hev
              have := le_trans (natToBits_length_le idx) (by omega : idx ≤ total)
              have : envMax (natToBits idx :: acc :: env) ≤ max acc.length (max total (envMax env)) := by
                simp only [envMax]; omega
              omega

/-- Remaining fuel in `evalProg` is always at most initial `fuel`. -/
theorem evalProg_fuel_le {fuel : Nat} {O : Lang} {env : List Word} {p : WordProg}
    {v : Word} {r : Nat} (h : evalProg fuel O env p = some (v, r)) : r ≤ fuel :=
  ((evalProg_and_loop_bounds fuel).1 O env p v r h).1

/-- Output length bound for `evalProg`. -/
theorem evalProg_length_le {fuel : Nat} {O : Lang} {env : List Word} {p : WordProg}
    {v : Word} {r : Nat} (h : evalProg fuel O env p = some (v, r)) :
    v.length ≤ envMax env + (fuel - r) :=
  ((evalProg_and_loop_bounds fuel).1 O env p v r h).2

/-- Exact fuel monotonicity for `evalProg` and `evalLoopCount`. -/
theorem evalProg_and_loop_fuel_mono (fuel : Nat) :
    (∀ O env p v r d, evalProg fuel O env p = some (v, r) →
      evalProg (fuel + d) O env p = some (v, r + d)) ∧
    (∀ O env step idx total acc v r d,
      evalLoopCount fuel O env step idx total acc = some (v, r) →
      evalLoopCount (fuel + d) O env step idx total acc = some (v, r + d)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O env p v r d hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            rw [Nat.succ_add]; cases p with
            | var idx =>
                simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at hev ⊢
                rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            | const w =>
                simp only [evalProg] at hev ⊢; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl⟩
                simp [show w.length ≤ fuel' + d by omega]; omega
            | unary op e =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env e with _ | ⟨v₁, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ d h1]
                simp [show unaryOpCost op v₁ ≤ r₁ + d by omega]; omega
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env e₁ with _ | ⟨v₁, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env e₂ with _ | ⟨v₂, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env e₁ v₁ r₁ d h1]
                simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte,
                  ihE (by omega) O env e₂ v₂ r₂ d h2, show binOpCost op v₁ v₂ ≤ r₂ + d by omega, ↓reduceIte]
                congr 2; omega
            | ite c t f =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env c with _ | ⟨vc, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rw [ihE (Nat.lt_succ_self fuel') O env c vc r₁ d h1]
                simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte]
                exact ihE (by omega) O env _ v r d hev
            | letE vE body =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env vE with _ | ⟨val, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rw [ihE (Nat.lt_succ_self fuel') O env vE val r₁ d h1]
                simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte]
                exact ihE (by omega) O (val :: env) body v r d hev
            | loopCount cntE initE step =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env cntE with _ | ⟨cnt, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env initE with _ | ⟨acc₀, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rw [ihE (Nat.lt_succ_self fuel') O env cntE cnt r₁ d h1]
                simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte,
                  ihE (by omega) O env initE acc₀ r₂ d h2, show r₂ + d ≤ fuel' + d by omega]
                exact ihL (by omega) O env step 0 cnt.length acc₀ v r d hev
            | oracleQuery qE =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env qE with _ | ⟨q, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env qE q r₁ d h1]
                simp [show q.length ≤ r₁ + d by omega]; omega
            | simProg cE aE bE =>
                simp only [evalProg] at hev ⊢
                rcases h1 : evalProg fuel' O env cE with _ | ⟨c, r₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁; rcases h2 : evalProg r₁ O env aE with _ | ⟨a, r₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂; rcases h3 : evalProg r₂ O env bE with _ | ⟨bud, r₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases hev with ⟨rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env cE c r₁ d h1]
                simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte,
                  ihE (by omega) O env aE a r₂ d h2, show r₂ + d ≤ fuel' + d by omega,
                  ihE (by omega) O env bE bud r₃ d h3]
                simp [show bud.length ≤ r₃ + d ∧ r₃ + d ≤ fuel' + d by omega]; omega
      · intro O env step idx total acc v r d hev
        by_cases hge : idx ≥ total
        · rw [evalLoopCount.eq_def] at hev ⊢
          simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · cases fuel with
          | zero => simp [evalLoopCount, hge] at hev
          | succ fuel' =>
              rw [Nat.succ_add]; simp only [evalLoopCount, hge, ↓reduceIte] at hev ⊢
              rcases h1 : evalProg fuel' O (natToBits idx :: acc :: env) step with _ | ⟨acc', r₁⟩
              · simp [h1] at hev
              simp only [h1] at hev; split at hev; swap; · simp at hev
              rename_i hr₁
              rw [(ih fuel' (Nat.lt_succ_self fuel')).1 O _ step acc' r₁ d h1]
              simp only [show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte]
              exact (ih r₁ (by omega)).2 O env step (idx + 1) total acc' v r d hev

/-- Fuel monotonicity for `evalProg`: increasing fuel preserves output and adds the slack. -/
theorem evalProg_fuel_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {O : Lang} {env : List Word} {p : WordProg} {v : Word} {r : Nat}
    (h : evalProg fuel₁ O env p = some (v, r)) :
    evalProg fuel₂ O env p = some (v, r + (fuel₂ - fuel₁)) := by
  have heq : fuel₁ + (fuel₂ - fuel₁) = fuel₂ := Nat.add_sub_of_le hle
  have h1 := (evalProg_and_loop_fuel_mono fuel₁).1 O env p v r (fuel₂ - fuel₁) h
  rwa [heq] at h1

/-- Determinism across fuels: two halting runs of `evalProg` on the same input agree on output. -/
theorem evalProg_det {f₁ f₂ : Nat} {O : Lang} {env : List Word} {p : WordProg}
    {v₁ v₂ : Word} {r₁ r₂ : Nat}
    (h1 : evalProg f₁ O env p = some (v₁, r₁))
    (h2 : evalProg f₂ O env p = some (v₂, r₂)) : v₁ = v₂ := by
  have hm1 := evalProg_fuel_mono (Nat.le_max_left f₁ f₂) h1
  have hm2 := evalProg_fuel_mono (Nat.le_max_right f₁ f₂) h2
  rw [hm1] at hm2; exact (Prod.mk.inj (Option.some.inj hm2)).1

/-- Combined scope-closedness and oracle-independence for `evalProg` and `evalLoopCount`. -/
theorem evalProg_and_loop_ext (fuel : Nat) :
    (∀ O₁ O₂ d env₁ env₂ p, (O₁ = O₂ ∨ OracleFree p = true) →
      (env₁ = env₂ ∨ (ClosedAt d p = true ∧ ∀ i < d, env₁.getD i [] = env₂.getD i [])) →
      evalProg fuel O₁ env₁ p = evalProg fuel O₂ env₂ p) ∧
    (∀ O₁ O₂ d env₁ env₂ step idx total acc, (O₁ = O₂ ∨ OracleFree step = true) →
      (env₁ = env₂ ∨ (ClosedAt (d + 2) step = true ∧ ∀ i < d, env₁.getD i [] = env₂.getD i [])) →
      evalLoopCount fuel O₁ env₁ step idx total acc =
        evalLoopCount fuel O₂ env₂ step idx total acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O₁ O₂ d env₁ env₂ p hO hE
        cases fuel with
        | zero => simp [evalProg]
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var idx =>
                rcases hE with rfl | ⟨hcl, hagree⟩
                · simp [evalProg]
                · simp only [ClosedAt, decide_eq_true_eq] at hcl; simp only [evalProg, hagree idx hcl]
            | const _ => simp [evalProg]
            | unary op e =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ e
                  (hO.imp id (by simp [OracleFree]))
                  (hE.imp id (fun ⟨h, ha⟩ => ⟨by simpa [ClosedAt] using h, ha⟩))]
            | binary op e₁ e₂ =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ e₁
                  (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).1))
                  (hE.imp id (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).1, ha⟩))]
                cases evalProg fuel' O₂ env₂ e₁ with | none => rfl | some pr =>
                  rcases pr with ⟨v₁, r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte, ihE (m := r₁) (by omega) O₁ O₂ d env₁ env₂ e₂
                      (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).2))
                      (hE.imp id (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).2, ha⟩))]
                  · simp only [hr₁, ↓reduceDIte]
            | ite c t f =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ c
                  (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1))
                  (hE.imp id (fun ⟨h, ha⟩ =>
                    ⟨(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1, ha⟩))]
                cases evalProg fuel' O₂ env₂ c with | none => rfl | some pr =>
                  rcases pr with ⟨vc, r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte]
                    exact ihE (m := r₁) (by omega) O₁ O₂ d env₁ env₂ _
                      (hO.imp id (fun h => by
                        simp only [OracleFree, Bool.and_eq_true] at h; split_ifs <;> [exact h.1.2; exact h.2]))
                      (hE.imp id (fun ⟨h, ha⟩ => ⟨by
                        simp only [ClosedAt, Bool.and_eq_true] at h; split_ifs <;> [exact h.1.2; exact h.2], ha⟩))
                  · simp only [hr₁, ↓reduceDIte]
            | letE vE body =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ vE
                  (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).1))
                  (hE.imp id (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).1, ha⟩))]
                cases evalProg fuel' O₂ env₂ vE with | none => rfl | some pr =>
                  rcases pr with ⟨val, r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte]
                    exact ihE (m := r₁) (by omega) O₁ O₂ (d + 1) (val :: env₁) (val :: env₂) body
                      (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).2))
                      (hE.imp (fun h => by rw [h]) (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).2,
                        fun i hi => by cases i with | zero => rfl | succ j => exact ha j (by omega)⟩))
                  · simp only [hr₁, ↓reduceDIte]
            | loopCount cntE initE step =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ cntE
                  (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1))
                  (hE.imp id (fun ⟨h, ha⟩ =>
                    ⟨(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1, ha⟩))]
                cases evalProg fuel' O₂ env₂ cntE with | none => rfl | some pr₁ =>
                  rcases pr₁ with ⟨cnt, r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte, ihE (m := r₁) (by omega) O₁ O₂ d env₁ env₂ initE
                      (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2))
                      (hE.imp id (fun ⟨h, ha⟩ =>
                        ⟨(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2, ha⟩))]
                    cases evalProg r₁ O₂ env₂ initE with | none => rfl | some pr₂ =>
                      rcases pr₂ with ⟨acc₀, r₂⟩; dsimp only; by_cases hr₂ : r₂ ≤ fuel'
                      · simp only [hr₂, ↓reduceDIte]
                        exact ihL (m := r₂) (by omega) O₁ O₂ d env₁ env₂ step 0 cnt.length acc₀
                          (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).2))
                          (hE.imp id (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).2, ha⟩))
                      · simp only [hr₂, ↓reduceDIte]
                  · simp only [hr₁, ↓reduceDIte]
            | oracleQuery qE =>
                rcases hO with rfl | hof
                · simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₁ d env₁ env₂ qE (Or.inl rfl)
                    (hE.imp id (fun ⟨h, ha⟩ => ⟨by simpa [ClosedAt] using h, ha⟩))]
                · simp [OracleFree] at hof
            | simProg cE aE bE =>
                simp only [evalProg, ihE (Nat.lt_succ_self fuel') O₁ O₂ d env₁ env₂ cE
                  (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1))
                  (hE.imp id (fun ⟨h, ha⟩ =>
                    ⟨(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1, ha⟩))]
                cases evalProg fuel' O₂ env₂ cE with | none => rfl | some pr₁ =>
                  rcases pr₁ with ⟨c, r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte, ihE (m := r₁) (by omega) O₁ O₂ d env₁ env₂ aE
                      (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2))
                      (hE.imp id (fun ⟨h, ha⟩ =>
                        ⟨(Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).2, ha⟩))]
                    cases evalProg r₁ O₂ env₂ aE with | none => rfl | some pr₂ =>
                      rcases pr₂ with ⟨a, r₂⟩; dsimp only; by_cases hr₂ : r₂ ≤ fuel'
                      · simp only [hr₂, ↓reduceDIte, ihE (m := r₂) (by omega) O₁ O₂ d env₁ env₂ bE
                          (hO.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).2))
                          (hE.imp id (fun ⟨h, ha⟩ => ⟨(Bool.and_eq_true _ _ |>.mp h).2, ha⟩))]
                      · simp only [hr₂, ↓reduceDIte]
                  · simp only [hr₁, ↓reduceDIte]
      · intro O₁ O₂ d env₁ env₂ step idx total acc hO hE
        by_cases hge : idx ≥ total
        · rw [evalLoopCount.eq_def, evalLoopCount.eq_def]; simp [hge]
        · cases fuel with
          | zero => simp [evalLoopCount, hge]
          | succ fuel' =>
              simp only [evalLoopCount, hge, ↓reduceIte]
              have hEs : natToBits idx :: acc :: env₁ = natToBits idx :: acc :: env₂ ∨
                  (ClosedAt (d + 2) step = true ∧
                    ∀ i < d + 2, (natToBits idx :: acc :: env₁).getD i [] =
                      (natToBits idx :: acc :: env₂).getD i []) :=
                hE.imp (fun h => by rw [h]) (fun ⟨hcl, ha⟩ => ⟨hcl, fun i hi => by
                  cases i with
                  | zero => rfl
                  | succ j => cases j with | zero => rfl | succ k => exact ha k (by omega)⟩)
              rw [(ih fuel' (Nat.lt_succ_self fuel')).1 O₁ O₂ (d + 2) _ _ step hO hEs]
              cases evalProg fuel' O₂ (natToBits idx :: acc :: env₂) step with
              | none => rfl
              | some pr =>
                  rcases pr with ⟨acc', r₁⟩; dsimp only; by_cases hr₁ : r₁ ≤ fuel'
                  · simp only [hr₁, ↓reduceDIte]
                    exact (ih r₁ (by omega)).2 O₁ O₂ d env₁ env₂ step (idx + 1) total acc' hO hE
                  · simp only [hr₁, ↓reduceDIte]

/-- A `ClosedAt 1` program evaluates identically in `x :: env` and `[x]`. -/
theorem evalProg_closedAt1 {fuel : Nat} {O : Lang} {p : WordProg}
    (hcl : ClosedAt 1 p = true) (x : Word) (env : List Word) :
    evalProg fuel O (x :: env) p = evalProg fuel O [x] p :=
  (evalProg_and_loop_ext fuel).1 O O 1 (x :: env) [x] p (Or.inl rfl)
    (Or.inr ⟨hcl, fun i hi => by cases i with | zero => rfl | succ _ => omega⟩)

/-- Oracle-free `evalProg` is independent of the oracle. -/
theorem evalProg_oracleFree {fuel : Nat} {O₁ O₂ : Lang} {env : List Word} {p : WordProg}
    (hof : OracleFree p = true) :
    evalProg fuel O₁ env p = evalProg fuel O₂ env p :=
  (evalProg_and_loop_ext fuel).1 O₁ O₂ 0 env env p (Or.inr hof) (Or.inl rfl)

/-- Universal oracle-free simulator outcome: `true :: res` if `decodeProg c` halts on `a` within
`b` steps, else `[false]`. -/
def simRun (c a : Word) (b : Nat) : Word :=
  match evalProg b emptyOracle [a] (decodeProg (bitsToNat c)) with
  | none => [false]
  | some (res, _) => true :: res

/-! ## Section 3: Concrete Complexity Classes (`PolyFn`, `InP`, `InNP`, `InE`, `InNE`) & Reducibilities -/

/-- A total word function `f : Word → Word` is polynomial-time computable (`PolyFn`) iff there is
a concrete oracle-free, closed `WordProg` computing `f x` within `c * (x.length + 1) ^ k` steps. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : Nat),
    OracleFree p = true ∧ ClosedAt 1 p = true ∧
    ∀ x : Word, ∃ r : Nat, evalProg (c * (x.length + 1) ^ k) emptyOracle [x] p = some (f x, r)

/-- Any `PolyFn` has polynomially bounded output length. -/
theorem PolyFn.length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨p, c, k, _, _, hrun⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  rcases hrun x with ⟨r, hr⟩
  have hl := evalProg_length_le hr
  simp only [envMax] at hl
  have hpow1 : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpow2 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa using Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right k 1)
  have h1 : c * (x.length + 1) ^ k ≤ c * (x.length + 1) ^ max k 1 := Nat.mul_le_mul_left c hpow1
  have h2 : (c + 1) * (x.length + 1) ^ max k 1 =
      c * (x.length + 1) ^ max k 1 + (x.length + 1) ^ max k 1 := Nat.succ_mul _ _
  omega

/-- Helper to dominate a sum of two polynomials by a single `c * (n + 1) ^ k`. -/
theorem poly_add_dom (c₁ k₁ c₂ k₂ : Nat) :
    ∀ n : Nat, c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ ≤
      (c₁ + c₂) * (n + 1) ^ (max k₁ k₂) := by
  intro n
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have := Nat.mul_le_mul_left c₁ h1
  have := Nat.mul_le_mul_left c₂ h2
  rw [Nat.add_mul]; omega

/-- Helper to dominate a composed polynomial `c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁`. -/
theorem poly_comp_dom (c₁ k₁ c₂ k₂ : Nat) :
    ∀ n : Nat, c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ ≤
      (c₁ * (c₂ + 1) ^ k₁) * (n + 1) ^ (k₂ * k₁) := by
  intro n
  have h1 : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow _ _ (by omega)
  have hbase : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁
      ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = (c₁ * (c₂ + 1) ^ k₁) * (n + 1) ^ (k₂ * k₁) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Monotonicity of `ClosedAt` in scope depth. -/
theorem ClosedAt_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (p : WordProg)
    (h : ClosedAt d₁ p = true) : ClosedAt d₂ p = true := by
  induction p generalizing d₁ d₂ with
  | var idx => simp [ClosedAt] at h ⊢; omega
  | const _ => rfl
  | unary _ e ih => exact ih hle h
  | binary _ e₁ e₂ ih₁ ih₂ =>
      simp only [ClosedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih₁ hle h.1, ih₂ hle h.2⟩
  | ite c t f ihc iht ihf =>
      simp only [ClosedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨ihc hle h.1.1, iht hle h.1.2⟩, ihf hle h.2⟩
  | letE v b ihv ihb =>
      simp only [ClosedAt, Bool.and_eq_true] at h ⊢; exact ⟨ihv hle h.1, ihb (by omega) h.2⟩
  | loopCount c i s ihc ihi ihs =>
      simp only [ClosedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨ihc hle h.1.1, ihi hle h.1.2⟩, ihs (by omega) h.2⟩
  | oracleQuery q ih => exact ih hle h
  | simProg c a b ihc iha ihb =>
      simp only [ClosedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨ihc hle h.1.1, iha hle h.1.2⟩, ihb hle h.2⟩

/-- Big-step evaluation shorthand: `p` halts on `(O, env)` within `t` steps returning `v`. -/
abbrev RunsIn (p : WordProg) (O : Lang) (env : List Word) (t : Nat) (v : Word) : Prop :=
  ∃ r : Nat, evalProg t O env p = some (v, r)

/-- Monotonicity of `RunsIn` in the step budget. -/
theorem RunsIn.mono {p : WordProg} {O : Lang} {env : List Word} {t₁ t₂ : Nat} {v : Word}
    (hle : t₁ ≤ t₂) (h : RunsIn p O env t₁ v) : RunsIn p O env t₂ v :=
  let ⟨r, hr⟩ := h; ⟨r + (t₂ - t₁), evalProg_fuel_mono hle hr⟩

/-- Variable lookup rule for `RunsIn`. -/
theorem RunsIn.var (O : Lang) (env : List Word) (idx : Nat) :
    RunsIn (.var idx) O env 1 (env.getD idx []) :=
  ⟨0, by simp [evalProg]⟩

/-- Constant literal rule for `RunsIn`. -/
theorem RunsIn.const (O : Lang) (env : List Word) (w : Word) :
    RunsIn (.const w) O env (w.length + 1) w :=
  ⟨0, by simp [evalProg]⟩

/-- Unary operation composition rule for `RunsIn`. -/
theorem RunsIn.unary (op : UnaryOp) {e : WordProg} {O : Lang} {env : List Word} {t : Nat}
    {v : Word} (h : RunsIn e O env t v) :
    RunsIn (.unary op e) O env (t + unaryOpCost op v + 1) (evalUnaryOp op v) := by
  rcases h with ⟨r, hr⟩
  have h' := evalProg_fuel_mono (fuel₂ := t + unaryOpCost op v) (by omega) hr
  refine ⟨r + (t + unaryOpCost op v - t) - unaryOpCost op v, ?_⟩
  rw [evalProg, h']; dsimp only
  simp only [show unaryOpCost op v ≤ r + (t + unaryOpCost op v - t) by omega, ↓reduceIte]

/-- Binary operation composition rule for `RunsIn`. -/
theorem RunsIn.binary (op : BinOp) {e₁ e₂ : WordProg} {O : Lang} {env : List Word}
    {t₁ t₂ : Nat} {v₁ v₂ : Word}
    (h₁ : RunsIn e₁ O env t₁ v₁) (h₂ : RunsIn e₂ O env t₂ v₂) :
    RunsIn (.binary op e₁ e₂) O env (t₁ + t₂ + binOpCost op v₁ v₂ + 1) (evalBinOp op v₁ v₂) := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
  have h1' := evalProg_fuel_mono (fuel₂ := t₁ + t₂ + binOpCost op v₁ v₂) (by omega) hr₁
  set m₁ := r₁ + (t₁ + t₂ + binOpCost op v₁ v₂ - t₁)
  have hm₁le : m₁ ≤ t₁ + t₂ + binOpCost op v₁ v₂ := by have := evalProg_fuel_le hr₁; omega
  have h2' := evalProg_fuel_mono (fuel₂ := m₁) (by omega) hr₂
  refine ⟨r₂ + (m₁ - t₂) - binOpCost op v₁ v₂, ?_⟩
  rw [evalProg, h1']; simp only [hm₁le, ↓reduceDIte, h2']
  simp only [show binOpCost op v₁ v₂ ≤ r₂ + (m₁ - t₂) by omega, ↓reduceIte]

/-- Conditional branching rule for `RunsIn`. -/
theorem RunsIn.ite {c t f : WordProg} {O : Lang} {env : List Word} {tc tb : Nat} {vc v : Word}
    (hc : RunsIn c O env tc vc)
    (hb : RunsIn (if isTrueHead vc then t else f) O env tb v) :
    RunsIn (.ite c t f) O env (tc + tb + 1) v := by
  rcases hc with ⟨rc, hrc⟩; rcases hb with ⟨rb, hrb⟩
  have hc' := evalProg_fuel_mono (fuel₂ := tc + tb) (by omega) hrc
  have hle : rc + (tc + tb - tc) ≤ tc + tb := by have := evalProg_fuel_le hrc; omega
  refine ⟨rb + (rc + (tc + tb - tc) - tb), ?_⟩
  rw [evalProg, hc']; simp only [hle, ↓reduceDIte]
  exact evalProg_fuel_mono (by omega) hrb

/-- Let-binding composition rule for `RunsIn`. -/
theorem RunsIn.letE {vE b : WordProg} {O : Lang} {env : List Word} {t₁ t₂ : Nat} {val v : Word}
    (h₁ : RunsIn vE O env t₁ val) (h₂ : RunsIn b O (val :: env) t₂ v) :
    RunsIn (.letE vE b) O env (t₁ + t₂ + 1) v := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩
  have h1' := evalProg_fuel_mono (fuel₂ := t₁ + t₂) (by omega) hr₁
  have hle : r₁ + (t₁ + t₂ - t₁) ≤ t₁ + t₂ := by have := evalProg_fuel_le hr₁; omega
  refine ⟨r₂ + (r₁ + (t₁ + t₂ - t₁) - t₂), ?_⟩
  rw [evalProg, h1']; simp only [hle, ↓reduceDIte]
  exact evalProg_fuel_mono (by omega) hr₂

/-- Oracle query composition rule for `RunsIn`. -/
theorem RunsIn.oracleQuery {q : WordProg} {O : Lang} {env : List Word} {t : Nat} {v : Word}
    (h : RunsIn q O env t v) : RunsIn (.oracleQuery q) O env (t + v.length + 1) [O v] := by
  rcases h with ⟨r, hr⟩
  have h' := evalProg_fuel_mono (fuel₂ := t + v.length) (by omega) hr
  refine ⟨r + (t + v.length - t) - v.length, ?_⟩
  rw [evalProg, h']; dsimp only
  simp only [show v.length ≤ r + (t + v.length - t) by omega, ↓reduceIte]

/-- Universal simulation composition rule for `RunsIn`. -/
theorem RunsIn.simProg {cE aE bE : WordProg} {O : Lang} {env : List Word} {t₁ t₂ t₃ : Nat}
    {vc va vb : Word} (h₁ : RunsIn cE O env t₁ vc) (h₂ : RunsIn aE O env t₂ va)
    (h₃ : RunsIn bE O env t₃ vb) :
    RunsIn (.simProg cE aE bE) O env (t₁ + t₂ + t₃ + vb.length + 1) (simRun vc va vb.length) := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩; rcases h₃ with ⟨r₃, hr₃⟩
  set M := t₁ + t₂ + t₃ + vb.length
  have h1' := evalProg_fuel_mono (fuel₂ := M) (by omega) hr₁
  set m₁ := r₁ + (M - t₁)
  have hm₁ : m₁ ≤ M := by have := evalProg_fuel_le hr₁; omega
  have h2' := evalProg_fuel_mono (fuel₂ := m₁) (by omega) hr₂
  set m₂ := r₂ + (m₁ - t₂)
  have hm₂ : m₂ ≤ M := by have := evalProg_fuel_le hr₂; omega
  have h3' := evalProg_fuel_mono (fuel₂ := m₂) (by omega) hr₃
  set m₃ := r₃ + (m₂ - t₃)
  have hm₃ : vb.length ≤ m₃ ∧ m₃ ≤ M := by have := evalProg_fuel_le hr₃; omega
  refine ⟨m₃ - vb.length, ?_⟩
  rw [evalProg, h1']; simp only [hm₁, ↓reduceDIte, h2', hm₂, h3', hm₃]; rfl

/-- Counting-loop composition rule for `RunsIn` given a uniform per-step budget `S`. -/
theorem RunsIn.loopCount {cntE initE step : WordProg} {O : Lang} {env : List Word}
    {tc ti S : Nat} {cnt acc₀ : Word} (f : Nat → Word)
    (hc : RunsIn cntE O env tc cnt) (hi : RunsIn initE O env ti acc₀) (hf0 : f 0 = acc₀)
    (hstep : ∀ i < cnt.length, RunsIn step O (natToBits i :: f i :: env) S (f (i + 1))) :
    RunsIn (.loopCount cntE initE step) O env (tc + ti + cnt.length * (S + 1) + 1) (f cnt.length) := by
  have hloop : ∀ k idx, idx + k = cnt.length →
      ∃ r, evalLoopCount (k * (S + 1)) O env step idx cnt.length (f idx) = some (f cnt.length, r) := by
    intro k; induction k with
    | zero =>
        intro idx hsum; have heq : idx = cnt.length := by omega
        subst heq; refine ⟨0, ?_⟩; rw [evalLoopCount.eq_def]; simp
    | succ k ih =>
        intro idx hsum
        have hlt : idx < cnt.length := by omega
        have hng : ¬ idx ≥ cnt.length := by omega
        rcases hstep idx hlt with ⟨rs, hrs⟩
        rcases ih (idx + 1) (by omega) with ⟨rr, hrr⟩
        have hfeq : (k + 1) * (S + 1) = (S + k * (S + 1)) + 1 := by ring
        rw [hfeq, evalLoopCount.eq_def]; simp only [hng, ↓reduceIte]
        have hs' := evalProg_fuel_mono (fuel₂ := S + k * (S + 1)) (by omega) hrs
        rw [hs']
        set m := rs + (S + k * (S + 1) - S)
        have hmle : m ≤ S + k * (S + 1) := by have := evalProg_fuel_le hrs; omega
        simp only [hmle, ↓reduceDIte]
        have hrr' := (evalProg_and_loop_fuel_mono (k * (S + 1))).2 O env step (idx + 1)
          cnt.length (f (idx + 1)) _ rr (m - k * (S + 1)) hrr
        rw [Nat.add_sub_of_le (by dsimp only [m]; omega)] at hrr'
        exact ⟨_, hrr'⟩
  rcases hc with ⟨rc, hrc⟩; rcases hi with ⟨ri, hri⟩
  rcases hloop cnt.length 0 (by omega) with ⟨rl, hrl⟩
  set M := tc + ti + cnt.length * (S + 1)
  have hc' := evalProg_fuel_mono (fuel₂ := M) (by omega) hrc
  set m₁ := rc + (M - tc)
  have hm₁ : m₁ ≤ M := by have := evalProg_fuel_le hrc; omega
  have hi' := evalProg_fuel_mono (fuel₂ := m₁) (by omega) hri
  set m₂ := ri + (m₁ - ti)
  have hm₂ : m₂ ≤ M := by have := evalProg_fuel_le hri; omega
  refine ⟨rl + (m₂ - cnt.length * (S + 1)), ?_⟩
  rw [evalProg, hc']; simp only [hm₁, ↓reduceDIte, hi', hm₂, ← hf0]
  have hrl' := (evalProg_and_loop_fuel_mono (cnt.length * (S + 1))).2 O env step 0
    cnt.length (f 0) _ rl (m₂ - cnt.length * (S + 1)) hrl
  rwa [Nat.add_sub_of_le (by dsimp only [m₂, m₁, M]; omega)] at hrl'

/-- Identity function is `PolyFn`. -/
theorem PolyFn.id : PolyFn (fun x => x) :=
  ⟨.var 0, 1, 0, rfl, rfl, fun x => by simpa using RunsIn.var emptyOracle [x] 0⟩

/-- Every constant word function is `PolyFn`. -/
theorem PolyFn.const (w : Word) : PolyFn (fun _ => w) :=
  ⟨.const w, w.length + 1, 0, rfl, rfl, fun x => by simpa using RunsIn.const emptyOracle [x] w⟩

/-- Extensionality for `PolyFn`. -/
theorem PolyFn.congr {f g : Word → Word} (hf : PolyFn f) (h : ∀ x, f x = g x) : PolyFn g :=
  let ⟨p, c, k, hof, hcl, hrun⟩ := hf
  ⟨p, c, k, hof, hcl, fun x => by rw [← h x]; exact hrun x⟩

/-- Composition of two `PolyFn` functions is `PolyFn`. -/
theorem PolyFn.comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  obtain ⟨lg, kl, hlen⟩ := hg.length_bound
  rcases hf with ⟨pf, cf, kf, hoff, hclf, hrunf⟩
  rcases hg with ⟨pg, cg, kg, hofg, hclg, hrung⟩
  refine ⟨.letE pg pf, 1 + cg + cf * (lg + 1) ^ kf, max kg (kl * kf),
    by simp [OracleFree, hoff, hofg],
    by simp [ClosedAt, hclg, ClosedAt_mono (by omega : 1 ≤ 2) pf hclf], fun x => ?_⟩
  have hr : RunsIn (.letE pg pf) emptyOracle [x]
      (cg * (x.length + 1) ^ kg + cf * ((g x).length + 1) ^ kf + 1) (f (g x)) :=
    RunsIn.letE (hrung x) (by
      rcases hrunf (g x) with ⟨rf, hrf⟩
      exact ⟨rf, by rwa [evalProg_closedAt1 hclf]⟩)
  refine hr.mono ?_
  have h1 : cg * (x.length + 1) ^ kg ≤ cg * (x.length + 1) ^ max kg (kl * kf) :=
    Nat.mul_le_mul_left cg (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : cf * ((g x).length + 1) ^ kf ≤
      (cf * (lg + 1) ^ kf) * (x.length + 1) ^ max kg (kl * kf) :=
    le_trans (le_trans (Nat.mul_le_mul_left cf
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen x) 1) kf)) (poly_comp_dom cf kf lg kl x.length))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have h3 : 1 ≤ (x.length + 1) ^ max kg (kl * kf) := Nat.one_le_pow _ _ (by omega)
  have heq : (1 + cg + cf * (lg + 1) ^ kf) * (x.length + 1) ^ max kg (kl * kf) =
      (x.length + 1) ^ max kg (kl * kf) + cg * (x.length + 1) ^ max kg (kl * kf) +
      (cf * (lg + 1) ^ kf) * (x.length + 1) ^ max kg (kl * kf) := by ring
  omega

/-- Every unary primitive `evalUnaryOp op` is `PolyFn`. -/
theorem PolyFn.unaryOp (op : UnaryOp) : PolyFn (evalUnaryOp op) :=
  ⟨.unary op (.var 0), 2, 1, rfl, rfl, fun x =>
    (RunsIn.unary op (RunsIn.var emptyOracle [x] 0)).mono (by simp [unaryOpCost]; omega)⟩

/-- Unary primitive composed with any `PolyFn`. -/
theorem PolyFn.unary (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnaryOp op (f x)) := (PolyFn.unaryOp op).comp hf

/-- Binary primitive applied to two `PolyFn` arguments is `PolyFn`. -/
theorem PolyFn.binary (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBinOp op (f x) (g x)) := by
  obtain ⟨lf, klf, hlf⟩ := hf.length_bound
  obtain ⟨lg, klg, hlg⟩ := hg.length_bound
  rcases hf with ⟨pf, cf, kf, hoff, hclf, hrunf⟩
  rcases hg with ⟨pg, cg, kg, hofg, hclg, hrung⟩
  let Ccost := (lf + 1) * (lg + 1) + 2 * lf + lg + 4
  let K := max (max kf kg) (max (klf + klg) (max klf klg))
  refine ⟨.binary op pf pg, 1 + cf + cg + Ccost, K, by simp [OracleFree, hoff, hofg],
    by simp [ClosedAt, hclf, hclg], fun x => ?_⟩
  refine (RunsIn.binary op (hrunf x) (hrung x)).mono ?_
  have hp : ∀ j ≤ K, (x.length + 1) ^ j ≤ (x.length + 1) ^ K := fun j hj =>
    Nat.pow_le_pow_right (by omega) hj
  have h1 := Nat.mul_le_mul_left cf (hp kf (le_trans (le_max_left _ _) (le_max_left _ _)))
  have h2 := Nat.mul_le_mul_left cg (hp kg (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hfl := le_trans (hlf x) (Nat.mul_le_mul_left lf (hp klf (by omega)))
  have hgl := le_trans (hlg x) (Nat.mul_le_mul_left lg (hp klg (by omega)))
  have hmul : ((f x).length + 1) * ((g x).length + 1) ≤ (lf + 1) * (lg + 1) * (x.length + 1) ^ K := by
    have ha : (f x).length + 1 ≤ (lf + 1) * (x.length + 1) ^ klf := by
      have := hlf x; have : 1 ≤ (x.length + 1) ^ klf := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hb : (g x).length + 1 ≤ (lg + 1) * (x.length + 1) ^ klg := by
      have := hlg x; have : 1 ≤ (x.length + 1) ^ klg := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc ((f x).length + 1) * ((g x).length + 1)
        ≤ ((lf + 1) * (x.length + 1) ^ klf) * ((lg + 1) * (x.length + 1) ^ klg) := Nat.mul_le_mul ha hb
      _ = (lf + 1) * (lg + 1) * (x.length + 1) ^ (klf + klg) := by rw [Nat.pow_add]; ring
      _ ≤ (lf + 1) * (lg + 1) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ (hp (klf + klg) (by omega))
  have hpow1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hCeq : Ccost * (x.length + 1) ^ K = (lf + 1) * (lg + 1) * (x.length + 1) ^ K +
      2 * (lf * (x.length + 1) ^ K) + lg * (x.length + 1) ^ K + 4 * (x.length + 1) ^ K := by
    dsimp only [Ccost]; ring
  have hbc : binOpCost op (f x) (g x) ≤ Ccost * (x.length + 1) ^ K := by
    cases op <;> simp only [binOpCost] <;> omega
  have htot : (1 + cf + cg + Ccost) * (x.length + 1) ^ K = (x.length + 1) ^ K +
      cf * (x.length + 1) ^ K + cg * (x.length + 1) ^ K + Ccost * (x.length + 1) ^ K := by ring
  omega

/-- Conditional branching on `isTrueHead (c x)` preserves `PolyFn`. -/
theorem PolyFn.ite {c t f : Word → Word} (hc : PolyFn c) (ht : PolyFn t) (hf : PolyFn f) :
    PolyFn (fun x => if isTrueHead (c x) then t x else f x) := by
  rcases hc with ⟨pc, cc, kc, hofc, hclc, hrunc⟩
  rcases ht with ⟨pt, ct, kt, hoft, hclt, hrunt⟩
  rcases hf with ⟨pf, cf, kf, hoff, hclf, hrunf⟩
  let K := max kc (max kt kf)
  refine ⟨.ite pc pt pf, 1 + cc + max ct cf, K, by simp [OracleFree, hofc, hoft, hoff],
    by simp [ClosedAt, hclc, hclt, hclf], fun x => ?_⟩
  have h1 : cc * (x.length + 1) ^ kc ≤ cc * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left cc (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hpow1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hCeq : (1 + cc + max ct cf) * (x.length + 1) ^ K = (x.length + 1) ^ K +
      cc * (x.length + 1) ^ K + max ct cf * (x.length + 1) ^ K := by ring
  by_cases hcond : isTrueHead (c x) = true
  · simp only [hcond, ↓reduceIte]
    have h2 : ct * (x.length + 1) ^ kt ≤ max ct cf * (x.length + 1) ^ K :=
      Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (by omega))
    exact (RunsIn.ite (hrunc x) (by simp only [hcond, ↓reduceIte]; exact hrunt x)).mono (by omega)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have h2 : cf * (x.length + 1) ^ kf ≤ max ct cf * (x.length + 1) ^ K :=
      Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (by omega))
    exact (RunsIn.ite (hrunc x) (by simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hrunf x)).mono
      (by omega)

/-- Universal oracle-free simulation `simRun` with `PolyFn` arguments is `PolyFn`. -/
theorem PolyFn.simProg {c a b : Word → Word} (hc : PolyFn c) (ha : PolyFn a) (hb : PolyFn b) :
    PolyFn (fun x => simRun (c x) (a x) (b x).length) := by
  obtain ⟨lb, klb, hlb⟩ := hb.length_bound
  rcases hc with ⟨pc, cc, kc, hofc, hclc, hrunc⟩
  rcases ha with ⟨pa, ca, ka, hofa, hcla, hruna⟩
  rcases hb with ⟨pb, cb, kb, hofb, hclb, hrunb⟩
  let K := max (max kc ka) (max kb klb)
  refine ⟨.simProg pc pa pb, 1 + cc + ca + cb + lb, K, by simp [OracleFree, hofc, hofa, hofb],
    by simp [ClosedAt, hclc, hcla, hclb], fun x => ?_⟩
  refine (RunsIn.simProg (hrunc x) (hruna x) (hrunb x)).mono ?_
  have hp : ∀ j ≤ K, (x.length + 1) ^ j ≤ (x.length + 1) ^ K := fun j hj =>
    Nat.pow_le_pow_right (by omega) hj
  have h1 := Nat.mul_le_mul_left cc (hp kc (by omega))
  have h2 := Nat.mul_le_mul_left ca (hp ka (by omega))
  have h3 := Nat.mul_le_mul_left cb (hp kb (by omega))
  have h4 := le_trans (hlb x) (Nat.mul_le_mul_left lb (hp klb (by omega)))
  have h5 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have heq : (1 + cc + ca + cb + lb) * (x.length + 1) ^ K = (x.length + 1) ^ K +
      cc * (x.length + 1) ^ K + ca * (x.length + 1) ^ K + cb * (x.length + 1) ^ K +
      lb * (x.length + 1) ^ K := by ring
  omega

/-- Functional iteration `iterLoop step x n acc` executing `n` steps `i = 0, ..., n - 1`
of `acc ↦ step (pairWord x (pairWord (natToBits i) acc))`. -/
def iterLoop (step : Word → Word) (x : Word) : Nat → Word → Word
  | 0, acc => acc
  | n + 1, acc => step (pairWord x (pairWord (natToBits n) (iterLoop step x n acc)))

/-- Unfolding `iterLoop` at `0`. -/
@[simp] theorem iterLoop_zero (step : Word → Word) (x acc : Word) :
    iterLoop step x 0 acc = acc := rfl

/-- Recurrence law for `iterLoop`. -/
theorem iterLoop_succ (step : Word → Word) (x : Word) (n : Nat) (acc : Word) :
    iterLoop step x (n + 1) acc =
      step (pairWord x (pairWord (natToBits n) (iterLoop step x n acc))) := rfl

/-- Polynomial-time bounded loop combinator (`PolyFn.loopNatBound`) under a polynomial bound on
the intermediate accumulator lengths `iterLoop step x i (init x)` for `i < (cnt x).length`. -/
theorem PolyFn.loopNatBound {cnt init step : Word → Word}
    (hcnt : PolyFn cnt) (hinit : PolyFn init) (hstep : PolyFn step)
    (LA KA : Nat)
    (hbound : ∀ x i, i < (cnt x).length →
      (iterLoop step x i (init x)).length ≤ LA * (x.length + 1) ^ KA) :
    PolyFn (fun x => iterLoop step x (cnt x).length (init x)) := by
  obtain ⟨lc, klc, hlc⟩ := hcnt.length_bound
  rcases hcnt with ⟨pc, cc, kc, hofc, hclc, hrunc⟩
  rcases hinit with ⟨pi, ci, ki, hofi, hcli, hruni⟩
  rcases hstep with ⟨ps, cs, ks, hofs, hcls, hruns⟩
  let stepProg : WordProg :=
    .letE (.binary .pairW (.var 2) (.binary .pairW (.var 0) (.var 1))) ps
  let Lpair := 2 + 2 * lc + LA + 4
  let Kpair := max 1 (max klc KA)
  let Citer := 10 + 2 * Lpair + cs * (Lpair + 1) ^ ks
  let Kiter := max Kpair (Kpair * ks)
  let K := max (max kc ki) (klc + Kiter)
  refine ⟨.loopCount pc pi stepProg, 1 + cc + ci + lc * (Citer + 1), K,
    by simp [stepProg, OracleFree, hofc, hofi, hofs],
    by simp [stepProg, ClosedAt, hclc, hcli, ClosedAt_mono (by omega : 1 ≤ 4) ps hcls], fun x => ?_⟩
  have hstep_run : ∀ i < (cnt x).length,
      RunsIn stepProg emptyOracle (natToBits i :: iterLoop step x i (init x) :: [x])
        (Citer * (x.length + 1) ^ Kiter) (iterLoop step x (i + 1) (init x)) := by
    intro i hi
    let acc := iterLoop step x i (init x)
    let arg := pairWord x (pairWord (natToBits i) acc)
    have hrPair : RunsIn (.binary .pairW (.var 2) (.binary .pairW (.var 0) (.var 1)))
        emptyOracle (natToBits i :: acc :: [x])
        (1 + (1 + 1 + binOpCost .pairW (natToBits i) acc + 1) +
          binOpCost .pairW x (pairWord (natToBits i) acc) + 1) arg :=
      RunsIn.binary .pairW (RunsIn.var _ _ 2)
        (RunsIn.binary .pairW (RunsIn.var _ _ 0) (RunsIn.var _ _ 1))
    have hrStep : RunsIn stepProg emptyOracle (natToBits i :: acc :: [x])
        ((1 + (1 + 1 + binOpCost .pairW (natToBits i) acc + 1) +
          binOpCost .pairW x (pairWord (natToBits i) acc) + 1) +
          cs * (arg.length + 1) ^ ks + 1) (step arg) :=
      RunsIn.letE hrPair (by rcases hruns arg with ⟨r, hr⟩; exact ⟨r, by rwa [evalProg_closedAt1 hcls]⟩)
    refine hrStep.mono ?_
    have harg_len : arg.length ≤ Lpair * (x.length + 1) ^ Kpair := by
      have hp : ∀ j ≤ Kpair, (x.length + 1) ^ j ≤ (x.length + 1) ^ Kpair := fun j hj =>
        Nat.pow_le_pow_right (by omega) hj
      have hx : x.length + 1 ≤ (x.length + 1) ^ Kpair := by simpa using hp 1 (by omega)
      have hiL : (natToBits i).length ≤ lc * (x.length + 1) ^ Kpair :=
        le_trans (natToBits_length_le i) (le_trans (Nat.le_of_lt hi)
          (le_trans (hlc x) (Nat.mul_le_mul_left lc (hp klc (by omega)))))
      have haL : acc.length ≤ LA * (x.length + 1) ^ Kpair :=
        le_trans (hbound x i hi) (Nat.mul_le_mul_left LA (hp KA (by omega)))
      have hpow : 1 ≤ (x.length + 1) ^ Kpair := Nat.one_le_pow _ _ (by omega)
      have heq : Lpair * (x.length + 1) ^ Kpair = 2 * (x.length + 1) ^ Kpair +
          2 * (lc * (x.length + 1) ^ Kpair) + LA * (x.length + 1) ^ Kpair +
          4 * (x.length + 1) ^ Kpair := by dsimp only [Lpair]; ring
      simp only [arg, pairWord_length]; omega
    have hcs : cs * (arg.length + 1) ^ ks ≤ (cs * (Lpair + 1) ^ ks) * (x.length + 1) ^ Kiter :=
      le_trans (le_trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right harg_len 1) ks))
        (poly_comp_dom cs ks Lpair Kpair x.length))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    have hargI : arg.length ≤ Lpair * (x.length + 1) ^ Kiter :=
      le_trans harg_len (Nat.mul_le_mul_left Lpair (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hpowI : 1 ≤ (x.length + 1) ^ Kiter := Nat.one_le_pow _ _ (by omega)
    have hCeq : Citer * (x.length + 1) ^ Kiter = 10 * (x.length + 1) ^ Kiter +
        2 * (Lpair * (x.length + 1) ^ Kiter) + (cs * (Lpair + 1) ^ ks) * (x.length + 1) ^ Kiter := by
      dsimp only [Citer]; ring
    simp only [binOpCost, arg, pairWord_length] at *; omega
  refine (RunsIn.loopCount (fun i => iterLoop step x i (init x))
    (hrunc x) (hruni x) rfl hstep_run).mono ?_
  have hp : ∀ j ≤ K, (x.length + 1) ^ j ≤ (x.length + 1) ^ K := fun j hj =>
    Nat.pow_le_pow_right (by omega) hj
  have h1 := Nat.mul_le_mul_left cc (hp kc (by omega))
  have h2 := Nat.mul_le_mul_left ci (hp ki (by omega))
  have h3 : (cnt x).length * (Citer * (x.length + 1) ^ Kiter + 1) ≤
      (lc * (Citer + 1)) * (x.length + 1) ^ K := by
    have hst : Citer * (x.length + 1) ^ Kiter + 1 ≤ (Citer + 1) * (x.length + 1) ^ Kiter := by
      have : 1 ≤ (x.length + 1) ^ Kiter := Nat.one_le_pow _ _ (by omega)
      have : (Citer + 1) * (x.length + 1) ^ Kiter =
          Citer * (x.length + 1) ^ Kiter + (x.length + 1) ^ Kiter := by ring
      omega
    calc (cnt x).length * (Citer * (x.length + 1) ^ Kiter + 1)
        ≤ (lc * (x.length + 1) ^ klc) * ((Citer + 1) * (x.length + 1) ^ Kiter) :=
          Nat.mul_le_mul (hlc x) hst
      _ = (lc * (Citer + 1)) * (x.length + 1) ^ (klc + Kiter) := by rw [Nat.pow_add]; ring
      _ ≤ (lc * (Citer + 1)) * (x.length + 1) ^ K :=
          Nat.mul_le_mul_left _ (hp (klc + Kiter) (by omega))
  have h4 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have heq : (1 + cc + ci + lc * (Citer + 1)) * (x.length + 1) ^ K = (x.length + 1) ^ K +
      cc * (x.length + 1) ^ K + ci * (x.length + 1) ^ K + (lc * (Citer + 1)) * (x.length + 1) ^ K := by ring
  omega

/-- Polynomial-time bounded loop combinator (`PolyFn.loopNat`) under additive step growth. -/
theorem PolyFn.loopNat {cnt init step : Word → Word}
    (hcnt : PolyFn cnt) (hinit : PolyFn init) (hstep : PolyFn step) (a b : Nat)
    (hgrow : ∀ x i acc, i < (cnt x).length →
      (step (pairWord x (pairWord (natToBits i) acc))).length ≤
        acc.length + a * (x.length + 1) ^ b) :
    PolyFn (fun x => iterLoop step x (cnt x).length (init x)) := by
  obtain ⟨lc, klc, hlc⟩ := hcnt.length_bound
  obtain ⟨li, kli, hli⟩ := hinit.length_bound
  refine PolyFn.loopNatBound hcnt hinit hstep (li + lc * a) (max kli (klc + b)) fun x i hi => ?_
  have hacc : ∀ j ≤ (cnt x).length,
      (iterLoop step x j (init x)).length ≤ li * (x.length + 1) ^ kli + j * (a * (x.length + 1) ^ b) := by
    intro j; induction j with
    | zero => intro _; simpa using hli x
    | succ j ih =>
        intro hj; have := ih (by omega); have := hgrow x j (iterLoop step x j (init x)) (by omega)
        rw [iterLoop_succ, Nat.add_mul, Nat.one_mul]; omega
  have h0 := hacc i (by omega)
  have h1 : li * (x.length + 1) ^ kli ≤ li * (x.length + 1) ^ max kli (klc + b) :=
    Nat.mul_le_mul_left li (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : i * (a * (x.length + 1) ^ b) ≤ lc * a * (x.length + 1) ^ max kli (klc + b) :=
    calc i * (a * (x.length + 1) ^ b)
        ≤ (lc * (x.length + 1) ^ klc) * (a * (x.length + 1) ^ b) :=
          Nat.mul_le_mul_right _ (le_trans (Nat.le_of_lt hi) (hlc x))
      _ = lc * a * (x.length + 1) ^ (klc + b) := by rw [Nat.pow_add]; ring
      _ ≤ lc * a * (x.length + 1) ^ max kli (klc + b) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have heq : (li + lc * a) * (x.length + 1) ^ max kli (klc + b) =
      li * (x.length + 1) ^ max kli (klc + b) + lc * a * (x.length + 1) ^ max kli (klc + b) := by ring
  omega

/-- Pairing of two `PolyFn` outputs is `PolyFn`. -/
theorem PolyFn.pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := PolyFn.binary .pairW hf hg

/-- First projection of a `PolyFn` output is `PolyFn`. -/
theorem PolyFn.fst {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => fstWord (f x)) :=
  PolyFn.unary .fstW hf

/-- Second projection of a `PolyFn` output is `PolyFn`. -/
theorem PolyFn.snd {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => sndWord (f x)) :=
  PolyFn.unary .sndW hf

/-- Append of two `PolyFn` outputs is `PolyFn`. -/
theorem PolyFn.append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := PolyFn.binary .appendW hf hg

/-- Prepending a constant bit to a `PolyFn` output is `PolyFn`. -/
theorem PolyFn.cons (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) := PolyFn.unary (.consBit b) hf

/-- Equality test `[f x == g x]` of two `PolyFn` outputs is `PolyFn`. -/
theorem PolyFn.eqW {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) := PolyFn.binary .eqWord hf hg

/-- Boolean negation on truth-headed words preserves `PolyFn`. -/
theorem PolyFn.notB {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [!isTrueHead (f x)]) :=
  (PolyFn.ite hf (PolyFn.const [false]) (PolyFn.const [true])).congr fun x => by
    cases isTrueHead (f x) <;> rfl

/-- Boolean conjunction on truth-headed words preserves `PolyFn`. -/
theorem PolyFn.andB {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [isTrueHead (f x) && isTrueHead (g x)]) :=
  (PolyFn.ite hf (PolyFn.ite hg (PolyFn.const [true]) (PolyFn.const [false]))
    (PolyFn.const [false])).congr fun x => by
    cases isTrueHead (f x) <;> cases isTrueHead (g x) <;> rfl

/-- Boolean disjunction on truth-headed words preserves `PolyFn`. -/
theorem PolyFn.orB {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [isTrueHead (f x) || isTrueHead (g x)]) :=
  (PolyFn.ite hf (PolyFn.const [true])
    (PolyFn.ite hg (PolyFn.const [true]) (PolyFn.const [false]))).congr fun x => by
    cases isTrueHead (f x) <;> cases isTrueHead (g x) <;> rfl

/-- Repeating `true` `(f x).length` times is `PolyFn`. -/
theorem PolyFn.repTrueLen {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => List.replicate (f x).length true) := by
  have hloop := PolyFn.loopNat hf (PolyFn.const [])
    (PolyFn.cons true (PolyFn.snd (PolyFn.snd PolyFn.id))) 1 0 (fun _ _ _ _ => by simp)
  refine hloop.congr fun x => ?_
  have haux : ∀ n, iterLoop (fun y => true :: sndWord (sndWord y)) x n [] = List.replicate n true := by
    intro n; induction n with | zero => rfl | succ n ih => simp [iterLoop_succ, ih]; rfl
  exact haux (f x).length

/-- Constructing `List.replicate (c * (x.length + 1) ^ k) true` is `PolyFn` for fixed `c, k`. -/
theorem PolyFn.polyPad (c k : Nat) :
    PolyFn (fun x => List.replicate (c * (x.length + 1) ^ k) true) := by
  have hpow : ∀ m : Nat, PolyFn (fun x => List.replicate ((x.length + 1) ^ m) true) := by
    intro m; induction m with
    | zero => simpa using PolyFn.const [true]
    | succ m ih =>
        have hstep := PolyFn.append (PolyFn.snd (PolyFn.snd PolyFn.id))
          (PolyFn.repTrueLen (PolyFn.cons true (PolyFn.fst PolyFn.id)))
        refine (PolyFn.loopNat ih (PolyFn.const []) hstep 1 1 (fun _ _ _ _ => by simp)).congr fun x => ?_
        have haux : ∀ n, iterLoop (fun y => sndWord (sndWord y) ++
            List.replicate ((fstWord y).length + 1) true) x n [] = List.replicate (n * (x.length + 1)) true := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
              rw [iterLoop_succ, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, ihn,
                ← List.replicate_add, Nat.succ_mul]
        simpa [Nat.pow_succ] using haux ((x.length + 1) ^ m)
  induction c with
  | zero => simpa using PolyFn.const []
  | succ c ihc =>
      exact (PolyFn.append ihc (hpow k)).congr fun x => by rw [← List.replicate_add, Nat.succ_mul]

/-- Binary encoding `natToBits (f x).length` is `PolyFn`. -/
theorem PolyFn.lenBits {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => natToBits (f x).length) := by
  have hloop := PolyFn.loopNat hf (PolyFn.const [])
    (PolyFn.unary .incBits (PolyFn.snd (PolyFn.snd PolyFn.id))) 1 0
    (fun _ _ acc _ => by simpa [evalUnaryOp] using natToBits_succ_length_le acc)
  refine hloop.congr fun x => ?_
  have haux : ∀ n, iterLoop (fun y => natToBits (bitsToNat (sndWord (sndWord y)) + 1)) x n [] =
      natToBits n := by
    intro n; induction n with
    | zero => simp [natToBits]
    | succ n ih => rw [iterLoop_succ, sndWord_pairWord, sndWord_pairWord, ih, bitsToNat_natToBits]
  exact haux (f x).length

/-- Comparing lengths `[(f x).length ≤ (g x).length]` is `PolyFn`. -/
theorem PolyFn.lenLe {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [decide ((f x).length ≤ (g x).length)]) :=
  (PolyFn.binary .ltNat (PolyFn.lenBits hf) (PolyFn.unary .incBits (PolyFn.lenBits hg))).congr
    fun x => by simp [evalBinOp, evalUnaryOp]; omega

/-- Any finite lookup table `List (Word × Bool)` is `PolyFn`. -/
theorem PolyFn.finiteTable (tbl : List (Word × Bool)) :
    PolyFn (fun x => [match tbl.find? (fun p => p.1 == x) with | some p => p.2 | none => false]) := by
  induction tbl with
  | nil => exact (PolyFn.const [false]).congr fun _ => rfl
  | cons hd tl ih =>
      refine (PolyFn.ite (PolyFn.eqW (PolyFn.const hd.1) PolyFn.id)
        (PolyFn.const [hd.2]) ih).congr fun x => ?_
      by_cases h : (hd.1 == x) = true <;> simp [List.find?, h, isTrueHead]

/-- Deterministic polynomial time `P`. -/
def InP (L : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, L x = isTrueHead (f x)

/-- Nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Word → Word) (c k : Nat), PolyFn V ∧
    ∀ x : Word, L x = true ↔
      ∃ wit : Word, wit.length ≤ c * (x.length + 1) ^ k ∧ isTrueHead (V (pairWord x wit)) = true

/-- Deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : Nat), OracleFree p = true ∧ ClosedAt 1 p = true ∧
    ∀ x : Word, RunsIn p emptyOracle [x] (2 ^ (c * (x.length + 1))) [L x]

/-- Nondeterministic linear-exponential time `NE = NTIME(2^{O(n)})`. -/
def InNE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c d : Nat), OracleFree p = true ∧ ClosedAt 1 p = true ∧
    ∀ x : Word, L x = true ↔
      ∃ wit : Word, wit.length ≤ 2 ^ (d * (x.length + 1)) ∧
        RunsIn p emptyOracle [pairWord x wit] (2 ^ (c * (x.length + 1))) [true]

/-- Any polynomial `c * (n + 1) ^ k` is bounded by `2 ^ (d * (n + 1))`. -/
theorem poly_le_two_pow_linear (c k : Nat) :
    ∃ d : Nat, ∀ n : Nat, c * (n + 1) ^ k ≤ 2 ^ (d * (n + 1)) := by
  refine ⟨c + k + 1, fun n => ?_⟩
  have h1 : n + 1 ≤ 2 ^ (n + 1) := le_of_lt Nat.lt_two_pow_self
  have h2 : c ≤ 2 ^ (c * (n + 1)) :=
    le_trans (Nat.le_mul_of_pos_right c (Nat.succ_pos n)) (le_of_lt Nat.lt_two_pow_self)
  have h3 : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ (k * (n + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc c * (n + 1) ^ k ≤ 2 ^ (c * (n + 1)) * 2 ^ (k * (n + 1)) := Nat.mul_le_mul h2 h3
    _ = 2 ^ (c * (n + 1) + k * (n + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((c + k + 1) * (n + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem sq_le_two_pow (q : Nat) (hq : 4 ≤ q) : q * q ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 4
      · have : m = 3 := by omega
        subst this; decide
      · have hih := ih (by omega); rw [Nat.pow_succ]; nlinarith

/-- Any polynomial `c * (n + 1) ^ k` is eventually bounded by `2 ^ n`. -/
theorem poly_le_two_pow_eventually (c k : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → c * (n + 1) ^ k ≤ 2 ^ n := by
  let d := k + 1
  let Q := max 4 (max (2 * d) c)
  refine ⟨d * Q, fun n hn => ?_⟩
  let q := n / d
  have hq : Q ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [Nat.mul_comm]; exact hn)
  have hsq : q * q ≤ 2 ^ q := sq_le_two_pow q (le_trans (le_max_left _ _) hq)
  have hq2d : 2 * d ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqc : c ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  have hlt : n < d * (q + 1) := by
    have hdm := Nat.div_add_mod n d; have hml := Nat.mod_lt n (by omega : 0 < d)
    dsimp only [q]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hn1 : n + 1 ≤ 2 ^ q := by
    have : d * (q + 1) ≤ 2 * d * q := by nlinarith
    have : 2 * d * q ≤ q * q := Nat.mul_le_mul_right q hq2d
    omega
  calc c * (n + 1) ^ k ≤ 2 ^ q * (2 ^ q) ^ k :=
        Nat.mul_le_mul (le_trans hqc (le_of_lt Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hn1 k)
    _ = 2 ^ (d * q) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; dsimp only [d]; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n d)

/-- Concrete `WordProg` computing `List.replicate (2 ^ (d * (x.length + 1))) true` in `2^{O(|x|)}`. -/
theorem exists_expPad_prog (d : Nat) :
    ∃ (p : WordProg) (C : Nat), OracleFree p = true ∧ ClosedAt 1 p = true ∧
      ∀ x : Word, RunsIn p emptyOracle [x] (2 ^ (C * (x.length + 1)))
        (List.replicate (2 ^ (d * (x.length + 1))) true) := by
  obtain ⟨pc, cc, kc, hofc, hclc, hrunc⟩ := show PolyFn (fun x => List.replicate (d * (x.length + 1)) true)
    from by simpa [Nat.pow_one] using PolyFn.polyPad d 1
  obtain ⟨dc, hdc⟩ := poly_le_two_pow_linear cc kc
  let step : WordProg := .binary .appendW (.var 1) (.var 1)
  refine ⟨.loopCount pc (.const [true]) step, dc + 2 * d + 6,
    by simp [step, OracleFree, hofc], by simp [step, ClosedAt, hclc], fun x => ?_⟩
  let f (i : Nat) : Word := List.replicate (2 ^ i) true
  have hstep : ∀ i < d * (x.length + 1),
      RunsIn step emptyOracle (natToBits i :: f i :: [x]) (2 * 2 ^ (d * (x.length + 1)) + 3) (f (i + 1)) := by
    intro i hi
    have hr := RunsIn.binary .appendW (RunsIn.var emptyOracle (natToBits i :: f i :: [x]) 1)
      (RunsIn.var emptyOracle (natToBits i :: f i :: [x]) 1)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hr
    have hpow : 2 ^ i ≤ 2 ^ (d * (x.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hfeq : evalBinOp .appendW (f i) (f i) = f (i + 1) := by
      simp only [evalBinOp, f]; rw [← List.replicate_add]; congr 1; rw [Nat.pow_succ]; omega
    rw [hfeq] at hr
    exact hr.mono (by simp [binOpCost, f]; omega)
  have hrun := RunsIn.loopCount f (hrunc x) (RunsIn.const emptyOracle [x] [true]) rfl
    (by simpa [List.length_replicate] using hstep)
  simp only [List.length_replicate] at hrun
  refine hrun.mono ?_
  have h1 : cc * (x.length + 1) ^ kc ≤ 2 ^ (dc * (x.length + 1)) := hdc x.length
  have h2 : d * (x.length + 1) ≤ 2 ^ (d * (x.length + 1)) := le_of_lt Nat.lt_two_pow_self
  have h3 : (d * (x.length + 1)) * (2 * 2 ^ (d * (x.length + 1)) + 3 + 1) ≤
      6 * 2 ^ (2 * d * (x.length + 1)) := by
    have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_two_pow
    calc (d * (x.length + 1)) * (2 * 2 ^ (d * (x.length + 1)) + 3 + 1)
        ≤ 2 ^ (d * (x.length + 1)) * (6 * 2 ^ (d * (x.length + 1))) :=
          Nat.mul_le_mul h2 (by omega)
      _ = 6 * 2 ^ (2 * d * (x.length + 1)) := by
          rw [Nat.mul_left_comm, ← Nat.pow_add]; congr 2; ring
  have h4 : 2 ^ (dc * (x.length + 1)) ≤ 2 ^ ((dc + 2 * d) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h5 : 2 ^ (2 * d * (x.length + 1)) ≤ 2 ^ ((dc + 2 * d) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h6 : 16 * 2 ^ ((dc + 2 * d) * (x.length + 1)) ≤ 2 ^ ((dc + 2 * d + 6) * (x.length + 1)) := by
    have : 16 = 2 ^ 4 := by decide
    rw [this, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
  have hpos : 1 ≤ 2 ^ ((dc + 2 * d) * (x.length + 1)) := Nat.one_le_two_pow
  simp only [List.length_singleton]; omega

/-- Lifting any `PolyFn` evaluated on an exponentially padded input into `InE`. -/
theorem InE_of_PolyFn_expPad {g : Word → Word} (hg : PolyFn g) (d : Nat) {L : Lang}
    (hL : ∀ x : Word,
      L x = isTrueHead (g (pairWord x (List.replicate (2 ^ (d * (x.length + 1))) true)))) :
    InE L := by
  have hgB : PolyFn (fun y => [isTrueHead (g y)]) :=
    (PolyFn.ite hg (PolyFn.const [true]) (PolyFn.const [false])).congr fun y => by
      cases isTrueHead (g y) <;> rfl
  obtain ⟨pp, cp, hofp, hclp, hrunp⟩ := exists_expPad_prog d
  rcases hgB with ⟨pg, cg, kg, hofg, hclg, hrung⟩
  obtain ⟨dg, hdg⟩ := poly_le_two_pow_linear cg kg
  let C := cp + dg + (d + 3) * (kg + 1) + 8
  refine ⟨.letE (.binary .pairW (.var 0) pp) pg, C, by simp [OracleFree, hofp, hofg],
    by simp [ClosedAt, hclp, ClosedAt_mono (by omega : 1 ≤ 2) pg hclg], fun x => ?_⟩
  let arg := pairWord x (List.replicate (2 ^ (d * (x.length + 1))) true)
  have hr : RunsIn (.letE (.binary .pairW (.var 0) pp) pg) emptyOracle [x]
      ((1 + 2 ^ (cp * (x.length + 1)) + binOpCost .pairW x (List.replicate (2 ^ (d * (x.length + 1))) true) + 1) +
        cg * (arg.length + 1) ^ kg + 1) [L x] := by
    rw [hL x]
    exact RunsIn.letE (RunsIn.binary .pairW (RunsIn.var _ _ 0) (hrunp x))
      (by rcases hrung arg with ⟨r, hr⟩; exact ⟨r, by rwa [evalProg_closedAt1 hclg]⟩)
  refine hr.mono ?_
  have harg_len : arg.length + 1 ≤ 2 ^ ((d + 3) * (x.length + 1)) := by
    have h2 : 2 * x.length + 2 ≤ 2 ^ (2 * (x.length + 1)) := by
      have hx : x.length + 1 ≤ 2 ^ (x.length + 1) := le_of_lt Nat.lt_two_pow_self
      calc 2 * x.length + 2 = 2 * (x.length + 1) := by ring
        _ ≤ 2 * 2 ^ (x.length + 1) := Nat.mul_le_mul_left 2 hx
        _ = 2 ^ (x.length + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        _ ≤ 2 ^ (2 * (x.length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (2 * (x.length + 1)) ≤ 2 ^ ((d + 2) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h4 : 2 ^ (d * (x.length + 1)) ≤ 2 ^ ((d + 2) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h5 : 2 * 2 ^ ((d + 2) * (x.length + 1)) ≤ 2 ^ ((d + 3) * (x.length + 1)) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; apply Nat.pow_le_pow_right (by decide); nlinarith
    simp only [arg, pairWord_length, List.length_replicate]; omega
  have hg_fuel : cg * (arg.length + 1) ^ kg ≤ 2 ^ ((dg + (d + 3) * kg) * (x.length + 1)) := by
    have hcg : cg ≤ 2 ^ (dg * (x.length + 1)) :=
      le_trans (Nat.le_mul_of_pos_right cg (Nat.one_le_pow _ _ (by omega))) (hdg x.length)
    have hpow : (arg.length + 1) ^ kg ≤ 2 ^ (((d + 3) * kg) * (x.length + 1)) := by
      calc (arg.length + 1) ^ kg ≤ (2 ^ ((d + 3) * (x.length + 1))) ^ kg := Nat.pow_le_pow_left harg_len kg
        _ = 2 ^ (((d + 3) * kg) * (x.length + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
    calc cg * (arg.length + 1) ^ kg ≤ 2 ^ (dg * (x.length + 1)) * 2 ^ (((d + 3) * kg) * (x.length + 1)) :=
          Nat.mul_le_mul hcg hpow
      _ = 2 ^ ((dg + (d + 3) * kg) * (x.length + 1)) := by rw [← Nat.pow_add]; congr 1; ring
  let E := cp + dg + (d + 3) * (kg + 1)
  have h1 : 2 ^ (cp * (x.length + 1)) ≤ 2 ^ (E * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [E]; omega))
  have h2 : arg.length + 1 ≤ 2 ^ (E * (x.length + 1)) :=
    le_trans harg_len (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [E]; nlinarith)))
  have h3 : cg * (arg.length + 1) ^ kg ≤ 2 ^ (E * (x.length + 1)) :=
    le_trans hg_fuel (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [E]; nlinarith)))
  have h4 : 8 * 2 ^ (E * (x.length + 1)) ≤ 2 ^ (C * (x.length + 1)) := by
    have : 8 = 2 ^ 3 := by decide
    rw [this, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp only [C, E]; nlinarith
  have hpos : 1 ≤ 2 ^ (E * (x.length + 1)) := Nat.one_le_two_pow
  simp only [binOpCost, arg, pairWord_length, List.length_replicate] at *; omega

/-- Every language in `InP` belongs to `InNP`. -/
theorem InP_subset_InNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf, hLf⟩
  refine ⟨fun y => f (fstWord y), 0, 0, hf.comp (PolyFn.fst PolyFn.id), fun x => ?_⟩
  exact ⟨fun hx => ⟨[], by simp, by simpa [hLf x] using hx⟩, fun ⟨_, _, h⟩ => by simpa [hLf x] using h⟩

/-- Every language in `InP` belongs to `InE`. -/
theorem InP_subset_InE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨f, hf, hLf⟩
  exact InE_of_PolyFn_expPad (hf.comp (PolyFn.fst PolyFn.id)) 0 (fun x => by simp [hLf x])

/-- Every language in `InE` belongs to `InNE`. -/
theorem InE_subset_InNE {L : Lang} (hL : InE L) : InNE L := by
  rcases hL with ⟨p, c, hof, hcl, hrun⟩
  refine ⟨.letE (.unary .fstW (.var 0)) p, c + 4, 0, by simp [OracleFree, hof],
    by simp [ClosedAt, ClosedAt_mono (by omega : 1 ≤ 2) p hcl], fun x => ?_⟩
  have hev : ∀ wit : Word, wit.length ≤ 1 →
      RunsIn (.letE (.unary .fstW (.var 0)) p) emptyOracle [pairWord x wit]
        (2 ^ ((c + 4) * (x.length + 1))) [L x] := by
    intro wit hwit
    have hr := RunsIn.letE (RunsIn.unary .fstW (RunsIn.var emptyOracle [pairWord x wit] 0))
      (by rcases hrun x with ⟨r, hr⟩; exact ⟨r, by simpa [evalUnaryOp] using
        (evalProg_closedAt1 hcl x [pairWord x wit]).symm ▸ hr⟩)
    refine hr.mono ?_
    have h1 : (pairWord x wit).length ≤ 2 * (x.length + 1) := by simp; omega
    have h2 : 2 * (x.length + 1) ≤ 2 ^ ((c + 2) * (x.length + 1)) :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have h3 : 2 ^ (c * (x.length + 1)) ≤ 2 ^ ((c + 2) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h4 : 4 * 2 ^ ((c + 2) * (x.length + 1)) ≤ 2 ^ ((c + 4) * (x.length + 1)) := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
    have hpos : 1 ≤ 2 ^ ((c + 2) * (x.length + 1)) := Nat.one_le_two_pow
    simp only [unaryOpCost, List.getD_cons_zero]; omega
  constructor
  · intro hx; exact ⟨[], by simp, by simpa [hx] using hev [] (by simp)⟩
  · rintro ⟨wit, hwit, ⟨r, hr⟩⟩
    obtain ⟨r', hr'⟩ := hev wit (by simpa using hwit)
    exact (List.cons.inj (evalProg_det hr hr')).1.symm

/-- Predicate checking that `simRun c a b` both halted and returned a `true`-headed word. -/
def simAccepts (c a : Word) (b : Nat) : Bool :=
  isTrueHead (simRun c a b) && isTrueHead (simRun c a b).tail

/-- `simAccepts (natToBits (encodeProg p)) a b = true` iff `p` halts on `a` within `b` steps with
a `true`-headed result. -/
theorem simAccepts_encodeProg_iff (p : WordProg) (a : Word) (b : Nat) :
    simAccepts (natToBits (encodeProg p)) a b = true ↔
      ∃ res r, evalProg b emptyOracle [a] p = some (res, r) ∧ isTrueHead res = true := by
  unfold simAccepts simRun
  rw [bitsToNat_natToBits, decodeProg_encodeProg]
  cases h : evalProg b emptyOracle [a] p with
  | none => simp [isTrueHead]
  | some pr =>
      rcases pr with ⟨res, r⟩
      simp [isTrueHead]

/-- Polynomial-time many-one (Karp–Levin) reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time non-adaptive truth-table reducibility `A ≤_{tt}^p B`. -/
def PolyTTRed (A B : Lang) : Prop :=
  ∃ (cnt qfn evalTT : Word → Word), PolyFn cnt ∧ PolyFn qfn ∧ PolyFn evalTT ∧
    ∀ x : Word, A x =
      isTrueHead (evalTT (pairWord x ((List.range (cnt x).length).map fun i =>
        B (qfn (pairWord x (natToBits i))))))

/-- Polynomial-time adaptive Turing (Cook) reducibility `A ≤_T^p B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (c k : Nat), ClosedAt 1 p = true ∧
    ∀ x : Word, RunsIn p B [x] (c * (x.length + 1) ^ k) [A x]

/-- Reflexivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed_refl (A : Lang) : PolyManyOneRed A A := ⟨fun x => x, PolyFn.id, fun _ => rfl⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed_trans {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) : PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf, hAB⟩; rcases h2 with ⟨g, hg, hBC⟩
  exact ⟨fun x => g (f x), hg.comp hf, fun x => by rw [hAB x, hBC (f x)]⟩

/-- Left composition of `PolyManyOneRed` with `PolyTTRed`. -/
theorem PolyManyOneRed_trans_PolyTTRed {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyTTRed B C) : PolyTTRed A C := by
  rcases h1 with ⟨f, hf, hAB⟩; rcases h2 with ⟨cnt, qfn, ev, hcnt, hqfn, hev, hBC⟩
  refine ⟨fun x => cnt (f x), fun y => qfn (pairWord (f (fstWord y)) (sndWord y)),
    fun y => ev (pairWord (f (fstWord y)) (sndWord y)), hcnt.comp hf,
    hqfn.comp (PolyFn.pair (hf.comp (PolyFn.fst PolyFn.id)) (PolyFn.snd PolyFn.id)),
    hev.comp (PolyFn.pair (hf.comp (PolyFn.fst PolyFn.id)) (PolyFn.snd PolyFn.id)),
    fun x => by simpa [hAB x] using hBC (f x)⟩

/-- Every `≤_m^p` reduction is a `1`-query `≤_{tt}^p` reduction. -/
theorem PolyManyOneRed_implies_PolyTTRed {A B : Lang} (h : PolyManyOneRed A B) : PolyTTRed A B := by
  rcases h with ⟨f, hf, hAB⟩
  refine ⟨fun _ => [true], fun y => f (fstWord y), fun y => sndWord y, PolyFn.const [true],
    hf.comp (PolyFn.fst PolyFn.id), PolyFn.snd PolyFn.id, fun x => ?_⟩
  cases hB : B (f x) <;> simp [hAB x, hB, isTrueHead]

/-! ## Section 4: Exact Rational Martingales (`RatCode`, `RatMartingale`) and `p`-Measure Zero -/

/-- Exact nonnegative rational code `(num, denPred)` representing `num / (denPred + 1) : ℚ`. -/
structure RatCode where
  num : Nat
  denPred : Nat
  deriving DecidableEq, Repr

/-- Exact nonnegative value of a `RatCode` in `ℚ`. -/
def RatCode.val (r : RatCode) : ℚ := (r.num : ℚ) / ((r.denPred + 1 : Nat) : ℚ)

/-- Every `RatCode` denotes a nonnegative rational number. -/
theorem RatCode.val_nonneg (r : RatCode) : 0 ≤ r.val := by
  unfold RatCode.val; positivity

/-- Self-delimiting binary encoding of a `RatCode`. -/
def encodeRatCode (r : RatCode) : Word := pairWord (natToBits r.num) (natToBits r.denPred)

/-- Total binary decoder inverting `encodeRatCode`. -/
def decodeRatCode (w : Word) : RatCode := ⟨bitsToNat (fstWord w), bitsToNat (sndWord w)⟩

/-- Round-trip law: `decodeRatCode (encodeRatCode r) = r`. -/
@[simp] theorem decodeRatCode_encodeRatCode (r : RatCode) :
    decodeRatCode (encodeRatCode r) = r := by
  simp [decodeRatCode, encodeRatCode]

/-- Exact rational addition on `RatCode`. -/
def addRatCode (r₁ r₂ : RatCode) : RatCode :=
  ⟨r₁.num * (r₂.denPred + 1) + r₂.num * (r₁.denPred + 1),
   (r₁.denPred + 1) * (r₂.denPred + 1) - 1⟩

/-- Exact rational subtraction on `RatCode` (truncated at `0` if `r₁.val < r₂.val`). -/
def subRatCode (r₁ r₂ : RatCode) : RatCode :=
  ⟨r₁.num * (r₂.denPred + 1) - r₂.num * (r₁.denPred + 1),
   (r₁.denPred + 1) * (r₂.denPred + 1) - 1⟩

/-- Exact rational multiplication on `RatCode`. -/
def mulRatCode (r₁ r₂ : RatCode) : RatCode :=
  ⟨r₁.num * r₂.num, (r₁.denPred + 1) * (r₂.denPred + 1) - 1⟩

/-- Exact rational division on `RatCode`, returning `1` (`⟨1, 0⟩`) when the divisor is `0`. -/
def divRatCode (r₁ r₂ : RatCode) : RatCode :=
  if r₂.num = 0 then ⟨1, 0⟩
  else ⟨r₁.num * (r₂.denPred + 1), (r₁.denPred + 1) * r₂.num - 1⟩

/-- Exact rational `≤` comparison on `RatCode`. -/
def leRatCode (r₁ r₂ : RatCode) : Bool :=
  decide (r₁.num * (r₂.denPred + 1) ≤ r₂.num * (r₁.denPred + 1))

/-- Exact halving-by-`2^k` operation on `RatCode`. -/
def divPow2RatCode (r : RatCode) (k : Nat) : RatCode :=
  ⟨r.num, (r.denPred + 1) * 2 ^ k - 1⟩

/-- Exact value of `addRatCode`. -/
@[simp] theorem addRatCode_val (r₁ r₂ : RatCode) :
    (addRatCode r₁ r₂).val = r₁.val + r₂.val := by
  have hd : 1 ≤ (r₁.denPred + 1) * (r₂.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold addRatCode RatCode.val
  rw [Nat.sub_add_cancel hd]
  have h1 : ((r₁.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h2 : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp

/-- Exact value of `subRatCode` whenever `r₂.val ≤ r₁.val`. -/
theorem subRatCode_val {r₁ r₂ : RatCode} (h : r₂.val ≤ r₁.val) :
    (subRatCode r₁ r₂).val = r₁.val - r₂.val := by
  have hd : 1 ≤ (r₁.denPred + 1) * (r₂.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h1 : (0 : ℚ) < ((r₁.denPred + 1 : Nat) : ℚ) := by positivity
  have h2 : (0 : ℚ) < ((r₂.denPred + 1 : Nat) : ℚ) := by positivity
  have hnat : r₂.num * (r₁.denPred + 1) ≤ r₁.num * (r₂.denPred + 1) := by
    have hq : (r₂.num : ℚ) * ((r₁.denPred + 1 : Nat) : ℚ) ≤
        (r₁.num : ℚ) * ((r₂.denPred + 1 : Nat) : ℚ) := by
      unfold RatCode.val at h
      exact (div_le_div_iff₀ h2 h1).mp h
    exact_mod_cast hq
  unfold subRatCode RatCode.val
  rw [Nat.sub_add_cancel hd, Nat.cast_sub hnat]
  have h1' : ((r₁.denPred + 1 : Nat) : ℚ) ≠ 0 := ne_of_gt h1
  have h2' : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := ne_of_gt h2
  push_cast; field_simp

/-- Exact value of `mulRatCode`. -/
@[simp] theorem mulRatCode_val (r₁ r₂ : RatCode) :
    (mulRatCode r₁ r₂).val = r₁.val * r₂.val := by
  have hd : 1 ≤ (r₁.denPred + 1) * (r₂.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold mulRatCode RatCode.val
  rw [Nat.sub_add_cancel hd]
  have h1 : ((r₁.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h2 : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp

/-- Exact value of `divRatCode` on positive divisors. -/
theorem divRatCode_val_of_pos {r₁ r₂ : RatCode} (h : 0 < r₂.val) :
    (divRatCode r₁ r₂).val = r₁.val / r₂.val := by
  have hne : r₂.num ≠ 0 := by
    intro h0; unfold RatCode.val at h; simp [h0] at h
  have hd : 1 ≤ (r₁.denPred + 1) * r₂.num := Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hne)
  unfold divRatCode RatCode.val
  simp only [hne, ↓reduceIte]
  rw [Nat.sub_add_cancel hd]
  have h1 : ((r₁.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h2 : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h3 : (r₂.num : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  push_cast; field_simp

/-- Exact value of `divRatCode` when the divisor is `0`. -/
theorem divRatCode_val_of_zero {r₁ r₂ : RatCode} (h : r₂.val = 0) :
    (divRatCode r₁ r₂).val = 1 := by
  have h0 : r₂.num = 0 := by
    unfold RatCode.val at h
    have hd : ((r₂.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have := (div_eq_zero_iff.mp h).resolve_right hd
    exact Nat.cast_eq_zero.mp this
  simp [divRatCode, h0, RatCode.val]

/-- Exact soundness of `leRatCode`. -/
theorem leRatCode_iff (r₁ r₂ : RatCode) : leRatCode r₁ r₂ = true ↔ r₁.val ≤ r₂.val := by
  have h1 : (0 : ℚ) < ((r₁.denPred + 1 : Nat) : ℚ) := by positivity
  have h2 : (0 : ℚ) < ((r₂.denPred + 1 : Nat) : ℚ) := by positivity
  unfold leRatCode RatCode.val
  rw [decide_eq_true_eq, div_le_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

/-- Exact value of `divPow2RatCode`. -/
@[simp] theorem divPow2RatCode_val (r : RatCode) (k : Nat) :
    (divPow2RatCode r k).val = r.val / ((2 ^ k : Nat) : ℚ) := by
  have hd : 1 ≤ (r.denPred + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos k)
  unfold divPow2RatCode RatCode.val
  rw [Nat.sub_add_cancel hd]
  have h1 : ((r.denPred + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have h2 : ((2 ^ k : Nat) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp

/-- Encoding length bound for `addRatCode` and `subRatCode`. -/
theorem encodeRatCode_add_length_le (r₁ r₂ : RatCode) :
    (encodeRatCode (addRatCode r₁ r₂)).length ≤
      3 * ((encodeRatCode r₁).length + (encodeRatCode r₂).length + 4) := by
  have hn1 := natToBits_bitsToNat_length_le (natToBits r₁.num)
  have hd1 := natToBits_succ_length_le (natToBits r₁.denPred)
  have hd2 := natToBits_succ_length_le (natToBits r₂.denPred)
  have hm1 := natToBits_mul_length_le (natToBits r₁.num) (natToBits (r₂.denPred + 1))
  have hm2 := natToBits_mul_length_le (natToBits r₂.num) (natToBits (r₁.denPred + 1))
  have hadd := natToBits_add_length_le (natToBits (r₁.num * (r₂.denPred + 1)))
    (natToBits (r₂.num * (r₁.denPred + 1)))
  have hden := natToBits_mul_length_le (natToBits (r₁.denPred + 1)) (natToBits (r₂.denPred + 1))
  have hsub : (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1) - 1)).length ≤
      (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1))).length :=
    natToBits_length_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ 1)
      (by simpa using bitsToNat_lt_two_pow (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1)))))
  simp only [bitsToNat_natToBits] at hm1 hm2 hadd hden hd1 hd2
  simp only [encodeRatCode, addRatCode, pairWord_length] at *
  omega

/-- Encoding length bound for `mulRatCode`. -/
theorem encodeRatCode_mul_length_le (r₁ r₂ : RatCode) :
    (encodeRatCode (mulRatCode r₁ r₂)).length ≤
      (encodeRatCode r₁).length + (encodeRatCode r₂).length + 4 := by
  have hd1 := natToBits_succ_length_le (natToBits r₁.denPred)
  have hd2 := natToBits_succ_length_le (natToBits r₂.denPred)
  have hnum := natToBits_mul_length_le (natToBits r₁.num) (natToBits r₂.num)
  have hden := natToBits_mul_length_le (natToBits (r₁.denPred + 1)) (natToBits (r₂.denPred + 1))
  have hsub : (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1) - 1)).length ≤
      (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1))).length :=
    natToBits_length_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ 1)
      (by simpa using bitsToNat_lt_two_pow (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1)))))
  simp only [bitsToNat_natToBits] at hd1 hd2 hnum hden
  simp only [encodeRatCode, mulRatCode, pairWord_length] at *
  omega

/-- `PolyFn` combinator for exact rational addition. -/
theorem PolyFn.addRat {f g : Word → RatCode}
    (hf : PolyFn (fun x => encodeRatCode (f x)))
    (hg : PolyFn (fun x => encodeRatCode (g x))) :
    PolyFn (fun x => encodeRatCode (addRatCode (f x) (g x))) := by
  have hn1 := PolyFn.fst hf; have hd1 := PolyFn.unary .incBits (PolyFn.snd hf)
  have hn2 := PolyFn.fst hg; have hd2 := PolyFn.unary .incBits (PolyFn.snd hg)
  refine (PolyFn.pair (PolyFn.binary .addNat (PolyFn.binary .mulNat hn1 hd2)
      (PolyFn.binary .mulNat hn2 hd1))
    (PolyFn.unary .decBits (PolyFn.binary .mulNat hd1 hd2))).congr fun x => ?_
  simp [encodeRatCode, addRatCode, evalBinOp, evalUnaryOp]

/-- `PolyFn` combinator for exact rational subtraction. -/
theorem PolyFn.subRat {f g : Word → RatCode}
    (hf : PolyFn (fun x => encodeRatCode (f x)))
    (hg : PolyFn (fun x => encodeRatCode (g x))) :
    PolyFn (fun x => encodeRatCode (subRatCode (f x) (g x))) := by
  have hn1 := PolyFn.fst hf; have hd1 := PolyFn.unary .incBits (PolyFn.snd hf)
  have hn2 := PolyFn.fst hg; have hd2 := PolyFn.unary .incBits (PolyFn.snd hg)
  refine (PolyFn.pair (PolyFn.binary .subNat (PolyFn.binary .mulNat hn1 hd2)
      (PolyFn.binary .mulNat hn2 hd1))
    (PolyFn.unary .decBits (PolyFn.binary .mulNat hd1 hd2))).congr fun x => ?_
  simp [encodeRatCode, subRatCode, evalBinOp, evalUnaryOp]

/-- `PolyFn` combinator for exact rational multiplication. -/
theorem PolyFn.mulRat {f g : Word → RatCode}
    (hf : PolyFn (fun x => encodeRatCode (f x)))
    (hg : PolyFn (fun x => encodeRatCode (g x))) :
    PolyFn (fun x => encodeRatCode (mulRatCode (f x) (g x))) := by
  have hn1 := PolyFn.fst hf; have hd1 := PolyFn.unary .incBits (PolyFn.snd hf)
  have hn2 := PolyFn.fst hg; have hd2 := PolyFn.unary .incBits (PolyFn.snd hg)
  refine (PolyFn.pair (PolyFn.binary .mulNat hn1 hn2)
    (PolyFn.unary .decBits (PolyFn.binary .mulNat hd1 hd2))).congr fun x => ?_
  simp [encodeRatCode, mulRatCode, evalBinOp, evalUnaryOp]

/-- `PolyFn` combinator for exact rational division (`0`-divisor returns `1`). -/
theorem PolyFn.divRat {f g : Word → RatCode}
    (hf : PolyFn (fun x => encodeRatCode (f x)))
    (hg : PolyFn (fun x => encodeRatCode (g x))) :
    PolyFn (fun x => encodeRatCode (divRatCode (f x) (g x))) := by
  have hn1 := PolyFn.fst hf; have hd1 := PolyFn.unary .incBits (PolyFn.snd hf)
  have hn2 := PolyFn.fst hg; have hd2 := PolyFn.unary .incBits (PolyFn.snd hg)
  refine (PolyFn.ite (PolyFn.binary .ltNat (PolyFn.const []) hn2)
    (PolyFn.pair (PolyFn.binary .mulNat hn1 hd2) (PolyFn.unary .decBits (PolyFn.binary .mulNat hd1 hn2)))
    (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun x => ?_
  by_cases h0 : (g x).num = 0
  · simp [encodeRatCode, divRatCode, evalBinOp, h0, bitsToNat]
  · have hpos : 0 < (g x).num := Nat.pos_of_ne_zero h0
    simp [encodeRatCode, divRatCode, evalBinOp, evalUnaryOp, h0, hpos, bitsToNat]

/-- `PolyFn` combinator for exact rational `≤` comparison. -/
theorem PolyFn.leRat {f g : Word → RatCode}
    (hf : PolyFn (fun x => encodeRatCode (f x)))
    (hg : PolyFn (fun x => encodeRatCode (g x))) :
    PolyFn (fun x => [leRatCode (f x) (g x)]) := by
  have hn1 := PolyFn.fst hf; have hd1 := PolyFn.unary .incBits (PolyFn.snd hf)
  have hn2 := PolyFn.fst hg; have hd2 := PolyFn.unary .incBits (PolyFn.snd hg)
  refine (PolyFn.binary .ltNat (PolyFn.binary .mulNat hn1 hd2)
    (PolyFn.unary .incBits (PolyFn.binary .mulNat hn2 hd1))).congr fun x => ?_
  simp [encodeRatCode, leRatCode, evalBinOp, evalUnaryOp]; omega

/-- Pure-`ℚ` rational martingale function over binary characteristic prefixes. -/
abbrev RatMartingale := Word → ℚ

/-- Exact martingale predicate: nonnegative everywhere and satisfying
`d (w ++ [false]) + d (w ++ [true]) = 2 * d w` for every prefix `w`. -/
def IsMartingale (d : RatMartingale) : Prop :=
  (∀ w : Word, 0 ≤ d w) ∧ ∀ w : Word, d (w ++ [false]) + d (w ++ [true]) = 2 * d w

/-- Supermartingale predicate: nonnegative everywhere and satisfying
`d (w ++ [false]) + d (w ++ [true]) ≤ 2 * d w` for every prefix `w`. -/
def IsSuperMartingale (d : RatMartingale) : Prop :=
  (∀ w : Word, 0 ≤ d w) ∧ ∀ w : Word, d (w ++ [false]) + d (w ++ [true]) ≤ 2 * d w

/-- Every exact martingale is a supermartingale. -/
theorem IsMartingale.toSuper {d : RatMartingale} (hd : IsMartingale d) : IsSuperMartingale d :=
  ⟨hd.1, fun w => le_of_eq (hd.2 w)⟩

/-- Exact multi-step conservation of martingales:
`∑_{y ∈ wordsOfLen k} d (w ++ y) = (2 ^ k : ℚ) * d w`. -/
theorem martingale_sum_extensions {d : RatMartingale} (hd : IsMartingale d) (w : Word) (k : Nat) :
    ((wordsOfLen k).map fun y => d (w ++ y)).sum = ((2 ^ k : Nat) : ℚ) * d w := by
  induction k generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
      simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      have h0 : ((wordsOfLen k).map fun y => d (w ++ (false :: y))).sum =
          ((2 ^ k : Nat) : ℚ) * d (w ++ [false]) := by
        simpa [List.append_assoc] using ih (w ++ [false])
      have h1 : ((wordsOfLen k).map fun y => d (w ++ (true :: y))).sum =
          ((2 ^ k : Nat) : ℚ) * d (w ++ [true]) := by
        simpa [List.append_assoc] using ih (w ++ [true])
      rw [h0, h1, ← mul_add, hd.2 w]
      push_cast [Nat.pow_succ]; ring

/-- Once a nonnegative martingale hits `0` at prefix `w`, it remains `0` on every extension `w ++ y`. -/
theorem martingale_zero_stays_zero {d : RatMartingale} (hd : IsMartingale d) {w : Word}
    (h0 : d w = 0) (y : Word) : d (w ++ y) = 0 := by
  induction y generalizing w with
  | nil => simpa using h0
  | cons b bs ih =>
      have hsum := hd.2 w
      rw [h0, mul_zero] at hsum
      have hf := hd.1 (w ++ [false]); have ht := hd.1 (w ++ [true])
      cases b with
      | false =>
          have hwf : d (w ++ [false]) = 0 := by linarith
          simpa [List.append_assoc] using ih hwf
      | true =>
          have hwt : d (w ++ [true]) = 0 := by linarith
          simpa [List.append_assoc] using ih hwt

/-- Unbounded success of a martingale `d` on a language `A`: `limsup_k d (charPrefix A k) = ∞`. -/
def Succeeds (d : RatMartingale) (A : Lang) : Prop :=
  ∀ B : ℚ, ∃ k : Nat, B ≤ d (charPrefix A k)

private theorem list_le_sum_nonneg : ∀ (l : List ℚ) (q : ℚ), q ∈ l → (∀ x ∈ l, 0 ≤ x) → q ≤ l.sum
  | [], _, h, _ => by cases h
  | a :: l, q, h, hnn => by
      rcases List.mem_cons.mp h with rfl | hl
      · have := List.sum_nonneg (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
        simp; linarith
      · have ha := hnn a List.mem_cons_self
        have := list_le_sum_nonneg l q hl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
        simp; linarith

/-- If a martingale succeeds on `A`, then `d (charPrefix A k) > 0` for every prefix length `k`. -/
theorem martingale_pos_of_succeeds {d : RatMartingale} (hd : IsMartingale d) {A : Lang}
    (hs : Succeeds d A) (k : Nat) : 0 < d (charPrefix A k) := by
  by_contra hle
  have h0 : d (charPrefix A k) = 0 := le_antisymm (not_lt.mp hle) (hd.1 _)
  rcases hs (1 + ((List.range k).map fun j => d (charPrefix A j)).sum) with ⟨m, hm⟩
  by_cases hkm : k ≤ m
  · have hsp : charPrefix A m = charPrefix A k ++ (charPrefix A m).drop k := by
      rw [← charPrefix_take A hkm, List.take_append_drop]
    rw [hsp, martingale_zero_stays_zero hd h0] at hm
    have hnn : 0 ≤ ((List.range k).map fun j => d (charPrefix A j)).sum :=
      List.sum_nonneg (by intro q hq; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; exact hd.1 _)
    linarith
  · have hle_sum := list_le_sum_nonneg ((List.range k).map fun j => d (charPrefix A j))
      (d (charPrefix A m)) (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩)
      (fun q hq => by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; exact hd.1 _)
    linarith

/-- Exact `p`-computable rational martingale: an exact martingale `d : Word → ℚ` witnessed by a
`PolyFn` returning `encodeRatCode (r σ)` with `(r σ).val = d σ`. Since `|σ| = lexIndex w ≈ 2^{|w|}`,
polynomial time in `|σ|` is exact `2^{O(|w|)}` time in string length `|w|`. -/
def IsPComputableMartingale (d : RatMartingale) : Prop :=
  IsMartingale d ∧ ∃ r : Word → RatCode,
    (∀ σ : Word, (r σ).val = d σ) ∧ PolyFn (fun σ => encodeRatCode (r σ))

/-- Lutz's `p`-measure zero predicate `μ_p(C) = 0`: a single `p`-computable exact rational
martingale succeeds on every language `A` in `C`. -/
def HasPMeasureZero (C : Lang → Prop) : Prop :=
  ∃ d : RatMartingale, IsPComputableMartingale d ∧ ∀ A : Lang, C A → Succeeds d A

/-- Bounded local gambling strategy (`Strategy`): assigns nonnegative rational multipliers
`(mult σ false, mult σ true)` summing to `2` with small bounded numerator/denominator (`num ≤ 4`,
`denPred ≤ 2`). -/
structure Strategy where
  mult : Word → Bool → RatCode
  fair : ∀ σ : Word, (mult σ false).val + (mult σ true).val = 2
  num_le : ∀ σ b, (mult σ b).num ≤ 4
  den_le : ∀ σ b, (mult σ b).denPred ≤ 2

/-- Single-step accumulator update for `strategyRatCode`. -/
def strategyStep (S : Strategy) (y : Word) : Word :=
  let pfx := (fstWord y).take (bitsToNat (fstWord (sndWord y)))
  let b := isTrueHead (evalBinOp .nthBit (fstWord y) (fstWord (sndWord y)))
  encodeRatCode (mulRatCode (decodeRatCode (sndWord (sndWord y))) (S.mult pfx b))

/-- Recursive `RatCode` capital of a `Strategy` along prefix `σ`. -/
def strategyRatCode (S : Strategy) (σ : Word) : RatCode :=
  decodeRatCode (iterLoop (strategyStep S) σ σ.length (encodeRatCode ⟨1, 0⟩))

/-- Rational martingale generated by a `Strategy`. -/
def martingaleOfStrategy (S : Strategy) (σ : Word) : ℚ := (strategyRatCode S σ).val

private theorem iterLoop_strategy_prefix (S : Strategy) (σ : Word) (k : Nat) :
    ∀ m ≤ k, iterLoop (strategyStep S) σ m (encodeRatCode ⟨1, 0⟩) =
      iterLoop (strategyStep S) (σ.take k) m (encodeRatCode ⟨1, 0⟩) := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      rw [iterLoop_succ, iterLoop_succ, ih (by omega)]
      simp only [strategyStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits, evalBinOp]
      have htk : (σ.take k).take m = σ.take m := by rw [List.take_take, Nat.min_eq_left (by omega)]
      have hget : (σ.take k)[m]? = σ[m]? := by
        rw [List.getElem?_take]; simp [show m < k by omega]
      rw [htk, hget]

/-- Step recurrence for `martingaleOfStrategy`: `d (σ ++ [b]) = d σ * (S.mult σ b).val`. -/
theorem martingaleOfStrategy_append (S : Strategy) (σ : Word) (b : Bool) :
    martingaleOfStrategy S (σ ++ [b]) = martingaleOfStrategy S σ * (S.mult σ b).val := by
  unfold martingaleOfStrategy strategyRatCode
  have hlen : (σ ++ [b]).length = σ.length + 1 := by simp
  rw [hlen, iterLoop_succ]
  simp only [strategyStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits, evalBinOp,
    decodeRatCode_encodeRatCode, mulRatCode_val]
  have htk : (σ ++ [b]).take σ.length = σ := by simp
  have hget : (σ ++ [b])[σ.length]? = some b := by simp
  have hpre := iterLoop_strategy_prefix S (σ ++ [b]) σ.length σ.length (le_refl _)
  rw [htk] at hpre
  rw [htk, hget, isTrueHead_singleton, hpre]

/-- Initial capital of `martingaleOfStrategy` is `1`. -/
@[simp] theorem martingaleOfStrategy_nil (S : Strategy) : martingaleOfStrategy S [] = 1 := by
  simp [martingaleOfStrategy, strategyRatCode, RatCode.val]

/-- Every `Strategy` yields an exact martingale. -/
theorem isMartingale_martingaleOfStrategy (S : Strategy) :
    IsMartingale (martingaleOfStrategy S) := by
  refine ⟨fun σ => (strategyRatCode S σ).val_nonneg, fun σ => ?_⟩
  rw [martingaleOfStrategy_append, martingaleOfStrategy_append, ← mul_add, S.fair σ]
  ring

/-- Single-step accumulator update for a uniform family of strategies `S : Nat → Strategy`. -/
def strategyFamilyStep (S : Nat → Strategy) (y : Word) : Word :=
  let e := bitsToNat (fstWord (fstWord y))
  let σ := sndWord (fstWord y)
  let i := bitsToNat (fstWord (sndWord y))
  let acc := sndWord (sndWord y)
  encodeRatCode (mulRatCode (decodeRatCode acc)
    ((S e).mult (σ.take i) (isTrueHead (evalBinOp .nthBit σ (natToBits i)))))

private theorem iterLoop_strategyFamily_eq (S : Nat → Strategy) (e : Nat) (σ : Word) :
    ∀ k, iterLoop (strategyFamilyStep S) (pairWord (natToBits e) σ) k (encodeRatCode ⟨1, 0⟩) =
      iterLoop (strategyStep (S e)) σ k (encodeRatCode ⟨1, 0⟩) := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterLoop_succ, iterLoop_succ, ih]
      simp [strategyFamilyStep, strategyStep]

/-- Any uniform `PolyFn`-computable family of strategies `S : Nat → Strategy` produces a uniform
`PolyFn`-computable family of exact rational martingales. -/
theorem PolyFn.strategyFamily (S : Nat → Strategy)
    (hPoly : PolyFn (fun y =>
      encodeRatCode ((S (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y)))))) :
    PolyFn (fun y => encodeRatCode (strategyRatCode (S (bitsToNat (fstWord y))) (sndWord y))) := by
  have he : PolyFn (fun y => fstWord (fstWord y)) := PolyFn.fst (PolyFn.fst PolyFn.id)
  have hσ : PolyFn (fun y => sndWord (fstWord y)) := PolyFn.snd (PolyFn.fst PolyFn.id)
  have hi : PolyFn (fun y => fstWord (sndWord y)) := PolyFn.fst (PolyFn.snd PolyFn.id)
  have hpfx : PolyFn (fun y => (sndWord (fstWord y)).take (bitsToNat (fstWord (sndWord y)))) :=
    PolyFn.binary .takeBits hσ hi
  have hbit : PolyFn (fun y => evalBinOp .nthBit (sndWord (fstWord y)) (fstWord (sndWord y))) :=
    PolyFn.binary .nthBit hσ hi
  have hmult : PolyFn (fun y =>
      encodeRatCode ((S (bitsToNat (fstWord (fstWord y)))).mult
        ((sndWord (fstWord y)).take (bitsToNat (fstWord (sndWord y))))
        (isTrueHead (evalBinOp .nthBit (sndWord (fstWord y)) (fstWord (sndWord y)))))) :=
    (hPoly.comp (PolyFn.pair he (PolyFn.pair hpfx hbit))).congr fun y => by simp
  have hdecAcc : PolyFn (fun y => encodeRatCode (decodeRatCode (sndWord (sndWord y)))) :=
    (PolyFn.pair (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst (PolyFn.snd (PolyFn.snd PolyFn.id))))
      (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.snd (PolyFn.snd (PolyFn.snd PolyFn.id))))).congr
      fun y => by simp [encodeRatCode, decodeRatCode, evalBinOp, bitsToNat]
  have hstep : PolyFn (strategyFamilyStep S) := (PolyFn.mulRat hdecAcc hmult).congr fun y => by
    simp [strategyFamilyStep, evalBinOp]
  have hloop := PolyFn.loopNat (PolyFn.snd PolyFn.id) (PolyFn.const (encodeRatCode ⟨1, 0⟩)) hstep 20 0 ?_
  · refine hloop.congr fun y => ?_
    have hcanon : ∀ k, iterLoop (strategyFamilyStep S) y k (encodeRatCode ⟨1, 0⟩) =
        encodeRatCode (decodeRatCode (iterLoop (strategyFamilyStep S) y k (encodeRatCode ⟨1, 0⟩))) := by
      intro k; cases k with | zero => simp | succ k => rw [iterLoop_succ]; simp [strategyFamilyStep]
    have heq : ∀ k, iterLoop (strategyFamilyStep S) y k (encodeRatCode ⟨1, 0⟩) =
        iterLoop (strategyStep (S (bitsToNat (fstWord y)))) (sndWord y) k (encodeRatCode ⟨1, 0⟩) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [iterLoop_succ, iterLoop_succ, ih]; simp [strategyFamilyStep, strategyStep]
    rw [hcanon (sndWord y).length, heq (sndWord y).length]; rfl
  · intro x i acc _
    have hm := encodeRatCode_mul_length_le (decodeRatCode acc)
      ((S (bitsToNat (fstWord x))).mult ((sndWord x).take i)
        (isTrueHead (evalBinOp .nthBit (sndWord x) (natToBits i))))
    have h1 : (encodeRatCode (decodeRatCode acc)).length ≤ acc.length + 1 := by
      simp only [encodeRatCode, decodeRatCode, pairWord_length]
      cases hu : unpairWord acc with
      | none => simp [fstWord, sndWord, hu, bitsToNat, natToBits]
      | some p =>
          have hs := unpairWord_sound hu
          have hfa := natToBits_bitsToNat_length_le p.1
          have hfb := natToBits_bitsToNat_length_le p.2
          simp only [fstWord, sndWord, hu]; rw [hs, pairWord_length]; omega
    have h2 : (encodeRatCode ((S (bitsToNat (fstWord x))).mult ((sndWord x).take i)
        (isTrueHead (evalBinOp .nthBit (sndWord x) (natToBits i))))).length ≤ 14 := by
      simp only [encodeRatCode, pairWord_length]
      have hn := le_trans (natToBits_length_le _)
        ((S (bitsToNat (fstWord x))).num_le ((sndWord x).take i)
          (isTrueHead (evalBinOp .nthBit (sndWord x) (natToBits i))))
      have hd := le_trans (natToBits_length_le _)
        ((S (bitsToNat (fstWord x))).den_le ((sndWord x).take i)
          (isTrueHead (evalBinOp .nthBit (sndWord x) (natToBits i))))
      omega
    simp only [strategyFamilyStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits,
      Nat.pow_zero, Nat.mul_one] at hm ⊢
    omega

/-- Any `PolyFn`-computable `Strategy` produces a `p`-computable exact rational martingale. -/
theorem isPComputable_martingaleOfStrategy (S : Strategy)
    (hPoly : PolyFn (fun y => encodeRatCode (S.mult (fstWord y) (isTrueHead (sndWord y))))) :
    IsPComputableMartingale (martingaleOfStrategy S) := by
  refine ⟨isMartingale_martingaleOfStrategy S, strategyRatCode S, fun _ => rfl, ?_⟩
  have hfam := PolyFn.strategyFamily (fun _ => S) (hPoly.comp (PolyFn.snd PolyFn.id))
  exact (hfam.comp (PolyFn.pair (PolyFn.const []) PolyFn.id)).congr fun σ => by simp

/-! ## Section 5: Lutz's `p`-Measure Machinery, `p`-Unions, Borel–Cantelli, and Conservation -/

/-- Monotonicity of `HasPMeasureZero` under class inclusion. -/
theorem hasPMeasureZero_subset {C D : Lang → Prop} (hsub : ∀ A, C A → D A)
    (hD : HasPMeasureZero D) : HasPMeasureZero C :=
  let ⟨d, hd, hS⟩ := hD; ⟨d, hd, fun A hA => hS A (hsub A hA)⟩

/-- The empty class has `p`-measure zero. -/
theorem hasPMeasureZero_empty : HasPMeasureZero (fun _ => False) :=
  ⟨fun _ => 1, ⟨⟨fun _ => by norm_num, fun _ => by ring⟩, fun _ => ⟨1, 0⟩,
    fun _ => by simp [RatCode.val], PolyFn.const (encodeRatCode ⟨1, 0⟩)⟩, fun _ h => False.elim h⟩

/-- Finite unions preserve `HasPMeasureZero`. -/
theorem hasPMeasureZero_union {C D : Lang → Prop}
    (hC : HasPMeasureZero C) (hD : HasPMeasureZero D) : HasPMeasureZero (fun A => C A ∨ D A) := by
  rcases hC with ⟨d₁, ⟨hm₁, r₁, hv₁, hp₁⟩, hs₁⟩
  rcases hD with ⟨d₂, ⟨hm₂, r₂, hv₂, hp₂⟩, hs₂⟩
  refine ⟨fun σ => d₁ σ + d₂ σ, ⟨⟨fun σ => add_nonneg (hm₁.1 σ) (hm₂.1 σ), fun σ => by
      linarith [hm₁.2 σ, hm₂.2 σ]⟩, fun σ => addRatCode (r₁ σ) (r₂ σ),
    fun σ => by simp [hv₁, hv₂], PolyFn.addRat hp₁ hp₂⟩, fun A hA => ?_⟩
  rcases hA with h | h
  · intro B; rcases hs₁ A h B with ⟨k, hk⟩; exact ⟨k, by linarith [hm₂.1 (charPrefix A k)]⟩
  · intro B; rcases hs₂ A h B with ⟨k, hk⟩; exact ⟨k, by linarith [hm₁.1 (charPrefix A k)]⟩

/-- `PolyFn` combinator dividing a `RatCode` by `2 ^ (g x).length`. -/
theorem PolyFn.divPow2Rat {f : Word → RatCode} {g : Word → Word}
    (hf : PolyFn (fun x => encodeRatCode (f x))) (hg : PolyFn g) :
    PolyFn (fun x => encodeRatCode (divPow2RatCode (f x) (g x).length)) := by
  have hn := PolyFn.fst hf; have hd := PolyFn.unary .incBits (PolyFn.snd hf)
  refine (PolyFn.pair hn (PolyFn.unary .decBits (PolyFn.binary .shiftL hd hg))).congr fun x => ?_
  simp [encodeRatCode, divPow2RatCode, evalBinOp, evalUnaryOp]

/-- Maximum bit-length of the numerator and denominator-predecessor of a `RatCode`. -/
def ratMaxBits (r : RatCode) : Nat := max (natToBits r.num).length (natToBits r.denPred).length

/-- Additive bit-length growth of `addRatCode` measured by `ratMaxBits`. -/
theorem ratMaxBits_addRatCode_le (r₁ r₂ : RatCode) :
    ratMaxBits (addRatCode r₁ r₂) ≤ ratMaxBits r₁ + ratMaxBits r₂ + 2 := by
  have hd1 := natToBits_succ_length_le (natToBits r₁.denPred)
  have hd2 := natToBits_succ_length_le (natToBits r₂.denPred)
  have hm1 := natToBits_mul_length_le (natToBits r₁.num) (natToBits (r₂.denPred + 1))
  have hm2 := natToBits_mul_length_le (natToBits r₂.num) (natToBits (r₁.denPred + 1))
  have hadd := natToBits_add_length_le (natToBits (r₁.num * (r₂.denPred + 1)))
    (natToBits (r₂.num * (r₁.denPred + 1)))
  have hden := natToBits_mul_length_le (natToBits (r₁.denPred + 1)) (natToBits (r₂.denPred + 1))
  have hsub : (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1) - 1)).length ≤
      (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1))).length :=
    natToBits_length_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ 1)
      (by simpa using bitsToNat_lt_two_pow (natToBits ((r₁.denPred + 1) * (r₂.denPred + 1)))))
  simp only [bitsToNat_natToBits] at hd1 hd2 hm1 hm2 hadd hden
  simp only [ratMaxBits, addRatCode]; omega

/-- Single-step accumulator update for `sumRatCode`. -/
def sumRatStep (f : Nat → Word → RatCode) (y : Word) : Word :=
  encodeRatCode (addRatCode (decodeRatCode (sndWord (sndWord y)))
    (f (bitsToNat (fstWord (sndWord y))) (fstWord y)))

/-- Exact rational sum `∑_{i < σ.length} f i σ` computed by `iterLoop`. -/
def sumRatCode (f : Nat → Word → RatCode) (σ : Word) : RatCode :=
  decodeRatCode (iterLoop (sumRatStep f) σ σ.length (encodeRatCode ⟨0, 0⟩))

private theorem iterLoop_sumRat_spec (f : Nat → Word → RatCode) (σ : Word) (B : Nat) :
    ∀ k, (∀ i < k, ratMaxBits (f i σ) ≤ B) →
      ∃ r : RatCode, iterLoop (sumRatStep f) σ k (encodeRatCode ⟨0, 0⟩) = encodeRatCode r ∧
        r.val = ((List.range k).map fun i => (f i σ).val).sum ∧ ratMaxBits r ≤ k * (B + 2) := by
  intro k; induction k with
  | zero => intro _; exact ⟨⟨0, 0⟩, rfl, by simp [RatCode.val], by simp [ratMaxBits, natToBits]⟩
  | succ k ih =>
      intro hB
      rcases ih (fun i hi => hB i (by omega)) with ⟨r, hr, hval, hbits⟩
      refine ⟨addRatCode r (f k σ), ?_, ?_, ?_⟩
      · rw [iterLoop_succ, hr]; simp [sumRatStep]
      · rw [addRatCode_val, hval, List.range_succ, List.map_append, List.sum_append]; simp
      · have h1 := ratMaxBits_addRatCode_le r (f k σ)
        have h2 := hB k (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega

/-- Exact value of `sumRatCode`. -/
theorem sumRatCode_val (f : Nat → Word → RatCode) (σ : Word) :
    (sumRatCode f σ).val = ((List.range σ.length).map fun i => (f i σ).val).sum := by
  let B := ((List.range σ.length).map fun i => ratMaxBits (f i σ)).sum
  have hB : ∀ i < σ.length, ratMaxBits (f i σ) ≤ B := by
    intro i hi
    have hmem : ratMaxBits (f i σ) ∈ (List.range σ.length).map fun j => ratMaxBits (f j σ) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact List.le_sum_of_mem hmem
  rcases iterLoop_sumRat_spec f σ B σ.length hB with ⟨r, hr, hval, _⟩
  simp [sumRatCode, hr, hval]

/-- Uniform `PolyFn` closure of `sumRatCode`. -/
theorem PolyFn.sumRatCode {f : Nat → Word → RatCode}
    (hf : PolyFn (fun y => encodeRatCode (f (bitsToNat (fstWord y)) (sndWord y)))) :
    PolyFn (fun σ => encodeRatCode (sumRatCode f σ)) := by
  obtain ⟨l, k, hlen⟩ := hf.length_bound
  have hdecAcc : PolyFn (fun y => encodeRatCode (decodeRatCode (sndWord (sndWord y)))) :=
    (PolyFn.pair (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst (PolyFn.snd (PolyFn.snd PolyFn.id))))
      (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.snd (PolyFn.snd (PolyFn.snd PolyFn.id))))).congr
      fun y => by simp [encodeRatCode, decodeRatCode, evalBinOp, bitsToNat]
  have hterm : PolyFn (fun y => encodeRatCode (f (bitsToNat (fstWord (sndWord y))) (fstWord y))) :=
    (hf.comp (PolyFn.pair (PolyFn.fst (PolyFn.snd PolyFn.id)) (PolyFn.fst PolyFn.id))).congr
      fun y => by simp
  have hstep : PolyFn (sumRatStep f) := (PolyFn.addRat hdecAcc hterm).congr fun _ => rfl
  have hloop := PolyFn.loopNatBound PolyFn.id (PolyFn.const (encodeRatCode ⟨0, 0⟩)) hstep
    (3 * (l * 4 ^ k + 2) + 1) (k + 1) ?_
  · refine hloop.congr fun σ => ?_
    have hcanon : ∀ m, iterLoop (sumRatStep f) σ m (encodeRatCode ⟨0, 0⟩) =
        encodeRatCode (decodeRatCode (iterLoop (sumRatStep f) σ m (encodeRatCode ⟨0, 0⟩))) := by
      intro m; cases m with | zero => simp | succ m => rw [iterLoop_succ]; simp [sumRatStep]
    exact hcanon σ.length
  · intro σ j hj
    let B := (l * 4 ^ k) * (σ.length + 1) ^ k
    have hB : ∀ i < j, ratMaxBits (f i σ) ≤ B := by
      intro i hi
      have harg : (pairWord (natToBits i) σ).length + 1 ≤ 4 * (σ.length + 1) := by
        have := natToBits_length_le i; simp only [pairWord_length]; omega
      have hfl : (encodeRatCode (f i σ)).length ≤ B := by
        have h1 := hlen (pairWord (natToBits i) σ)
        simp only [fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits] at h1
        calc (encodeRatCode (f i σ)).length
            ≤ l * ((pairWord (natToBits i) σ).length + 1) ^ k := h1
          _ ≤ l * (4 * (σ.length + 1)) ^ k := Nat.mul_le_mul_left l (Nat.pow_le_pow_left harg k)
          _ = B := by rw [Nat.mul_pow]; dsimp only [B]; ring
      have hmb : ratMaxBits (f i σ) ≤ (encodeRatCode (f i σ)).length := by
        simp only [ratMaxBits, encodeRatCode, pairWord_length]; omega
      exact le_trans hmb hfl
    rcases iterLoop_sumRat_spec f σ B j hB with ⟨r, hr, _, hbits⟩
    rw [hr]
    have h1 : (encodeRatCode r).length ≤ 3 * ratMaxBits r + 1 := by
      simp only [ratMaxBits, encodeRatCode, pairWord_length]; omega
    have h2 : B + 2 ≤ (l * 4 ^ k + 2) * (σ.length + 1) ^ k := by
      have : 1 ≤ (σ.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      have : (l * 4 ^ k + 2) * (σ.length + 1) ^ k = B + 2 * (σ.length + 1) ^ k := by dsimp only [B]; ring
      omega
    have h3 : j * (B + 2) ≤ (l * 4 ^ k + 2) * (σ.length + 1) ^ (k + 1) := by
      calc j * (B + 2) ≤ (σ.length + 1) * ((l * 4 ^ k + 2) * (σ.length + 1) ^ k) :=
            Nat.mul_le_mul (by omega) h2
        _ = (l * 4 ^ k + 2) * (σ.length + 1) ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have h4 : 1 ≤ (σ.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h5 : (3 * (l * 4 ^ k + 2) + 1) * (σ.length + 1) ^ (k + 1) =
        3 * ((l * 4 ^ k + 2) * (σ.length + 1) ^ (k + 1)) + (σ.length + 1) ^ (k + 1) := by ring
    omega

/-- `i`-delayed normalized martingale: constant `1` on `|σ| ≤ i`, and `r i σ / r i (σ.take i)`
for `|σ| > i` (defaulting to `1` if `r i (σ.take i) = 0`). -/
def delayRatCode (r : Nat → Word → RatCode) (i : Nat) (σ : Word) : RatCode :=
  if σ.length ≤ i then ⟨1, 0⟩ else divRatCode (r i σ) (r i (σ.take i))

private theorem delayRatCode_martingale {r : Nat → Word → RatCode}
    (hm : ∀ i, IsMartingale (fun σ => (r i σ).val)) (i : Nat) :
    IsMartingale (fun σ => (delayRatCode r i σ).val) := by
  refine ⟨fun σ => (delayRatCode r i σ).val_nonneg, fun σ => ?_⟩
  by_cases hlt : σ.length < i
  · have h1 : σ.length ≤ i := by omega
    have h2 : σ.length + 1 ≤ i := by omega
    simp only [delayRatCode, List.length_append, List.length_singleton, h1, h2, ↓reduceIte,
      RatCode.val]; norm_num
  · by_cases heq : σ.length = i
    · have h1 : σ.length ≤ i := by omega
      have h2 : ¬ σ.length + 1 ≤ i := by omega
      have htkF : (σ ++ [false]).take i = σ := by subst heq; simp
      have htkT : (σ ++ [true]).take i = σ := by subst heq; simp
      simp only [delayRatCode, List.length_append, List.length_singleton, h1, h2, ↓reduceIte,
        htkF, htkT]
      by_cases hz : (r i σ).val = 0
      · rw [divRatCode_val_of_zero hz, divRatCode_val_of_zero hz]; simp [RatCode.val]; ring
      · have hpos : 0 < (r i σ).val := lt_of_le_of_ne ((hm i).1 σ) (Ne.symm hz)
        rw [divRatCode_val_of_pos hpos, divRatCode_val_of_pos hpos, ← add_div, (hm i).2 σ]
        have h1 : (⟨1, 0⟩ : RatCode).val = 1 := by simp [RatCode.val]
        rw [h1]; field_simp [ne_of_gt hpos]
    · have h1 : ¬ σ.length ≤ i := by omega
      have h2 : ¬ σ.length + 1 ≤ i := by omega
      have htkF : (σ ++ [false]).take i = σ.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have htkT : (σ ++ [true]).take i = σ.take i := by
        rw [List.take_append_of_le_length (by omega)]
      simp only [delayRatCode, List.length_append, List.length_singleton, h1, h2, ↓reduceIte,
        htkF, htkT]
      by_cases hz : (r i (σ.take i)).val = 0
      · rw [divRatCode_val_of_zero hz, divRatCode_val_of_zero hz, divRatCode_val_of_zero hz]; ring
      · have hpos : 0 < (r i (σ.take i)).val := lt_of_le_of_ne ((hm i).1 _) (Ne.symm hz)
        rw [divRatCode_val_of_pos hpos, divRatCode_val_of_pos hpos, divRatCode_val_of_pos hpos,
          ← add_div, (hm i).2 σ]; ring

private theorem lm96_sum_map_add (l : List Nat) (f g : Nat → ℚ) :
    (l.map f).sum + (l.map g).sum = (l.map fun i => f i + g i).sum := by
  induction l with | nil => simp | cons a l ih => simp; linarith

/-- Lutz's exact `p`-union lemma: any uniform `PolyFn`-computable family of exact rational
martingales `r : Nat → Word → RatCode` is dominated by a single `p`-computable martingale. -/
theorem hasPMeasureZero_pUnion {r : Nat → Word → RatCode}
    (hm : ∀ i, IsMartingale (fun σ => (r i σ).val))
    (hpoly : PolyFn (fun y => encodeRatCode (r (bitsToNat (fstWord y)) (sndWord y)))) :
    HasPMeasureZero (fun A => ∃ i : Nat, Succeeds (fun σ => (r i σ).val) A) := by
  let term (i : Nat) (σ : Word) : RatCode :=
    divPow2RatCode (delayRatCode r i σ) (min i σ.length + 1)
  let Dcode (σ : Word) : RatCode := addRatCode (sumRatCode term σ) (divPow2RatCode ⟨1, 0⟩ σ.length)
  have hdelayP : PolyFn (fun y => encodeRatCode (delayRatCode r (bitsToNat (fstWord y)) (sndWord y))) := by
    have hlt := PolyFn.binary .ltNat (PolyFn.fst PolyFn.id) (PolyFn.lenBits (PolyFn.snd PolyFn.id))
    have htk := PolyFn.binary .takeBits (PolyFn.snd PolyFn.id) (PolyFn.fst PolyFn.id)
    have hden : PolyFn (fun y => encodeRatCode
        (r (bitsToNat (fstWord y)) ((sndWord y).take (bitsToNat (fstWord y))))) :=
      (hpoly.comp (PolyFn.pair (PolyFn.fst PolyFn.id) htk)).congr fun y => by simp [evalBinOp]
    refine (PolyFn.ite hlt (PolyFn.divRat hpoly hden) (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr
      fun y => ?_
    by_cases h : (sndWord y).length ≤ bitsToNat (fstWord y)
    · have hnot : ¬ bitsToNat (fstWord y) < (sndWord y).length := by omega
      simp [delayRatCode, h, hnot, evalBinOp, isTrueHead]
    · have hok : bitsToNat (fstWord y) < (sndWord y).length := by omega
      simp [delayRatCode, h, hok, evalBinOp, isTrueHead]
  have htermP : PolyFn (fun y => encodeRatCode (term (bitsToNat (fstWord y)) (sndWord y))) := by
    have hsh := PolyFn.cons true (PolyFn.binary .takeBits (PolyFn.snd PolyFn.id) (PolyFn.fst PolyFn.id))
    refine (PolyFn.divPow2Rat hdelayP hsh).congr fun y => ?_
    simp [term, evalBinOp]
  have hDpoly : PolyFn (fun σ => encodeRatCode (Dcode σ)) :=
    PolyFn.addRat (PolyFn.sumRatCode htermP)
      (PolyFn.divPow2Rat (PolyFn.const (encodeRatCode ⟨1, 0⟩)) PolyFn.id)
  have hDmart : IsMartingale (fun σ => (Dcode σ).val) := by
    refine ⟨fun σ => (Dcode σ).val_nonneg, fun σ => ?_⟩
    simp only [Dcode, addRatCode_val, sumRatCode_val, divPow2RatCode_val, List.length_append,
      List.length_singleton, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hpair : ((List.range σ.length).map fun i => (term i (σ ++ [false])).val).sum +
        ((List.range σ.length).map fun i => (term i (σ ++ [true])).val).sum =
        2 * ((List.range σ.length).map fun i => (term i σ).val).sum := by
      rw [lm96_sum_map_add]
      have hcongr : ((List.range σ.length).map fun i =>
          (term i (σ ++ [false])).val + (term i (σ ++ [true])).val) =
          (List.range σ.length).map fun i => 2 * (term i σ).val := by
        apply List.map_congr_left
        intro i hi
        have hilt : i < σ.length := List.mem_range.mp hi
        have hm1 : min i (σ ++ [false]).length = i := by simp; omega
        have hm2 : min i (σ ++ [true]).length = i := by simp; omega
        have hm3 : min i σ.length = i := by omega
        simp only [term, divPow2RatCode_val, hm1, hm2, hm3]
        rw [← add_div, (delayRatCode_martingale hm i).2 σ]; ring
      rw [hcongr]
      clear hcongr; induction List.range σ.length with
      | nil => simp
      | cons a l ih => simp; linarith
    have hnew : (term σ.length (σ ++ [false])).val + (term σ.length (σ ++ [true])).val =
        (2 : ℚ) / ((2 ^ (σ.length + 1) : Nat) : ℚ) := by
      have hm1 : min σ.length (σ ++ [false]).length = σ.length := by simp
      have hm2 : min σ.length (σ ++ [true]).length = σ.length := by simp
      simp only [term, divPow2RatCode_val, hm1, hm2, ← add_div]
      have h1 := (delayRatCode_martingale hm σ.length).2 σ; dsimp only at h1
      have h2 : (delayRatCode r σ.length σ).val = 1 := by simp [delayRatCode, RatCode.val]
      rw [h1, h2]; ring
    have hpow : ((2 ^ (σ.length + 1) : Nat) : ℚ) = 2 * ((2 ^ σ.length : Nat) : ℚ) := by
      push_cast [Nat.pow_succ]; ring
    have hpos : ((2 ^ σ.length : Nat) : ℚ) ≠ 0 := by positivity
    have htail : (⟨1, 0⟩ : RatCode).val = 1 := by simp [RatCode.val]
    rw [hpow] at hnew ⊢
    rw [htail]
    have hdiv : (2 : ℚ) / (2 * ((2 ^ σ.length : Nat) : ℚ)) = 1 / ((2 ^ σ.length : Nat) : ℚ) := by
      field_simp [hpos]
    have hdiv2 : (1 : ℚ) / (2 * ((2 ^ σ.length : Nat) : ℚ)) +
        1 / (2 * ((2 ^ σ.length : Nat) : ℚ)) = 1 / ((2 ^ σ.length : Nat) : ℚ) := by
      field_simp [hpos]; ring
    linarith [hpair, hnew, hdiv, hdiv2]
  refine ⟨fun σ => (Dcode σ).val, ⟨hDmart, Dcode, fun _ => rfl, hDpoly⟩, fun A ⟨i, hSi⟩ B => ?_⟩
  have hcpos : 0 < (r i (charPrefix A i)).val := martingale_pos_of_succeeds (hm i) hSi i
  let prevSum : ℚ := ((List.range (i + 1)).map fun j => (r i (charPrefix A j)).val).sum
  let scale : ℚ := (r i (charPrefix A i)).val * ((2 ^ (i + 1) : Nat) : ℚ)
  have hsc : 0 < scale := mul_pos hcpos (by positivity)
  rcases hSi (max (B * scale) (prevSum + 1)) with ⟨k, hk⟩
  have hki : i < k := by
    by_contra hle
    have hmem : (r i (charPrefix A k)).val ∈ (List.range (i + 1)).map fun j => (r i (charPrefix A j)).val :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
    have hle_sum := list_le_sum_nonneg _ _ hmem (fun q hq => by
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; exact (hm i).1 _)
    have : prevSum + 1 ≤ (r i (charPrefix A k)).val := le_trans (le_max_right _ _) hk
    linarith
  refine ⟨k, ?_⟩
  have hmem : (term i (charPrefix A k)).val ∈
      (List.range (charPrefix A k).length).map fun j => (term j (charPrefix A k)).val :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (by simp [hki]), rfl⟩
  have hle1 : (term i (charPrefix A k)).val ≤ (sumRatCode term (charPrefix A k)).val := by
    rw [sumRatCode_val]
    exact list_le_sum_nonneg _ _ hmem (fun q hq => by
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; exact (term j _).val_nonneg)
  have hle2 : (term i (charPrefix A k)).val ≤ (Dcode (charPrefix A k)).val := by
    simp only [Dcode, addRatCode_val]; linarith [(divPow2RatCode ⟨1, 0⟩ (charPrefix A k).length).val_nonneg]
  have hterm_eq : (term i (charPrefix A k)).val = (r i (charPrefix A k)).val / scale := by
    have hnot : ¬ (charPrefix A k).length ≤ i := by simp; omega
    have hmin : min i (charPrefix A k).length = i := by simp; omega
    have htk : (charPrefix A k).take i = charPrefix A i := charPrefix_take A (by omega)
    simp only [term, divPow2RatCode_val, delayRatCode, hnot, ↓reduceIte, hmin, htk,
      divRatCode_val_of_pos hcpos, scale, div_div]
  have hB : B * scale ≤ (r i (charPrefix A k)).val := le_trans (le_max_left _ _) hk
  have hB' : B ≤ (r i (charPrefix A k)).val / scale := (le_div_iff₀ hsc).mpr hB
  linarith

private theorem lm96_sum_ge_card (f : Nat → ℚ) :
    ∀ (l ks : List Nat), ks.Nodup → (∀ k ∈ ks, k ∈ l) → (∀ k ∈ l, 0 ≤ f k) →
      (∀ k ∈ ks, (1 : ℚ) ≤ f k) → (ks.length : ℚ) ≤ (l.map f).sum := by
  intro l; induction l with
  | nil =>
      intro ks _ hsub _ _
      cases ks with | nil => simp | cons k _ => exact absurd (hsub k List.mem_cons_self) (by simp)
  | cons x tl ih =>
      intro ks hnd hsub hnn hge
      by_cases hx : x ∈ ks
      · have hnd' : (ks.erase x).Nodup := hnd.erase x
        have hsub' : ∀ k ∈ ks.erase x, k ∈ tl := by
          intro k hk
          have hne : k ≠ x := fun heq => by subst heq; exact (List.Nodup.not_mem_erase hnd) hk
          rcases List.mem_cons.mp (hsub k (List.mem_of_mem_erase hk)) with rfl | htl
          · exact absurd rfl hne
          · exact htl
        have hih := ih (ks.erase x) hnd' hsub' (fun k hk => hnn k (List.mem_cons_of_mem _ hk))
          (fun k hk => hge k (List.mem_of_mem_erase hk))
        have hlen : (ks.erase x).length + 1 = ks.length := by
          rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
        have hfx : (1 : ℚ) ≤ f x := hge x hx
        simp only [List.map_cons, List.sum_cons]
        have : (ks.length : ℚ) = ((ks.erase x).length : ℚ) + 1 := by exact_mod_cast hlen.symm
        linarith
      · have hih := ih ks hnd (fun k hk => by
            rcases List.mem_cons.mp (hsub k hk) with rfl | htl
            · exact absurd hk hx
            · exact htl) (fun k hk => hnn k (List.mem_cons_of_mem _ hk)) hge
        have hfx : 0 ≤ f x := hnn x List.mem_cons_self
        simp only [List.map_cons, List.sum_cons]; linarith

/-- Constructive `p`-Borel–Cantelli lemma: if a uniform `PolyFn`-computable sequence of exact
martingales `e n` does not bet before step `n` and has initial values summing to at most `1`, then
the set of languages on which infinitely many `e n` permanently reach at least `1` has `p`-measure
zero. -/
theorem hasPMeasureZero_borelCantelli {e : Nat → Word → RatCode}
    (hm : ∀ n, IsMartingale (fun σ => (e n σ).val))
    (hwait : ∀ n σ, σ.length ≤ n → (e n σ).val = (e n []).val)
    (hsum : ∀ m, ((List.range m).map fun k => (e k []).val).sum ≤ 1)
    (hpoly : PolyFn (fun y => encodeRatCode (e (bitsToNat (fstWord y)) (sndWord y)))) :
    HasPMeasureZero (fun A =>
      ∀ M : Nat, ∃ k ≥ M, ∃ m : Nat, ∀ m' ≥ m, (1 : ℚ) ≤ (e k (charPrefix A m')).val) := by
  let posC (σ : Word) : RatCode := addRatCode ⟨1, 0⟩ (sumRatCode e σ)
  let negC (σ : Word) : RatCode := sumRatCode (fun k _ => e k []) σ
  let Dcode (σ : Word) : RatCode := subRatCode (posC σ) (negC σ)
  have hnegP : PolyFn (fun σ => encodeRatCode (negC σ)) :=
    PolyFn.sumRatCode ((hpoly.comp (PolyFn.pair (PolyFn.fst PolyFn.id) (PolyFn.const []))).congr
      fun y => by simp)
  have hDpoly : PolyFn (fun σ => encodeRatCode (Dcode σ)) :=
    PolyFn.subRat (PolyFn.addRat (PolyFn.const (encodeRatCode ⟨1, 0⟩)) (PolyFn.sumRatCode hpoly)) hnegP
  have hge : ∀ σ, (negC σ).val ≤ (posC σ).val := by
    intro σ
    have hnn : 0 ≤ (sumRatCode e σ).val := (sumRatCode e σ).val_nonneg
    have hs := hsum σ.length
    have h1 : (⟨1, 0⟩ : RatCode).val = 1 := by simp [RatCode.val]
    simp only [posC, negC, addRatCode_val, sumRatCode_val, h1] at *
    linarith
  have hDval : ∀ σ, (Dcode σ).val =
      (1 + ((List.range σ.length).map fun k => (e k σ).val).sum) -
        ((List.range σ.length).map fun k => (e k []).val).sum := by
    intro σ
    rw [subRatCode_val (hge σ)]
    simp only [posC, negC, addRatCode_val, sumRatCode_val]
    simp [RatCode.val]
  have hDmart : IsMartingale (fun σ => (Dcode σ).val) := by
    refine ⟨fun σ => (Dcode σ).val_nonneg, fun σ => ?_⟩
    dsimp only; rw [hDval, hDval, hDval]
    simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    have hpair : ((List.range σ.length).map fun k => (e k (σ ++ [false])).val).sum +
        ((List.range σ.length).map fun k => (e k (σ ++ [true])).val).sum =
        2 * ((List.range σ.length).map fun k => (e k σ).val).sum := by
      rw [lm96_sum_map_add]
      have hc : ((List.range σ.length).map fun k =>
          (e k (σ ++ [false])).val + (e k (σ ++ [true])).val) =
          (List.range σ.length).map fun k => 2 * (e k σ).val := by
        apply List.map_congr_left; intro k _; exact (hm k).2 σ
      rw [hc]; clear hc; induction List.range σ.length with | nil => simp | cons a l ih => simp; linarith
    have hnew : (e σ.length (σ ++ [false])).val + (e σ.length (σ ++ [true])).val =
        2 * (e σ.length []).val := by
      have hm' := (hm σ.length).2 σ; dsimp only at hm'
      rw [hm', hwait σ.length σ (le_refl _)]
    linarith
  refine ⟨fun σ => (Dcode σ).val, ⟨hDmart, Dcode, fun _ => rfl, hDpoly⟩, fun A hA B => ?_⟩
  have hN : ∀ N : Nat, ∃ (ks : List Nat) (m : Nat), ks.Nodup ∧ ks.length = N ∧
      ∀ k ∈ ks, k < m ∧ ∀ m' ≥ m, (1 : ℚ) ≤ (e k (charPrefix A m')).val := by
    intro N; induction N with
    | zero => exact ⟨[], 0, List.nodup_nil, rfl, fun _ h => by cases h⟩
    | succ N ih =>
        rcases ih with ⟨ks, m₁, hnd, hlen, hks⟩
        rcases hA (m₁ + 1) with ⟨knew, hkn, m₂, hm₂⟩
        refine ⟨knew :: ks, max (max m₁ m₂) (knew + 1), ?_, by simp [hlen], ?_⟩
        · exact List.nodup_cons.mpr ⟨fun hmem => by have := (hks knew hmem).1; omega, hnd⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hmem
          · exact ⟨by omega, fun m' hm' => hm₂ m' (by omega)⟩
          · exact ⟨by have := (hks k hmem).1; omega, fun m' hm' => (hks k hmem).2 m' (by omega)⟩
  let N : Nat := B.num.toNat + 1
  have hNB : B ≤ (N : ℚ) := by
    have hden : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
    have hnum : (B.num : ℚ) ≤ (B.num.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat B.num
    have hnn : (0 : ℚ) ≤ (B.num.toNat : ℚ) := by positivity
    rw [← Rat.num_div_den B]
    have h1 : (B.num : ℚ) / (B.den : ℚ) ≤ (B.num.toNat : ℚ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < B.den)]; nlinarith
    have h2 : ((N : Nat) : ℚ) = (B.num.toNat : ℚ) + 1 := by simp [N]
    linarith
  rcases hN N with ⟨ks, m, hnd, hlen, hks⟩
  refine ⟨m, ?_⟩
  dsimp only; rw [hDval, charPrefix_length]
  have hcard := lm96_sum_ge_card (fun k => (e k (charPrefix A m)).val) (List.range m) ks hnd
    (fun k hk => List.mem_range.mpr (hks k hk).1) (fun k _ => (hm k).1 _)
    (fun k hk => (hks k hk).2 m (le_refl m))
  rw [hlen] at hcard
  linarith [hsum m]

/-- General ratio-checkpoint criterion for martingale success: if `d` is positive at `seq 0` and
multiplies by at least `r > 1` between every consecutive checkpoint `seq n` and `seq (n + 1)`,
then `d` succeeds on `A`. -/
theorem succeeds_of_ratio_seq {d : RatMartingale} {A : Lang} (seq : Nat → Nat) {r : ℚ}
    (hr : 1 < r) (hpos : 0 < d (charPrefix A (seq 0)))
    (hstep : ∀ n, r * d (charPrefix A (seq n)) ≤ d (charPrefix A (seq (n + 1)))) :
    Succeeds d A := by
  have hpow : ∀ n, r ^ n * d (charPrefix A (seq 0)) ≤ d (charPrefix A (seq n)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        have h1 := hstep n
        have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℚ) ≤ r)
        rw [pow_succ', mul_assoc]; linarith
  have hbern : ∀ n : Nat, (1 : ℚ) + (n : ℚ) * (r - 1) ≤ r ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        have h1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℚ) ≤ r)
        have h2 : (0 : ℚ) ≤ (n : ℚ) * (r - 1) * (r - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by linarith)
        rw [pow_succ']; push_cast; nlinarith
  intro B
  let c₀ := d (charPrefix A (seq 0))
  let Q : ℚ := B / c₀ / (r - 1)
  let N : Nat := Q.num.toNat + 1
  have hQN : Q ≤ (N : ℚ) := by
    have hden : (1 : ℚ) ≤ (Q.den : ℚ) := by exact_mod_cast Q.den_pos
    have hnum : (Q.num : ℚ) ≤ (Q.num.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat Q.num
    have hnn : (0 : ℚ) ≤ (Q.num.toNat : ℚ) := by positivity
    rw [← Rat.num_div_den Q]
    have h1 : (Q.num : ℚ) / (Q.den : ℚ) ≤ (Q.num.toNat : ℚ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < Q.den)]; nlinarith
    have h2 : ((N : Nat) : ℚ) = (Q.num.toNat : ℚ) + 1 := by simp [N]
    linarith
  refine ⟨seq N, ?_⟩
  have h1 : B / c₀ ≤ (N : ℚ) * (r - 1) := (div_le_iff₀ (by linarith : (0 : ℚ) < r - 1)).mp hQN
  have h2 : B ≤ r ^ N * c₀ := (div_le_iff₀ hpos).mp (by linarith [hbern N])
  exact le_trans h2 (hpow N)

/-- If every multiplier of a `Strategy` along `A` is positive, its capital stays positive. -/
theorem martingaleOfStrategy_pos_of_pos {S : Strategy} {A : Lang}
    (hpos : ∀ k, 0 < (S.mult (charPrefix A k) (A (lexWord k))).val) (m : Nat) :
    0 < martingaleOfStrategy S (charPrefix A m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [charPrefix_succ, martingaleOfStrategy_append]; exact mul_pos ih (hpos m)

/-- Single-step gain criterion for `Strategy` success: if multipliers are always positive, never drop
below `1` from `N₀` onward, and reach `≥ r > 1` infinitely often, then `martingaleOfStrategy S`
succeeds on `A`. -/
theorem martingaleOfStrategy_succeeds_of_step_gain {S : Strategy} {A : Lang} {N₀ : Nat} {r : ℚ}
    (hr : 1 < r) (hpos : ∀ k, 0 < (S.mult (charPrefix A k) (A (lexWord k))).val)
    (hge : ∀ k ≥ N₀, 1 ≤ (S.mult (charPrefix A k) (A (lexWord k))).val)
    (hinf : ∀ M, ∃ k ≥ M, r ≤ (S.mult (charPrefix A k) (A (lexWord k))).val) :
    Succeeds (martingaleOfStrategy S) A := by
  have hmono : ∀ a b, N₀ ≤ a → a ≤ b →
      martingaleOfStrategy S (charPrefix A a) ≤ martingaleOfStrategy S (charPrefix A b) := by
    intro a b ha hab; induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
    | succ b ih =>
        by_cases h : a ≤ b
        · rw [charPrefix_succ, martingaleOfStrategy_append]
          have h1 := ih h; have h2 := hge b (by omega)
          have hnn : 0 ≤ martingaleOfStrategy S (charPrefix A b) :=
            (isMartingale_martingaleOfStrategy S).1 _
          nlinarith
        · have hab' : a = b + 1 := by omega
          rw [hab']
  let nextK (m : Nat) : Nat := Classical.choose (hinf (max N₀ m))
  let seq : Nat → Nat := fun n => Nat.rec N₀ (fun _ prev => nextK prev + 1) n
  have hseqN0 : ∀ n, N₀ ≤ seq n := by
    intro n; cases n with
    | zero => exact le_refl _
    | succ n =>
        have hspec := (Classical.choose_spec (hinf (max N₀ (seq n)))).1
        exact le_trans (le_max_left _ _) (le_trans hspec (Nat.le_succ _))
  refine succeeds_of_ratio_seq seq hr (martingaleOfStrategy_pos_of_pos hpos (seq 0)) fun n => ?_
  have hspec := Classical.choose_spec (hinf (max N₀ (seq n)))
  have hle : seq n ≤ nextK (seq n) := le_trans (le_max_right _ _) hspec.1
  have hgeN : N₀ ≤ nextK (seq n) := le_trans (le_max_left _ _) hspec.1
  have hm := hmono (seq n) (nextK (seq n)) (hseqN0 n) hle
  show r * martingaleOfStrategy S (charPrefix A (seq n)) ≤
    martingaleOfStrategy S (charPrefix A (nextK (seq n) + 1))
  rw [charPrefix_succ, martingaleOfStrategy_append]
  have hnn : 0 ≤ martingaleOfStrategy S (charPrefix A (nextK (seq n))) :=
    (isMartingale_martingaleOfStrategy S).1 _
  nlinarith [hspec.2]

/-- Every singleton language `{A}` with `A ∈ InE` has `p`-measure zero. -/
theorem hasPMeasureZero_singleton_of_inE {A : Lang} (hA : InE A) :
    HasPMeasureZero (fun L => L = A) := by
  rcases hA with ⟨p, c, hof, hcl, hrun⟩
  let bud (σ : Word) : Word := List.replicate (2 ^ c * (σ.length + 1) ^ c) true
  let pred (σ : Word) : Bool :=
    isTrueHead (evalUnaryOp .tailW (simRun (natToBits (encodeProg p)) (lexWord σ.length) (bud σ).length))
  let S : Strategy :=
    { mult := fun σ b => if b == pred σ then ⟨2, 0⟩ else ⟨0, 0⟩
      fair := fun σ => by cases pred σ <;> simp [RatCode.val]
      num_le := fun σ b => by split_ifs <;> decide
      den_le := fun σ b => by split_ifs <;> decide }
  have hpredP : PolyFn (fun σ => [pred σ]) := by
    have hsim := PolyFn.simProg (PolyFn.const (natToBits (encodeProg p)))
      (PolyFn.unary .lexWordW (PolyFn.lenBits PolyFn.id)) (PolyFn.polyPad (2 ^ c) c)
    refine (PolyFn.ite (PolyFn.unary .tailW hsim) (PolyFn.const [true]) (PolyFn.const [false])).congr
      fun σ => ?_
    simp only [pred, bud, evalUnaryOp, bitsToNat_natToBits, List.length_replicate]
    cases isTrueHead (simRun (natToBits (encodeProg p)) (lexWord σ.length)
      (2 ^ c * (σ.length + 1) ^ c)).tail <;> rfl
  have hSP : PolyFn (fun y => encodeRatCode (S.mult (fstWord y) (isTrueHead (sndWord y)))) := by
    have hcond := PolyFn.eqW (PolyFn.ite (PolyFn.snd PolyFn.id) (PolyFn.const [true]) (PolyFn.const [false]))
      (hpredP.comp (PolyFn.fst PolyFn.id))
    refine (PolyFn.ite hcond (PolyFn.const (encodeRatCode ⟨2, 0⟩))
      (PolyFn.const (encodeRatCode ⟨0, 0⟩))).congr fun y => ?_
    dsimp only [S, evalBinOp]
    cases isTrueHead (sndWord y) <;> cases pred (fstWord y) <;> simp [isTrueHead]
  refine ⟨martingaleOfStrategy S, isPComputable_martingaleOfStrategy S hSP, fun L hLA => ?_⟩
  rw [hLA]
  have hpredEq : ∀ k, pred (charPrefix A k) = A (lexWord k) := by
    intro k
    have hlen : (charPrefix A k).length = k := charPrefix_length A k
    have hbd : 2 ^ (c * ((lexWord k).length + 1)) ≤ (bud (charPrefix A k)).length := by
      have hlb := (lexIndex_bounds (lexWord k)).1
      rw [lexIndex_lexWord] at hlb
      have h1 : 2 ^ ((lexWord k).length + 1) ≤ 2 * (k + 1) := by rw [Nat.pow_succ]; omega
      calc 2 ^ (c * ((lexWord k).length + 1))
          = (2 ^ ((lexWord k).length + 1)) ^ c := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (2 * (k + 1)) ^ c := Nat.pow_le_pow_left h1 c
        _ = 2 ^ c * (k + 1) ^ c := Nat.mul_pow 2 (k + 1) c
        _ = (bud (charPrefix A k)).length := by simp [bud, hlen]
    rcases (hrun (lexWord k)).mono hbd with ⟨r, hr⟩
    simp only [pred, hlen, simRun, bitsToNat_natToBits, decodeProg_encodeProg, hr, evalUnaryOp,
      List.tail_cons, isTrueHead_singleton]
  refine succeeds_of_ratio_seq id (by norm_num : (1 : ℚ) < 2) (by simp) fun n => ?_
  show 2 * martingaleOfStrategy S (charPrefix A n) ≤ martingaleOfStrategy S (charPrefix A (n + 1))
  rw [charPrefix_succ, martingaleOfStrategy_append]
  simp [S, hpredEq n, RatCode.val]; linarith

/-- Step-capped universal prediction strategy: simulates program `e` on `lexWord |σ|` for `|σ|`
steps (optionally restricted to all-`true` tally strings) and bets `2×` on its prediction. -/
def predStrategy (tallyOnly : Bool) (e : Nat) : Strategy where
  mult := fun σ b =>
    let w := lexWord σ.length
    let res := simRun (natToBits e) w σ.length
    if (!tallyOnly || w.all id) && isTrueHead res then
      if b == isTrueHead res.tail then ⟨2, 0⟩ else ⟨0, 0⟩
    else ⟨1, 0⟩
  fair := fun σ => by
    dsimp only
    by_cases hc : ((!tallyOnly || (lexWord σ.length).all id) &&
        isTrueHead (simRun (natToBits e) (lexWord σ.length) σ.length)) = true
    · simp only [hc, ↓reduceIte]
      cases isTrueHead (simRun (natToBits e) (lexWord σ.length) σ.length).tail <;>
        simp [RatCode.val]
    · simp [hc, RatCode.val]; norm_num
  num_le := fun σ b => by dsimp only; split_ifs <;> decide
  den_le := fun σ b => by dsimp only; split_ifs <;> decide

private theorem predStrategy_poly (tallyOnly : Bool) :
    PolyFn (fun y => encodeRatCode
      ((predStrategy tallyOnly (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y))))) := by
  have he := PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst PolyFn.id)
  have hσ := PolyFn.fst (PolyFn.snd PolyFn.id)
  have hw := PolyFn.unary .lexWordW (PolyFn.lenBits hσ)
  have hres := PolyFn.simProg he hw hσ
  have hfilt := PolyFn.andB (PolyFn.orB (PolyFn.const [!tallyOnly]) (PolyFn.unary .isAllTrue hw)) hres
  have hbit := PolyFn.ite (PolyFn.snd (PolyFn.snd PolyFn.id)) (PolyFn.const [true]) (PolyFn.const [false])
  have hpred := PolyFn.ite (PolyFn.unary .tailW hres) (PolyFn.const [true]) (PolyFn.const [false])
  refine (PolyFn.ite hfilt
    (PolyFn.ite (PolyFn.eqW hbit hpred) (PolyFn.const (encodeRatCode ⟨2, 0⟩))
      (PolyFn.const (encodeRatCode ⟨0, 0⟩)))
    (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun y => ?_
  dsimp only [predStrategy, evalBinOp, evalUnaryOp]
  simp only [bitsToNat, Nat.zero_add, bitsToNat_natToBits, isTrueHead_singleton]
  by_cases hc : ((!tallyOnly || (lexWord (fstWord (sndWord y)).length).all id) &&
      isTrueHead (simRun (natToBits (bitsToNat (fstWord y))) (lexWord (fstWord (sndWord y)).length)
        (fstWord (sndWord y)).length)) = true
  · simp only [hc, ↓reduceIte]
    cases hb : isTrueHead (sndWord (sndWord y)) <;>
      cases hp : isTrueHead (simRun (natToBits (bitsToNat (fstWord y)))
        (lexWord (fstWord (sndWord y)).length) (fstWord (sndWord y)).length).tail <;>
      simp
  · simp [hc]

/-- The all-`true` tally slice of a language `A`. -/
def tallyPart (A : Lang) : Lang := fun w => w.all id && A w

/-- Every language whose tally slice lies in `InP` falls into a single `p`-measure zero class. -/
theorem hasPMeasureZero_tallyAgree_inP : HasPMeasureZero (fun A => InP (tallyPart A)) := by
  have hU := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (predStrategy true e) σ)
    (fun e => isMartingale_martingaleOfStrategy (predStrategy true e))
    (PolyFn.strategyFamily (predStrategy true) (predStrategy_poly true))
  refine hasPMeasureZero_subset (fun A ⟨f, ⟨p, c, k, hof, hcl, hrun⟩, hAf⟩ => ⟨encodeProg p, ?_⟩) hU
  obtain ⟨n₀, hn₀⟩ := poly_le_two_pow_eventually (c + 1) k
  have hmult : ∀ m, (predStrategy true (encodeProg p)).mult (charPrefix A m) (A (lexWord m)) =
      if (lexWord m).all id ∧ isTrueHead (simRun (natToBits (encodeProg p)) (lexWord m) m) then
        ⟨2, 0⟩ else ⟨1, 0⟩ := by
    intro m; simp only [predStrategy, charPrefix_length, Bool.not_true, Bool.false_or]
    by_cases hw : (lexWord m).all id = true
    · rcases hsim : evalProg m emptyOracle [lexWord m] p with _ | ⟨v, r⟩
      · simp [simRun, bitsToNat_natToBits, decodeProg_encodeProg, hsim, hw, isTrueHead]
      · rcases hrun (lexWord m) with ⟨rf, hrf⟩
        have hv : v = f (lexWord m) := evalProg_det hsim hrf
        have hAf' : A (lexWord m) = isTrueHead v := by
          have := hAf (lexWord m); simp [tallyPart, hw] at this; rwa [hv]
        simp [simRun, bitsToNat_natToBits, decodeProg_encodeProg, hsim, hw, hAf', isTrueHead]
    · simp [hw]
  refine martingaleOfStrategy_succeeds_of_step_gain (N₀ := 0) (r := 2) (by norm_num)
    (fun m => by rw [hmult m]; split_ifs <;> simp [RatCode.val])
    (fun m _ => by rw [hmult m]; split_ifs <;> simp [RatCode.val]) fun M => ?_
  let w := List.replicate (max n₀ (M + 1)) true
  have hwl : w.length = max n₀ (M + 1) := List.length_replicate
  refine ⟨lexIndex w, ?_, ?_⟩
  · have h1 := (lexIndex_bounds w).1; have h2 : w.length < 2 ^ w.length := Nat.lt_two_pow_self
    rw [hwl] at h1 h2; omega
  · rw [hmult (lexIndex w), lexWord_lexIndex]
    have hall : w.all id = true := by simp [w]
    have hbd : c * (w.length + 1) ^ k ≤ lexIndex w := by
      have h1 := hn₀ w.length (by rw [hwl]; omega)
      have h2 := (lexIndex_bounds w).1
      have h3 : (c + 1) * (w.length + 1) ^ k = c * (w.length + 1) ^ k + (w.length + 1) ^ k := by ring
      have h4 : 1 ≤ (w.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    rcases RunsIn.mono hbd (hrun w) with ⟨r, hr⟩
    simp [hall, simRun, bitsToNat_natToBits, decodeProg_encodeProg, hr, isTrueHead, RatCode.val]

/-- Lutz's fundamental theorem that `P` has `p`-measure zero (`μ_p(P) = 0`). -/
theorem hasPMeasureZero_inP : HasPMeasureZero InP :=
  hasPMeasureZero_subset (fun A ⟨f, hf, hAf⟩ =>
    ⟨fun w => [w.all id && isTrueHead (f w)],
      (PolyFn.andB (PolyFn.unary .isAllTrue PolyFn.id) hf).congr fun w => by
        simp [evalUnaryOp, isTrueHead_singleton],
      fun w => by simp [tallyPart, hAf w, isTrueHead_singleton]⟩) hasPMeasureZero_tallyAgree_inP

/-- Single-step diagonalization choice minimizing `r (σ ++ [b])`. -/
def diagStep (r : Word → RatCode) (σ : Word) : Bool :=
  leRatCode (r (σ ++ [true])) (r (σ ++ [false]))

/-- Length-`k` characteristic prefix built by greedy minimization of `r`. -/
def diagPrefix (r : Word → RatCode) : Nat → Word
  | 0 => []
  | k + 1 => let σ := diagPrefix r k; σ ++ [diagStep r σ]

/-- Diagonal language `L_r ∈ E` defeating a `p`-computable martingale `r`. -/
def diagLang (r : Word → RatCode) : Lang := fun w => diagStep r (diagPrefix r (lexIndex w))

/-- Lutz's Measure Conservation Theorem (`μ_p(E) ≠ 0`): no `p`-computable exact rational martingale
succeeds on every language in `InE`. -/
theorem not_hasPMeasureZero_inE : ¬ HasPMeasureZero InE := by
  rintro ⟨d, ⟨hm, r, hval, hpoly⟩, hsucc⟩
  have hchar : ∀ k, charPrefix (diagLang r) k = diagPrefix r k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [charPrefix_succ, ih]; simp [diagPrefix, diagLang]
  have hle : ∀ k, d (diagPrefix r k) ≤ d [] := by
    intro k; induction k with
    | zero => exact le_refl _
    | succ k ih =>
        dsimp only [diagPrefix]; have h2 := hm.2 (diagPrefix r k)
        by_cases hb : diagStep r (diagPrefix r k) = true
        · rw [hb]; have hcmp := (leRatCode_iff _ _).mp hb; rw [hval, hval] at hcmp; linarith
        · have hbf : diagStep r (diagPrefix r k) = false := by cases h : diagStep r _ <;> simp_all
          rw [hbf]; have hcmp : ¬ (r (diagPrefix r k ++ [true])).val ≤ (r (diagPrefix r k ++ [false])).val :=
            fun h => hb ((leRatCode_iff _ _).mpr h)
          rw [hval, hval] at hcmp; linarith
  have hstepP : PolyFn (fun y => sndWord (sndWord y) ++ [diagStep r (sndWord (sndWord y))]) := by
    have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
    have hT := hpoly.comp (PolyFn.append hacc (PolyFn.const [true]))
    have hF := hpoly.comp (PolyFn.append hacc (PolyFn.const [false]))
    exact (PolyFn.append hacc (PolyFn.leRat hT hF)).congr fun y => by simp [diagStep]
  have hcntP : PolyFn (fun p => (sndWord p).take (lexIndex (fstWord p))) :=
    (PolyFn.binary .takeBits (PolyFn.snd PolyFn.id) (PolyFn.unary .lexIndexW (PolyFn.fst PolyFn.id))).congr
      fun p => by simp [evalBinOp, evalUnaryOp]
  have hprefP : PolyFn (fun p => iterLoop (fun y => sndWord (sndWord y) ++
      [diagStep r (sndWord (sndWord y))]) p ((sndWord p).take (lexIndex (fstWord p))).length []) :=
    PolyFn.loopNat hcntP (PolyFn.const []) hstepP 1 0 (fun _ _ acc _ => by simp)
  have hiterEq : ∀ p k, iterLoop (fun y => sndWord (sndWord y) ++
      [diagStep r (sndWord (sndWord y))]) p k [] = diagPrefix r k := by
    intro p k; induction k with | zero => rfl | succ k ih => rw [iterLoop_succ, ih]; simp [diagPrefix]
  have hdiagE : InE (diagLang r) := by
    have hT := hpoly.comp (PolyFn.append hprefP (PolyFn.const [true]))
    have hF := hpoly.comp (PolyFn.append hprefP (PolyFn.const [false]))
    refine InE_of_PolyFn_expPad (PolyFn.leRat hT hF) 1 fun x => ?_
    have hlt : lexIndex x ≤ 2 ^ (1 * (x.length + 1)) := by
      have := (lexIndex_bounds x).2; simp; omega
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_take, List.length_replicate,
      Nat.min_eq_left hlt, hiterEq, isTrueHead_singleton]
    rfl
  rcases hsucc (diagLang r) hdiagE (d [] + 1) with ⟨k, hk⟩
  rw [hchar k] at hk; linarith [hle k]

/-- Exponential unpadding of a language `A` via its tally slice: `y ↦ A (1^{lexIndex y})`. -/
def unpadLang (A : Lang) : Lang := fun y => A (List.replicate (lexIndex y) true)

/-- Lutz's foundational consequence of `μ_p(NP) ≠ 0`: if `NP` does not have `p`-measure zero, then
`P ≠ NP` and `E ≠ NE` (via Book's tally padding on an `NP` language whose tally slice is outside
`P`). -/
theorem np_not_small_implies_p_ne_np_and_e_ne_ne (hNP : ¬ HasPMeasureZero InNP) :
    (∃ L : Lang, InNP L ∧ ¬ InP L) ∧ (∃ L : Lang, InNE L ∧ ¬ InE L) := by
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h; exact hNP (hasPMeasureZero_subset h hasPMeasureZero_inP)
  · have hT : ∃ A : Lang, InNP A ∧ ¬ InP (tallyPart A) := by
      by_contra h; push Not at h; exact hNP (hasPMeasureZero_subset h hasPMeasureZero_tallyAgree_inP)
    rcases hT with ⟨A, ⟨V, cv, kv, hV, hAV⟩, hnotP⟩
    refine ⟨unpadLang A, ?_, ?_⟩
    · let V' (z : Word) : Word :=
        [decide ((sndWord z).length ≤ cv * ((fstWord z).length + 1) ^ kv) && isTrueHead (V z)]
      have hV' : PolyFn V' :=
        (PolyFn.andB (PolyFn.lenLe (PolyFn.snd PolyFn.id)
          ((PolyFn.polyPad cv kv).comp (PolyFn.fst PolyFn.id))) hV).congr fun z => by
            simp only [V', isTrueHead_singleton, List.length_replicate]
      let V'' (z : Word) : Word :=
        V' (pairWord ((sndWord z).take (lexIndex (fstWord (fstWord z)))) (sndWord (fstWord z)))
      have hV'' : PolyFn V'' := (hV'.comp (PolyFn.pair
        (PolyFn.binary .takeBits (PolyFn.snd PolyFn.id)
          (PolyFn.unary .lexIndexW (PolyFn.fst (PolyFn.fst PolyFn.id))))
        (PolyFn.snd (PolyFn.fst PolyFn.id)))).congr fun z => by simp [V'', evalBinOp, evalUnaryOp]
      rcases hV'' with ⟨pv, cp, kp, hofp, hclp, hrunp⟩
      obtain ⟨pe, ce, hofe, hcle, hrune⟩ := exists_expPad_prog 1
      obtain ⟨dw, hdw⟩ := poly_le_two_pow_linear cv kv
      obtain ⟨dp, hdp⟩ := poly_le_two_pow_linear cp kp
      let verifP : WordProg := .letE (.binary .pairW (.var 0) (.letE (.unary .fstW (.var 0)) pe)) pv
      let dw' := dw + 2 * kv + 2
      let C := ce + dp + (dw' + 4) * (kp + 1) + 10
      refine ⟨verifP, C, dw', by simp [verifP, OracleFree, hofe, hofp],
        by simp [verifP, ClosedAt, ClosedAt_mono (by omega : 1 ≤ 2) pe hcle,
          ClosedAt_mono (by omega : 1 ≤ 2) pv hclp], fun y => ?_⟩
      let x := List.replicate (lexIndex y) true
      let pad := List.replicate (2 ^ (1 * (y.length + 1))) true
      have hxlen : lexIndex y ≤ pad.length := by have := (lexIndex_bounds y).2; simp [pad]; omega
      have hrun_pair : ∀ wit : Word, wit.length ≤ 2 ^ (dw' * (y.length + 1)) →
          RunsIn verifP emptyOracle [pairWord y wit] (2 ^ (C * (y.length + 1)))
            (V' (pairWord x wit)) := by
        intro wit hwit
        let arg := pairWord (pairWord y wit) pad
        have h1 : RunsIn (.letE (.unary .fstW (.var 0)) pe) emptyOracle [pairWord y wit]
            ((1 + unaryOpCost .fstW (pairWord y wit) + 1) + 2 ^ (ce * (y.length + 1)) + 1) pad :=
          RunsIn.letE (by simpa [evalUnaryOp] using RunsIn.unary .fstW (RunsIn.var emptyOracle [pairWord y wit] 0))
            (by rcases hrune y with ⟨r, hr⟩; exact ⟨r, by rwa [evalProg_closedAt1 hcle]⟩)
        have h2 : RunsIn pv emptyOracle [arg, pairWord y wit] (cp * (arg.length + 1) ^ kp)
            (V' (pairWord x wit)) := by
          have hVeq : V'' arg = V' (pairWord x wit) := by
            simp [V'', arg, x, pad, List.take_replicate, Nat.min_eq_left (by simpa [pad] using hxlen)]
          rcases hrunp arg with ⟨r, hr⟩; rw [hVeq] at hr
          exact ⟨r, by rwa [evalProg_closedAt1 hclp]⟩
        have h0 : RunsIn (.var 0) emptyOracle [pairWord y wit] 1 (pairWord y wit) := by
          simpa using RunsIn.var emptyOracle [pairWord y wit] 0
        refine (RunsIn.letE (RunsIn.binary .pairW h0 h1) h2).mono ?_
        have hpow_le : ∀ a b, a ≤ b → 2 ^ (a * (y.length + 1)) ≤ 2 ^ (b * (y.length + 1)) := fun a b h =>
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
        have hyl : y.length + 1 ≤ 2 ^ (y.length + 1) := le_of_lt Nat.lt_two_pow_self
        have harg : arg.length + 1 ≤ 2 ^ ((dw' + 3) * (y.length + 1)) := by
          have hA : 2 ^ (y.length + 1) ≤ 2 ^ (dw' * (y.length + 1)) := by
            simpa [Nat.one_mul] using hpow_le 1 dw' (by dsimp [dw']; omega)
          have hB : 8 * 2 ^ (dw' * (y.length + 1)) ≤ 2 ^ ((dw' + 3) * (y.length + 1)) := by
            have : 8 = 2 ^ 3 := by decide
            rw [this, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
          have : 1 ≤ 2 ^ (dw' * (y.length + 1)) := Nat.one_le_two_pow
          simp only [arg, pad, pairWord_length, List.length_replicate, Nat.one_mul]; omega
        have hcp : cp * (arg.length + 1) ^ kp ≤ 2 ^ ((dp + (dw' + 3) * kp) * (y.length + 1)) := by
          have hcp0 : cp ≤ 2 ^ (dp * (y.length + 1)) :=
            le_trans (Nat.le_mul_of_pos_right cp (Nat.one_le_pow _ _ (by omega))) (hdp y.length)
          calc cp * (arg.length + 1) ^ kp
              ≤ 2 ^ (dp * (y.length + 1)) * (2 ^ ((dw' + 3) * (y.length + 1))) ^ kp :=
                Nat.mul_le_mul hcp0 (Nat.pow_le_pow_left harg kp)
            _ = 2 ^ ((dp + (dw' + 3) * kp) * (y.length + 1)) := by
                rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
        let E := ce + dp + (dw' + 4) * (kp + 1)
        have hE1 := hpow_le ce E (by dsimp [E]; omega)
        have hE2 := hpow_le dw' E (by dsimp [E]; nlinarith)
        have hE3 := hpow_le (dp + (dw' + 3) * kp) E (by dsimp [E]; nlinarith)
        have hE4 : 2 ^ (y.length + 1) ≤ 2 ^ (E * (y.length + 1)) := by
          simpa [Nat.one_mul] using hpow_le 1 E (by dsimp [E]; nlinarith)
        have hE5 : 32 * 2 ^ (E * (y.length + 1)) ≤ 2 ^ (C * (y.length + 1)) := by
          have : 32 = 2 ^ 5 := by decide
          rw [this, ← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [C, E]; nlinarith
        have hpos : 1 ≤ 2 ^ (E * (y.length + 1)) := Nat.one_le_two_pow
        simp only [unaryOpCost, binOpCost, pad, pairWord_length, List.length_replicate, Nat.one_mul] at *
        omega
      constructor
      · intro hy; rcases (hAV x).mp hy with ⟨wit, hwit, hok⟩
        have hwit' : wit.length ≤ 2 ^ (dw' * (y.length + 1)) := by
          have hcv0 : cv ≤ 2 ^ (dw * (y.length + 1)) :=
            le_trans (Nat.le_mul_of_pos_right cv (Nat.one_le_pow _ _ (by omega))) (hdw y.length)
          have hx1 : x.length + 1 ≤ 2 ^ (2 * (y.length + 1)) := by
            have : 1 ≤ 2 ^ (y.length + 1) := Nat.one_le_two_pow
            have : 2 * 2 ^ (y.length + 1) ≤ 2 ^ (2 * (y.length + 1)) := by
              rw [Nat.mul_comm, ← Nat.pow_succ]; apply Nat.pow_le_pow_right (by decide); omega
            simp only [x, List.length_replicate]; have := (lexIndex_bounds y).2; omega
          calc wit.length ≤ cv * (x.length + 1) ^ kv := hwit
            _ ≤ 2 ^ (dw * (y.length + 1)) * (2 ^ (2 * (y.length + 1))) ^ kv :=
                Nat.mul_le_mul hcv0 (Nat.pow_le_pow_left hx1 kv)
            _ = 2 ^ ((dw + 2 * kv) * (y.length + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
            _ ≤ 2 ^ (dw' * (y.length + 1)) := Nat.pow_le_pow_right (by decide) (by dsimp [dw']; nlinarith)
        refine ⟨wit, hwit', ?_⟩; simpa [V', hwit, hok] using hrun_pair wit hwit'
      · rintro ⟨wit, hwit, ⟨r₁, hr₁⟩⟩
        rcases hrun_pair wit hwit with ⟨r₂, hr₂⟩
        have hdet : V' (pairWord x wit) = [true] := (evalProg_det hr₁ hr₂).symm
        simp only [V', List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq,
          fstWord_pairWord, sndWord_pairWord] at hdet
        exact (hAV x).mpr ⟨wit, hdet.1, hdet.2⟩
    · rintro ⟨p, c, hof, hcl, hrun⟩
      apply hnotP
      let bud (w : Word) : Word := List.replicate (2 ^ c * (w.length + 1) ^ c) true
      have hsim := PolyFn.simProg (PolyFn.const (natToBits (encodeProg p)))
        (PolyFn.unary .lexWordW (PolyFn.lenBits PolyFn.id)) (PolyFn.polyPad (2 ^ c) c)
      refine ⟨fun w => if w.all id then evalUnaryOp .tailW (simRun (natToBits (encodeProg p))
          (lexWord w.length) (bud w).length) else [false],
        (PolyFn.ite (PolyFn.unary .isAllTrue PolyFn.id) (PolyFn.unary .tailW hsim)
          (PolyFn.const [false])).congr fun w => by
          by_cases hw : w.all id = true <;> simp [evalUnaryOp, isTrueHead, bud, hw], fun w => ?_⟩
      by_cases hw : w.all id = true
      · have hwEq : w = List.replicate w.length true :=
          List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by simpa using (List.all_eq_true.mp hw) b hb⟩
        have hbd : 2 ^ (c * ((lexWord w.length).length + 1)) ≤ (bud w).length := by
          have h1 := (lexIndex_bounds (lexWord w.length)).1; rw [lexIndex_lexWord] at h1
          have h2 : 2 ^ ((lexWord w.length).length + 1) ≤ 2 * (w.length + 1) := by rw [Nat.pow_succ]; omega
          calc 2 ^ (c * ((lexWord w.length).length + 1))
              = (2 ^ ((lexWord w.length).length + 1)) ^ c := by rw [← Nat.pow_mul, Nat.mul_comm]
            _ ≤ (2 * (w.length + 1)) ^ c := Nat.pow_le_pow_left h2 c
            _ = (bud w).length := by rw [Nat.mul_pow]; simp [bud]
        rcases (hrun (lexWord w.length)).mono hbd with ⟨r, hr⟩
        simp only [tallyPart, hw, Bool.true_and, ↓reduceIte, simRun, bitsToNat_natToBits,
          decodeProg_encodeProg, hr, evalUnaryOp, List.tail_cons, isTrueHead_singleton, unpadLang,
          lexIndex_lexWord, ← hwEq]
      · simp [tallyPart, hw, isTrueHead]

end PNP.LM96ResourceMeasureAndMartingaleCore

