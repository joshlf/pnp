/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buhrman–van Melkebeek (1999) Core: Resource-Bounded Measure and Query-Correlation Betting

This module builds the foundational computability, reducibility, and pure-`ℚ` Lutz `p`-measure /
`p₂`-measure martingale infrastructure for Harry Buhrman and Dieter van Melkebeek,
*"Hard Sets Are Hard to Find"*, *Journal of Computer and System Sciences* **59**(2):327–345, 1999
(`doi:10.1006/jcss.1999.1650`).

## Contents

1. **Length-Lexicographic Binary Words and Pairing (`Section 1`):**
   - `Word`, `Lang`, `Oracle`, bijective length-lexicographic encoding `wordToNat` / `natToWord`,
     characteristic prefixes `charPrefix`, self-delimiting pairing `pairWord` / `unpairWord`, and
     length-`n` enumeration `wordsOfLen`.
2. **Pure-`ℚ` Martingales, Exact Conservation, Delayed Start, and Stage Products (`Section 2`):**
   - `RatMartingale`, `IsMartingale`, `IsSuperMartingale`, `Succeeds`.
   - Exact finite-prefix conservation `bvm99_martingale_conservation`, Ville's maximal prefix
     inequality, delayed-start normalization `delayUnitMartingale`, exact finite-truncation
     countable union martingales, and disjoint-stage product martingales.
3. **Concrete Bit-Charged Clocked `WordProg` / `OracleProg` and `PureExpr` Calculus (`Section 3`):**
   - Concrete first-order value domain `Val` with exact bit-size `valSize`, countable AST
     `WordProg` with universal oracle-free interpreter `simProg` and exact Gödel coding
     `encodeWordProg` / `decodeWordProg`, fuel-threading operational evaluator `evalProg`, and
     compositional `RunsIn` / `PureExpr` fuel calculus.
4. **Complexity Classes, Reducibility Hierarchy, and Hardness Sets (`Section 4`):**
   - `PolyWordProg`, `OracleProg`, `InP`, `InNP`, `InE`, `InEXP`, `PolyManyOneRed`,
     `BoundedTTRed`, `LogTTRed`, `SublinearTTRed`, `PolyTTRed`, `PolyTuringRed`, `HardSetsOf`,
     and `CompleteSetsOf`.
5. **`p`-Measure, `p₂`-Measure, Uniform Unions, and Measure Conservation (`Section 5`):**
   - `PTimeMartingale`, `P2TimeMartingale`, `HasPMeasureZero`, `HasP2MeasureZero`,
     `hasPMeasureZero_imp_hasP2MeasureZero`, `hasPMeasureZero_union`, and
     `bvm99_p_union_measure_zero`.
6. **Query-Correlation & Disjoint-Block Counting Engine (`Section 6`):**
   - Exact conditional event martingales `condEventMartingale`, exact martingale law
     `isMartingale_condEventMartingale`, low-fiber averaging `bvm99_exists_low_fiber_target`,
     and the query-compression and betting gain theorem `bvm99_block_query_tree_entropy`.
-/

set_option autoImplicit false

namespace PNP.BvM99MeasureAndQueryHardnessCore

open scoped BigOperators

/-! ## Section 1: Length-Lexicographic Binary Words, Pairing, and Characteristic Prefixes -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language represented by its characteristic function `{0,1}* → Bool`. -/
abbrev Lang := Word → Bool

/-- An oracle over binary query strings `{0,1}* → Bool`. -/
abbrev Oracle := Word → Bool

/-- Standard length-lexicographic bijective base-2 encoding of `{0,1}*` onto `ℕ`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, `[false, true] ↦ 4`, …. -/
def wordToNat (w : Word) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- `wordToNat [] = 0`. -/
@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

/-- Appending a single bit updates `wordToNat` by `2 * wordToNat w + (1 or 2)`. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 2 else 1 := by
  simp [wordToNat, List.foldl_append]

/-- Inverse of `wordToNat`, decoding each `n : ℕ` into its unique length-lexicographic word. -/
def natToWord (n : ℕ) : Word :=
  if _h : n = 0 then []
  else natToWord ((n - 1) / 2) ++ [decide ((n - 1) % 2 = 1)]
termination_by n

/-- `natToWord 0 = []`. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := by
  unfold natToWord; rfl

/-- Unfolding equation for `natToWord` on positive natural numbers. -/
theorem natToWord_succ (n : ℕ) :
    natToWord (n + 1) = natToWord (n / 2) ++ [decide (n % 2 = 1)] := by
  conv_lhs => unfold natToWord
  simp

/-- Decoding after encoding recovers the original binary word. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact natToWord_zero
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natToWord_succ]
      have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w) % 2 = 0 := by omega
      simp [hdiv, hmod, ih]
    | true =>
      simp only [↓reduceIte, show 2 * wordToNat w + 2 = (2 * wordToNat w + 1) + 1 by omega,
        natToWord_succ]
      have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, ih]

/-- Encoding after decoding recovers the original natural number. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToWord_succ, wordToNat_append_singleton, ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro u v h
  have := congrArg natToWord h
  simpa using this

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := by
  intro m n h
  have := congrArg wordToNat h
  simpa using this

/-- Lower and upper bounds on `wordToNat w` in terms of `w.length`. -/
theorem wordToNat_bounds (w : Word) :
    2 ^ w.length - 1 ≤ wordToNat w ∧ wordToNat w + 1 < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton]
    have hpow : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    have hpow1 : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by ring
    have hpow2 : 2 ^ (w.length + 1 + 1) = 2 * 2 ^ (w.length + 1) := by ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Strict length ordering implies strict `wordToNat` ordering. -/
theorem wordToNat_lt_of_length_lt {u v : Word} (h : u.length < v.length) :
    wordToNat u < wordToNat v := by
  have hu := (wordToNat_bounds u).2
  have hv := (wordToNat_bounds v).1
  have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) h
  have hpos : 1 ≤ 2 ^ v.length := Nat.one_le_two_pow
  omega

/-- Monotonicity of word length under `wordToNat`. -/
theorem length_le_of_wordToNat_le {u v : Word} (h : wordToNat u ≤ wordToNat v) :
    u.length ≤ v.length := by
  by_contra hlt
  have := wordToNat_lt_of_length_lt (Nat.lt_of_not_ge hlt)
  omega

/-- Length of `natToWord n` is bounded by `Nat.log 2 (n + 1)`. -/
theorem natToWord_length_le_log2 (n : ℕ) : (natToWord n).length ≤ Nat.log 2 (n + 1) := by
  have hb := (wordToNat_bounds (natToWord n)).1
  rw [wordToNat_natToWord] at hb
  have hpos : 1 ≤ 2 ^ (natToWord n).length := Nat.one_le_two_pow
  exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)

/-- The canonical all-`false` word of length `n`. -/
def zerosWord (n : ℕ) : Word := List.replicate n false

/-- Length of `zerosWord n` is `n`. -/
@[simp] theorem zerosWord_length (n : ℕ) : (zerosWord n).length = n := List.length_replicate

/-- Exact `wordToNat` value of `zerosWord n`: `2 ^ n - 1`. -/
theorem wordToNat_zerosWord (n : ℕ) : wordToNat (zerosWord n) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrep : zerosWord (n + 1) = zerosWord n ++ [false] := by
      simp [zerosWord, List.replicate_succ']
    rw [hrep, wordToNat_append_singleton, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [Bool.false_eq_true, ↓reduceIte, pow_succ']
    omega

/-- Exact list of all `2 ^ n` binary words of length `n`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has exactly `2 ^ n` elements. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsOfLen, ih, pow_succ'] ; omega

/-- Membership in `wordsOfLen n` characterizes words of length `n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` contains no duplicates. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen]
    rw [List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

/-- First `m` bits of the characteristic sequence of language `L` in length-lex order. -/
def charPrefix (L : Lang) (m : ℕ) : List Bool :=
  (List.range m).map (fun i => L (natToWord i))

/-- Length of `charPrefix L m` is `m`. -/
@[simp] theorem charPrefix_length (L : Lang) (m : ℕ) : (charPrefix L m).length = m := by
  simp [charPrefix]

/-- `charPrefix L 0 = []`. -/
@[simp] theorem charPrefix_zero (L : Lang) : charPrefix L 0 = [] := rfl

/-- Step equation for `charPrefix`. -/
theorem charPrefix_succ (L : Lang) (m : ℕ) :
    charPrefix L (m + 1) = charPrefix L m ++ [L (natToWord m)] := by
  simp [charPrefix, List.range_succ]

/-- Indexing into `charPrefix L m` recovers `L (natToWord i)`. -/
@[simp] theorem charPrefix_getElem (L : Lang) (m i : ℕ) (hi : i < (charPrefix L m).length) :
    (charPrefix L m)[i] = L (natToWord i) := by
  simp [charPrefix]

/-- Taking the first `k` bits of `charPrefix L m` yields `charPrefix L (min k m)`. -/
theorem charPrefix_take (L : Lang) (m k : ℕ) :
    (charPrefix L m).take k = charPrefix L (min k m) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.length_take, charPrefix_length] at hi₁
    have h1 : i < k := lt_of_lt_of_le hi₁ (Nat.min_le_left _ _)
    have h2 : i < m := lt_of_lt_of_le hi₁ (Nat.min_le_right _ _)
    simp [List.getElem_take, charPrefix]

/-- Congruence of `charPrefix` when two languages agree below index `m`. -/
theorem charPrefix_congr {L₁ L₂ : Lang} {m : ℕ}
    (h : ∀ i < m, L₁ (natToWord i) = L₂ (natToWord i)) :
    charPrefix L₁ m = charPrefix L₂ m := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [charPrefix_length] at hi₁
    simp [charPrefix, h i hi₁]

/-- Characteristic prefix of `L` strictly preceding word `x`. -/
theorem charPrefix_getD (L : Lang) (m : ℕ) (x : Word) (hx : wordToNat x < m) :
    (charPrefix L m).getD (wordToNat x) false = L x := by
  have hlt : wordToNat x < (charPrefix L m).length := by simpa using hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    charPrefix_getElem, natToWord_wordToNat]

/-- Language represented by a finite characteristic prefix `w` (defaulting to `false` beyond `|w|`). -/
def prefixLang (w : List Bool) : Lang :=
  fun x => w.getD (wordToNat x) false

/-- `charPrefix (prefixLang w) w.length = w`. -/
@[simp] theorem charPrefix_prefixLang (w : List Bool) :
    charPrefix (prefixLang w) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [charPrefix_length] at hi₁
    simp [charPrefix, prefixLang, wordToNat_natToWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₁]

/-- Self-delimiting unary prefix: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : ℕ) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
    rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]
    rfl

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- Inverse of `pairWord`, returning `none` on malformed inputs. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Round-trip law: `unpairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  simp

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- First projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def fstWord (xs : Word) : Word := (unpairWord xs).map Prod.fst |>.getD []

/-- Second projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def sndWord (xs : Word) : Word := (unpairWord xs).map Prod.snd |>.getD []

/-- `fstWord (pairWord x y) = x`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x y) = y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-! ## Section 2: Pure-`ℚ` Lutz Martingales, Conservation Law, Delayed Start, and Stage Products -/

/-- A pure-rational martingale or supermartingale mapping finite characteristic prefixes to `ℚ`. -/
abbrev RatMartingale := List Bool → ℚ

/-- Exact fairness condition for a non-negative rational martingale. -/
def IsMartingale (d : RatMartingale) : Prop :=
  (∀ w : List Bool, 0 ≤ d w) ∧
  (∀ w : List Bool, 2 * d w = d (w ++ [false]) + d (w ++ [true]))

/-- Exact supermartingale condition (`d(w0) + d(w1) ≤ 2 d(w)` and `d(w) ≥ 0`). -/
def IsSuperMartingale (d : RatMartingale) : Prop :=
  (∀ w : List Bool, 0 ≤ d w) ∧
  (∀ w : List Bool, d (w ++ [false]) + d (w ++ [true]) ≤ 2 * d w)

/-- Every exact martingale is a supermartingale. -/
theorem IsMartingale.isSuperMartingale {d : RatMartingale} (hd : IsMartingale d) :
    IsSuperMartingale d :=
  ⟨hd.1, fun w => (hd.2 w).symm.le⟩

/-- A constant non-negative function is a martingale. -/
theorem isMartingale_const {c : ℚ} (hc : 0 ≤ c) : IsMartingale (fun _ => c) :=
  ⟨fun _ => hc, fun _ => by ring⟩

/-- Pointwise sum of two martingales is a martingale. -/
theorem isMartingale_add {d₁ d₂ : RatMartingale} (h₁ : IsMartingale d₁) (h₂ : IsMartingale d₂) :
    IsMartingale (fun w => d₁ w + d₂ w) :=
  ⟨fun w => add_nonneg (h₁.1 w) (h₂.1 w), fun w => by linarith [h₁.2 w, h₂.2 w]⟩

/-- Non-negative rational scalar multiple of a martingale is a martingale. -/
theorem isMartingale_smul {c : ℚ} (hc : 0 ≤ c) {d : RatMartingale} (hd : IsMartingale d) :
    IsMartingale (fun w => c * d w) :=
  ⟨fun w => mul_nonneg hc (hd.1 w), fun w => by
    have h := hd.2 w
    calc 2 * (c * d w) = c * (2 * d w) := by ring
      _ = c * (d (w ++ [false]) + d (w ++ [true])) := by rw [h]
      _ = c * d (w ++ [false]) + c * d (w ++ [true]) := by ring⟩

/-- Finite weighted sum of martingales is a martingale. -/
theorem isMartingale_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (d : ι → RatMartingale)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hd : ∀ i ∈ s, IsMartingale (d i)) :
    IsMartingale (fun w => ∑ i ∈ s, c i * d i w) := by
  refine ⟨fun w => Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) ((hd i hi).1 w), fun w => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (hd i hi).2 w
  calc 2 * (c i * d i w) = c i * (2 * d i w) := by ring
    _ = c i * (d i (w ++ [false]) + d i (w ++ [true])) := by rw [h]
    _ = c i * d i (w ++ [false]) + c i * d i (w ++ [true]) := by ring

/-- A martingale `d` succeeds on language `L` iff its capital along `L` is unbounded above. -/
def Succeeds (d : RatMartingale) (L : Lang) : Prop :=
  ∀ B : ℚ, ∃ m : ℕ, B ≤ d (charPrefix L m)

/-- If a supermartingale hits `0` at prefix `w`, it remains `0` on every finite extension `w ++ u`. -/
theorem isSuperMartingale_zero_absorbing {d : RatMartingale} (hd : IsSuperMartingale d)
    {w : List Bool} (hw : d w = 0) (u : List Bool) : d (w ++ u) = 0 := by
  induction u using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    have hsum := hd.2 (w ++ u)
    rw [ih] at hsum
    have h0 := hd.1 (w ++ u ++ [false])
    have h1 := hd.1 (w ++ u ++ [true])
    cases b <;> linarith

/-- Every supermartingale grows by at most a factor of `2` per bit. -/
theorem isSuperMartingale_step_le_two_mul {d : RatMartingale} (hd : IsSuperMartingale d)
    (w : List Bool) (b : Bool) : d (w ++ [b]) ≤ 2 * d w := by
  have hsum := hd.2 w
  have h0 := hd.1 (w ++ [false])
  have h1 := hd.1 (w ++ [true])
  cases b <;> linarith

/-- Splitting a finite sum over `Fin (n + 1) → Bool` by the head bit `x 0`. -/
private theorem sum_fin_succ_bool {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ x : Fin (n + 1) → Bool, f x =
      (∑ y : Fin n → Bool, f (Fin.cons false y)) +
      (∑ y : Fin n → Bool, f (Fin.cons true y)) := by
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
      right_inv := fun x => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp [e, add_comm]

/-- Helper rewriting `w ++ List.ofFn (Fin.cons b y)` as `(w ++ [b]) ++ List.ofFn y`. -/
private theorem append_ofFn_cons (w : List Bool) (b : Bool) {n : ℕ} (y : Fin n → Bool) :
    w ++ List.ofFn (Fin.cons b y) = (w ++ [b]) ++ List.ofFn y := by
  simp [List.ofFn_succ, List.append_assoc]

/-- **Exact Martingale Conservation Law (`bvm99_martingale_conservation`):**
For any rational martingale `d`, base prefix `u`, and extension length `n`,
`∑_{v ∈ {0,1}^n} d(u ++ v) = 2^n · d(u)`. -/
theorem bvm99_martingale_conservation {d : RatMartingale} (hd : IsMartingale d)
    (u : List Bool) (n : ℕ) :
    ∑ x : Fin n → Bool, d (u ++ List.ofFn x) = (2 : ℚ) ^ n * d u := by
  induction n generalizing u with
  | zero =>
    simp
  | succ n ih =>
    rw [sum_fin_succ_bool]
    simp_rw [append_ofFn_cons]
    rw [ih (u ++ [false]), ih (u ++ [true]), ← mul_add, ← hd.2 u]
    ring

/-- List-level form of exact martingale conservation over `wordsOfLen n`. -/
theorem bvm99_martingale_conservation_list {d : RatMartingale} (hd : IsMartingale d)
    (u : List Bool) (n : ℕ) :
    ((wordsOfLen n).map (fun v => d (u ++ v))).sum = (2 : ℚ) ^ n * d u := by
  induction n generalizing u with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map]
    have h0 : ∀ v : Word, u ++ (false :: v) = (u ++ [false]) ++ v := fun v => by simp
    have h1 : ∀ v : Word, u ++ (true :: v) = (u ++ [true]) ++ v := fun v => by simp
    have hm0 : ((wordsOfLen n).map ((fun v => d (u ++ v)) ∘ (false :: ·))).sum =
        ((wordsOfLen n).map (fun v => d ((u ++ [false]) ++ v))).sum := by
      congr 1; exact List.map_congr_left fun v _ => by simp
    have hm1 : ((wordsOfLen n).map ((fun v => d (u ++ v)) ∘ (true :: ·))).sum =
        ((wordsOfLen n).map (fun v => d ((u ++ [true]) ++ v))).sum := by
      congr 1; exact List.map_congr_left fun v _ => by simp
    rw [hm0, hm1, ih (u ++ [false]), ih (u ++ [true]), ← mul_add, ← hd.2 u]
    ring

/-- **Endpoint Ville Inequality (`bvm99_ville_endpoint_inequality`):**
For any rational martingale `d` and threshold `B`, the fraction of length-`n` words
reaching capital `≥ B` is at most `d([]) / B` (expressed without division). -/
theorem bvm99_ville_endpoint_inequality {d : RatMartingale} (hd : IsMartingale d)
    (n : ℕ) (B : ℚ) :
    ((Finset.univ.filter fun x : Fin n → Bool => B ≤ d (List.ofFn x)).card : ℚ) * B ≤
      (2 : ℚ) ^ n * d [] := by
  have hcons := bvm99_martingale_conservation hd [] n
  simp only [List.nil_append] at hcons
  rw [← hcons]
  calc
    ((Finset.univ.filter fun x : Fin n → Bool => B ≤ d (List.ofFn x)).card : ℚ) * B
        = ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => B ≤ d (List.ofFn x)), B := by
          simp
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => B ≤ d (List.ofFn x)),
          d (List.ofFn x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x : Fin n → Bool, d (List.ofFn x) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => hd.1 (List.ofFn x)

/-- **Delayed-Start Normalized Martingale (`delayUnitMartingale`):**
Holds constant `1` on all prefixes of length `≤ N₀`, then tracks `d(w) / d(w.take N₀)` (or `1` if
`d(w.take N₀) = 0`), preserving exact martingale fairness and success on every language. -/
def delayUnitMartingale (N₀ : ℕ) (d : RatMartingale) : RatMartingale :=
  fun w =>
    if w.length ≤ N₀ then 1
    else
      let base := d (w.take N₀)
      if base = 0 then 1 else d w / base

/-- `delayUnitMartingale N₀ d` equals `1` on all prefixes of length `≤ N₀`. -/
theorem delayUnitMartingale_of_le (N₀ : ℕ) (d : RatMartingale) {w : List Bool}
    (hw : w.length ≤ N₀) : delayUnitMartingale N₀ d w = 1 := by
  simp [delayUnitMartingale, hw]

/-- `delayUnitMartingale N₀ d` is an exact rational martingale whenever `d` is. -/
theorem isMartingale_delayUnitMartingale (N₀ : ℕ) {d : RatMartingale} (hd : IsMartingale d) :
    IsMartingale (delayUnitMartingale N₀ d) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold delayUnitMartingale
    by_cases h1 : w.length ≤ N₀
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : d (w.take N₀) = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact div_nonneg (hd.1 w) (hd.1 (w.take N₀))
  · by_cases hlt : w.length < N₀
    · have h0 : (w ++ [false]).length ≤ N₀ := by simp; omega
      have h1 : (w ++ [true]).length ≤ N₀ := by simp; omega
      rw [delayUnitMartingale_of_le N₀ d (le_of_lt hlt),
        delayUnitMartingale_of_le N₀ d h0, delayUnitMartingale_of_le N₀ d h1]
      ring
    · by_cases heq : w.length = N₀
      · have h0 : ¬ (w ++ [false]).length ≤ N₀ := by simp; omega
        have h1 : ¬ (w ++ [true]).length ≤ N₀ := by simp; omega
        have ht0 : (w ++ [false]).take N₀ = w := by rw [← heq]; simp
        have ht1 : (w ++ [true]).take N₀ = w := by rw [← heq]; simp
        rw [delayUnitMartingale_of_le N₀ d (le_of_eq heq)]
        simp only [delayUnitMartingale, h0, h1, ↓reduceIte, ht0, ht1]
        by_cases hdw : d w = 0
        · simp [hdw]; ring
        · simp only [hdw, ↓reduceIte]
          rw [← add_div, ← hd.2 w]
          field_simp [hdw]
      · have hgt : N₀ < w.length := by omega
        have hw : ¬ w.length ≤ N₀ := by omega
        have h0 : ¬ (w ++ [false]).length ≤ N₀ := by simp; omega
        have h1 : ¬ (w ++ [true]).length ≤ N₀ := by simp; omega
        have ht0 : (w ++ [false]).take N₀ = w.take N₀ := by
          rw [List.take_append_of_le_length (le_of_lt hgt)]
        have ht1 : (w ++ [true]).take N₀ = w.take N₀ := by
          rw [List.take_append_of_le_length (le_of_lt hgt)]
        simp only [delayUnitMartingale, hw, h0, h1, ↓reduceIte, ht0, ht1]
        by_cases hbase : d (w.take N₀) = 0
        · simp [hbase]; ring
        · simp only [hbase, ↓reduceIte]
          rw [← add_div, ← hd.2 w]
          ring

/-- Every martingale satisfies `d (charPrefix L m) ≤ 2 ^ m * d []`. -/
theorem isMartingale_charPrefix_le {d : RatMartingale} (hd : IsMartingale d) (L : Lang) (m : ℕ) :
    d (charPrefix L m) ≤ (2 : ℚ) ^ m * d [] := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [charPrefix_succ, pow_succ']
    have hs := isSuperMartingale_step_le_two_mul hd.isSuperMartingale
      (charPrefix L k) (L (natToWord k))
    linarith

/-- If `d` succeeds on `L`, then `delayUnitMartingale N₀ d` also succeeds on `L`. -/
theorem succeeds_delayUnitMartingale (N₀ : ℕ) {d : RatMartingale} (hd : IsMartingale d)
    {L : Lang} (hS : Succeeds d L) : Succeeds (delayUnitMartingale N₀ d) L := by
  have hpos : 0 < d (charPrefix L N₀) := by
    rcases lt_or_eq_of_le (hd.1 (charPrefix L N₀)) with hp | hz
    · exact hp
    · exfalso
      have hzero : d (charPrefix L N₀) = 0 := hz.symm
      obtain ⟨m', hm'⟩ := hS ((2 : ℚ) ^ (N₀ + 1) * d [] + 1)
      by_cases hm'le : m' ≤ N₀
      · have hlepow := isMartingale_charPrefix_le hd L m'
        have hpowle : (2 : ℚ) ^ m' ≤ (2 : ℚ) ^ (N₀ + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h0 : 0 ≤ d [] := hd.1 []
        nlinarith
      · have hpref' : charPrefix L N₀ ++ (charPrefix L m').drop N₀ = charPrefix L m' := by
          have := charPrefix_take L m' N₀
          rw [Nat.min_eq_left (by omega)] at this
          rw [← this, List.take_append_drop]
        have h0' := isSuperMartingale_zero_absorbing hd.isSuperMartingale hzero
          ((charPrefix L m').drop N₀)
        rw [hpref'] at h0'
        have : 0 ≤ (2 : ℚ) ^ (N₀ + 1) * d [] := mul_nonneg (by positivity) (hd.1 [])
        linarith
  intro B
  set base := d (charPrefix L N₀)
  obtain ⟨m, hm⟩ := hS (max (B * base) ((2 : ℚ) ^ (N₀ + 1) * d [] + 1))
  have hm_gt : N₀ < m := by
    by_contra hle
    push Not at hle
    have hlepow := isMartingale_charPrefix_le hd L m
    have hpowle : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (N₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : 0 ≤ d [] := hd.1 []
    have hm2 : (2 : ℚ) ^ (N₀ + 1) * d [] + 1 ≤ d (charPrefix L m) := le_trans (le_max_right _ _) hm
    nlinarith
  refine ⟨m, ?_⟩
  have hnotle : ¬ (charPrefix L m).length ≤ N₀ := by simp; omega
  have htake : (charPrefix L m).take N₀ = charPrefix L N₀ := by
    rw [charPrefix_take, Nat.min_eq_left (le_of_lt hm_gt)]
  have hne : d (charPrefix L N₀) ≠ 0 := ne_of_gt hpos
  simp only [delayUnitMartingale, hnotle, ↓reduceIte, htake, hne]
  rw [le_div_iff₀ hpos]
  exact le_trans (le_max_left _ _) hm

/-- Exact finite-truncation countable union martingale for a family `ds : ℕ → RatMartingale` with
start thresholds `starts : ℕ → ℕ` satisfying `∀ e, e ≤ starts e` (or strictly monotone growth).
Whenever `e ≥ K(w)` satisfies `w.length < starts e`, the `e`-th delayed martingale is identically
`1` on `w`, `w ++ [false]`, and `w ++ [true]`, so the infinite geometric tail collapses to the exact
rational `2 ^ (-K(w))`. -/
def truncatedUnionMartingale (starts : ℕ → ℕ) (ds : ℕ → RatMartingale) (K : ℕ → ℕ) :
    RatMartingale :=
  fun w =>
    (∑ e ∈ Finset.range (K w.length),
      ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (starts e) (ds e) w) +
    ((1 : ℚ) / 2 ^ (K w.length))

/-- Exact telescoping identity for geometric powers of `1/2`:
`∑_{e < n} 1/2^(e+1) + 1/2^n = 1`. -/
private theorem sum_half_pow_add_tail (n : ℕ) :
    (∑ e ∈ Finset.range n, ((1 : ℚ) / 2 ^ (e + 1))) + (1 : ℚ) / 2 ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (1 : ℚ) / 2 ^ (n + 1) + (1 : ℚ) / 2 ^ (n + 1) = (1 : ℚ) / 2 ^ n := by
      rw [pow_succ]; ring
    rw [hstep, ih]

/-- Tail shift for geometric sums: extending a sum of `1`s from `a` to `b` (`a ≤ b`) leaves
`∑_{e < a} 2^{-(e+1)} f_e + 2^{-a}` invariant when `f_e = 1` for `a ≤ e < b`. -/
private theorem truncatedUnion_shift {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ)
    (hf : ∀ e, a ≤ e → e < b → f e = 1) :
    (∑ e ∈ Finset.range a, ((1 : ℚ) / 2 ^ (e + 1)) * f e) + (1 : ℚ) / 2 ^ a =
    (∑ e ∈ Finset.range b, ((1 : ℚ) / 2 ^ (e + 1)) * f e) + (1 : ℚ) / 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [ih hab' (fun e ha hb => hf e ha (Nat.lt_succ_of_lt hb))]
      rw [Finset.sum_range_succ, hf b hab' (Nat.lt_succ_self b), mul_one, add_assoc]
      have hstep : (1 : ℚ) / 2 ^ (b + 1) + (1 : ℚ) / 2 ^ (b + 1) = (1 : ℚ) / 2 ^ b := by
        rw [pow_succ]; ring
      rw [hstep]

/-- `truncatedUnionMartingale` is an exact rational martingale whenever `K` is monotone and every
index `e ≥ K m` has `m + 1 ≤ starts e`. -/
theorem isMartingale_truncatedUnionMartingale {starts : ℕ → ℕ} {ds : ℕ → RatMartingale}
    {K : ℕ → ℕ} (hds : ∀ e, IsMartingale (ds e))
    (hKmono : ∀ m, K m ≤ K (m + 1))
    (hKcover : ∀ m e, K m ≤ e → m + 1 ≤ starts e) :
    IsMartingale (truncatedUnionMartingale starts ds K) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold truncatedUnionMartingale
    refine add_nonneg (Finset.sum_nonneg fun e _ => ?_) (by positivity)
    exact mul_nonneg (by positivity) ((isMartingale_delayUnitMartingale (starts e) (hds e)).1 w)
  · set m := w.length
    have hlen0 : (w ++ [false]).length = m + 1 := by simp [m]
    have hlen1 : (w ++ [true]).length = m + 1 := by simp [m]
    unfold truncatedUnionMartingale
    rw [hlen0, hlen1]
    have hshift :
        (∑ e ∈ Finset.range (K m),
          ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (starts e) (ds e) w) +
          (1 : ℚ) / 2 ^ (K m) =
        (∑ e ∈ Finset.range (K (m + 1)),
          ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (starts e) (ds e) w) +
          (1 : ℚ) / 2 ^ (K (m + 1)) := by
      refine truncatedUnion_shift (hKmono m) _ fun e he _ => ?_
      exact delayUnitMartingale_of_le (starts e) (ds e) (by have := hKcover m e he; omega)
    rw [hshift]
    have hsum := (isMartingale_finset_sum (Finset.range (K (m + 1)))
      (fun e => (1 : ℚ) / 2 ^ (e + 1))
      (fun e => delayUnitMartingale (starts e) (ds e))
      (fun _ _ => by positivity)
      (fun e _ => isMartingale_delayUnitMartingale (starts e) (hds e))).2 w
    linarith

/-- If `ds e` succeeds on `L` and `K m` eventually exceeds `e`, then
`truncatedUnionMartingale starts ds K` succeeds on `L`. -/
theorem succeeds_truncatedUnionMartingale {starts : ℕ → ℕ} {ds : ℕ → RatMartingale}
    {K : ℕ → ℕ} (hds : ∀ e, IsMartingale (ds e))
    (hKunb : ∀ e, ∃ m₀, ∀ m ≥ m₀, e < K m)
    {e : ℕ} {L : Lang} (hS : Succeeds (ds e) L) :
    Succeeds (truncatedUnionMartingale starts ds K) L := by
  have hdel := succeeds_delayUnitMartingale (starts e) (hds e) hS
  obtain ⟨m₀, hm₀⟩ := hKunb e
  intro B
  obtain ⟨m, hm⟩ := hdel (max (B * (2 : ℚ) ^ (e + 1))
    ((2 : ℚ) ^ (m₀ + 1) * delayUnitMartingale (starts e) (ds e) [] + 1))
  have hm_ge : m₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have hdm := isMartingale_delayUnitMartingale (starts e) (hds e)
    have hlepow := isMartingale_charPrefix_le hdm L m
    have hpowle : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (m₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 := hdm.1 []
    have hm2 : (2 : ℚ) ^ (m₀ + 1) * delayUnitMartingale (starts e) (ds e) [] + 1 ≤
        delayUnitMartingale (starts e) (ds e) (charPrefix L m) := le_trans (le_max_right _ _) hm
    nlinarith
  refine ⟨m, ?_⟩
  unfold truncatedUnionMartingale
  rw [charPrefix_length]
  have hemem : e ∈ Finset.range (K m) := Finset.mem_range.mpr (hm₀ m hm_ge)
  have hterm : ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (starts e) (ds e) (charPrefix L m) ≤
      ∑ i ∈ Finset.range (K m),
        ((1 : ℚ) / 2 ^ (i + 1)) * delayUnitMartingale (starts i) (ds i) (charPrefix L m) := by
    refine Finset.single_le_sum (f := fun i =>
        ((1 : ℚ) / 2 ^ (i + 1)) * delayUnitMartingale (starts i) (ds i) (charPrefix L m))
      (fun i _ => ?_) hemem
    exact mul_nonneg (by positivity)
      ((isMartingale_delayUnitMartingale (starts i) (hds i)).1 (charPrefix L m))
  have htail : (0 : ℚ) ≤ (1 : ℚ) / 2 ^ (K m) := by positivity
  have hm1 : B * (2 : ℚ) ^ (e + 1) ≤ delayUnitMartingale (starts e) (ds e) (charPrefix L m) :=
    le_trans (le_max_left _ _) hm
  have hB : B ≤ ((1 : ℚ) / 2 ^ (e + 1)) *
      delayUnitMartingale (starts e) (ds e) (charPrefix L m) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (e + 1) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    exact hm1
  linarith

/-- **Disjoint-Stage Product Martingale (`stageProductMartingale`):**
Given stage martingales `stageD : ℕ → RatMartingale` with disjoint active intervals
`[lo j, hi j)` (where `hi j ≤ lo (j + 1)`, each `stageD j` equals `1` on prefixes `|w| ≤ lo j`
and is constant after `|w| ≥ hi j`), the finite product over stages with `lo j < |w|` is an exact
rational martingale multiplying all completed stage gains together. -/
def stageProductMartingale (stageD : ℕ → RatMartingale) (K : ℕ → ℕ) : RatMartingale :=
  fun w => ∏ j ∈ Finset.range (K w.length), stageD j w

/-- `stageProductMartingale` is an exact rational martingale when each stage `j` is active only on
`[lo j, hi j)` with `hi j ≤ lo (j + 1)` and `K m` includes all stages with `lo j ≤ m`. -/
theorem isMartingale_stageProductMartingale {lo hi : ℕ → ℕ} {stageD : ℕ → RatMartingale}
    {K : ℕ → ℕ}
    (hd : ∀ j, IsMartingale (stageD j))
    (hdisj : ∀ j, lo j ≤ hi j ∧ hi j ≤ lo (j + 1))
    (hbefore : ∀ j w, w.length ≤ lo j → stageD j w = 1)
    (hafter : ∀ j w b, hi j ≤ w.length → stageD j (w ++ [b]) = stageD j w)
    (hKmono : ∀ m, K m ≤ K (m + 1))
    (hKcover : ∀ m j, K m ≤ j → m + 1 ≤ lo j) :
    IsMartingale (stageProductMartingale stageD K) := by
  have hlo_mono : ∀ {a b}, a ≤ b → lo a ≤ lo b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | @step k _ ih => exact le_trans ih (le_trans (hdisj k).1 (hdisj k).2)
  have hhi_le_lo : ∀ {a b}, a < b → hi a ≤ lo b := by
    intro a b hab
    exact le_trans (hdisj a).2 (hlo_mono hab)
  have hprod_nonneg : ∀ (s : Finset ℕ) (f : ℕ → ℚ), (∀ j ∈ s, 0 ≤ f j) → 0 ≤ ∏ j ∈ s, f j := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact mul_nonneg (hf a (Finset.mem_cons_self a s))
        (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))
  refine ⟨fun w => hprod_nonneg _ _ fun j _ => (hd j).1 w, fun w => ?_⟩
  set m := w.length
  have hlen0 : (w ++ [false]).length = m + 1 := by simp [m]
  have hlen1 : (w ++ [true]).length = m + 1 := by simp [m]
  unfold stageProductMartingale
  rw [hlen0, hlen1]
  -- Pad product at `w` from `K m` to `K (m + 1)` since all new stages are `1` at `w`.
  have hpad : ∏ j ∈ Finset.range (K m), stageD j w =
      ∏ j ∈ Finset.range (K (m + 1)), stageD j w := by
    refine Finset.prod_subset (Finset.range_mono (hKmono m)) fun j _ hj => ?_
    have hge : K m ≤ j := by simpa [Finset.mem_range] using hj
    exact hbefore j w (by have := hKcover m j hge; omega)
  rw [hpad]
  -- Check whether there is a unique active stage `j₀ < K (m + 1)` with `lo j₀ ≤ m < hi j₀`.
  by_cases hact : ∃ j₀ ∈ Finset.range (K (m + 1)), lo j₀ ≤ m ∧ m < hi j₀
  · rcases hact with ⟨j₀, hj₀mem, hlo₀, hhi₀⟩
    have hother : ∀ j ∈ Finset.range (K (m + 1)), j ≠ j₀ →
        ∀ b, stageD j (w ++ [b]) = stageD j w := by
      intro j _ hne b
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hafter j w b (le_trans (hhi_le_lo hlt) hlo₀)
      · have hle : m + 1 ≤ lo j := by
          have := hhi_le_lo hgt; omega
        rw [hbefore j (w ++ [b]) (by simp; omega), hbefore j w (by omega)]
    set rest := ∏ j ∈ (Finset.range (K (m + 1))).erase j₀, stageD j w
    have hprod_w : ∏ j ∈ Finset.range (K (m + 1)), stageD j w = stageD j₀ w * rest := by
      rw [← Finset.mul_prod_erase _ _ hj₀mem]
    have hprod_b : ∀ b, ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [b]) =
        stageD j₀ (w ++ [b]) * rest := by
      intro b
      rw [← Finset.mul_prod_erase _ _ hj₀mem]
      congr 1
      refine Finset.prod_congr rfl fun j hj =>
        hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) b
    rw [hprod_w, hprod_b false, hprod_b true, ← add_mul, ← (hd j₀).2 w]
    ring
  · push Not at hact
    have hall : ∀ j ∈ Finset.range (K (m + 1)), ∀ b, stageD j (w ++ [b]) = stageD j w := by
      intro j hj b
      by_cases hle : lo j ≤ m
      · exact hafter j w b (hact j hj hle)
      · rw [hbefore j (w ++ [b]) (by simp; omega), hbefore j w (by omega)]
    have h0 : ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [false]) =
        ∏ j ∈ Finset.range (K (m + 1)), stageD j w :=
      Finset.prod_congr rfl fun j hj => hall j hj false
    have h1 : ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [true]) =
        ∏ j ∈ Finset.range (K (m + 1)), stageD j w :=
      Finset.prod_congr rfl fun j hj => hall j hj true
    rw [h0, h1]
    ring

/-! ## Section 3: Concrete Bit-Charged Clocked `WordProg` / `OracleProg` and `PureExpr` Calculus -/

/-- First-order runtime value domain for concrete clocked programs `WordProg`. -/
inductive Val : Type
  | bool (b : Bool)
  | nat (n : ℕ)
  | word (w : Word)
  | rat (q : ℚ)
  | pair (a b : Val)
  | list (xs : List Val)

/-- Exact bit-length measure of a `Val`, ensuring every step charges proportional to output size. -/
def valSize : Val → ℕ
  | .bool _ => 1
  | .nat n => Nat.log 2 n + 1
  | .word w => w.length + 1
  | .rat q => Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2
  | .pair a b => valSize a + valSize b + 1
  | .list xs => xs.foldl (fun acc v => acc + valSize v + 1) 1

/-- Unfolding lemma for `valSize` on booleans. -/
theorem valSize_bool (b : Bool) : valSize (.bool b) = 1 := by simp [valSize]

/-- Unfolding lemma for `valSize` on pairs without unfolding subterms. -/
theorem valSize_pair (a b : Val) : valSize (.pair a b) = valSize a + valSize b + 1 := by
  conv_lhs => unfold valSize

/-- Every value has strictly positive bit-size `1 ≤ valSize v`. -/
theorem valSize_pos (v : Val) : 1 ≤ valSize v := by
  cases v with
  | bool _ | nat _ | word _ | rat _ | pair _ _ => simp [valSize]
  | list xs =>
    simp only [valSize]
    suffices h : ∀ (acc : ℕ) (ys : List Val), acc ≤ ys.foldl (fun a v => a + valSize v + 1) acc from
      h 1 xs
    intro acc ys
    induction ys generalizing acc with
    | nil => exact le_refl _
    | cons y ys ih =>
      simp only [List.foldl_cons]
      exact le_trans (by omega) (ih _)

/-- Unary primitive operations in `WordProg`. -/
inductive UnaryOp : Type
  | boolNot | natSucc | natPred | natIsZero | natLog2 | natPow2
  | wordToNat | natToWord | wordLen | wordHead | wordTail | fst | snd
  | listLen | listHead | listTail | ratOfNat | ratIsZero | ratHalfPow
  deriving DecidableEq

/-- Binary primitive operations in `WordProg`. -/
inductive BinOp : Type
  | boolAnd | boolOr | boolEq | natAdd | natSub | natMul | natDiv | natMod
  | natLt | natLe | natEq | wordCons | wordAppend | wordTake | wordDrop | wordGet
  | wordEq | mkPair | listCons | listAppend | listGet | ratAdd | ratSub | ratMul
  | ratDiv | ratLe
  deriving DecidableEq

/-- Concrete countable first-order AST for clocked word and oracle programs. -/
inductive WordProg : Type
  | var (idx : ℕ)
  | constNat (n : ℕ)
  | constBool (b : Bool)
  | nilWord
  | nilList
  | unop (op : UnaryOp) (a : WordProg)
  | binop (op : BinOp) (a b : WordProg)
  | ite (c t e : WordProg)
  | letIn (bound body : WordProg)
  | foldNat (count init body : WordProg)
  | query (arg : WordProg)
  | simProg (code fuelArg input : WordProg)
  deriving DecidableEq

/-- Syntactic predicate asserting that a `WordProg` makes no oracle queries. -/
def WordProg.IsOracleFree : WordProg → Prop
  | .var _ | .constNat _ | .constBool _ | .nilWord | .nilList => True
  | .unop _ a => a.IsOracleFree
  | .binop _ a b => a.IsOracleFree ∧ b.IsOracleFree
  | .ite c t e => c.IsOracleFree ∧ t.IsOracleFree ∧ e.IsOracleFree
  | .letIn b body => b.IsOracleFree ∧ body.IsOracleFree
  | .foldNat n init body => n.IsOracleFree ∧ init.IsOracleFree ∧ body.IsOracleFree
  | .query _ => False
  | .simProg c f x => c.IsOracleFree ∧ f.IsOracleFree ∧ x.IsOracleFree

/-- Encode `UnaryOp` as a natural number `< 19`. -/
def encodeUnaryOp : UnaryOp → ℕ
  | .boolNot => 0 | .natSucc => 1 | .natPred => 2 | .natIsZero => 3
  | .natLog2 => 4 | .natPow2 => 5 | .wordToNat => 6 | .natToWord => 7
  | .wordLen => 8 | .wordHead => 9 | .wordTail => 10 | .fst => 11
  | .snd => 12 | .listLen => 13 | .listHead => 14 | .listTail => 15
  | .ratOfNat => 16 | .ratIsZero => 17 | .ratHalfPow => 18

/-- Decode a natural number into `UnaryOp`. -/
def decodeUnaryOp : ℕ → UnaryOp
  | 0 => .boolNot | 1 => .natSucc | 2 => .natPred | 3 => .natIsZero
  | 4 => .natLog2 | 5 => .natPow2 | 6 => .wordToNat | 7 => .natToWord
  | 8 => .wordLen | 9 => .wordHead | 10 => .wordTail | 11 => .fst
  | 12 => .snd | 13 => .listLen | 14 => .listHead | 15 => .listTail
  | 16 => .ratOfNat | 17 => .ratIsZero | _ => .ratHalfPow

/-- Round-trip law for `UnaryOp` coding. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op <;> rfl

/-- Encode `BinOp` as a natural number `< 26`. -/
def encodeBinOp : BinOp → ℕ
  | .boolAnd => 0 | .boolOr => 1 | .boolEq => 2 | .natAdd => 3
  | .natSub => 4 | .natMul => 5 | .natDiv => 6 | .natMod => 7
  | .natLt => 8 | .natLe => 9 | .natEq => 10 | .wordCons => 11
  | .wordAppend => 12 | .wordTake => 13 | .wordDrop => 14 | .wordGet => 15
  | .wordEq => 16 | .mkPair => 17 | .listCons => 18 | .listAppend => 19
  | .listGet => 20 | .ratAdd => 21 | .ratSub => 22 | .ratMul => 23
  | .ratDiv => 24 | .ratLe => 25

/-- Decode a natural number into `BinOp`. -/
def decodeBinOp : ℕ → BinOp
  | 0 => .boolAnd | 1 => .boolOr | 2 => .boolEq | 3 => .natAdd
  | 4 => .natSub | 5 => .natMul | 6 => .natDiv | 7 => .natMod
  | 8 => .natLt | 9 => .natLe | 10 => .natEq | 11 => .wordCons
  | 12 => .wordAppend | 13 => .wordTake | 14 => .wordDrop | 15 => .wordGet
  | 16 => .wordEq | 17 => .mkPair | 18 => .listCons | 19 => .listAppend
  | 20 => .listGet | 21 => .ratAdd | 22 => .ratSub | 23 => .ratMul
  | 24 => .ratDiv | _ => .ratLe

/-- Round-trip law for `BinOp` coding. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Gödel numbering `encodeWordProg : WordProg → ℕ` using `Nat.pair`. -/
def encodeWordProg : WordProg → ℕ
  | .var i => 12 * i
  | .constNat n => 12 * n + 1
  | .constBool b => 12 * (if b then 1 else 0) + 2
  | .nilWord => 3
  | .nilList => 4
  | .unop op a => 12 * Nat.pair (encodeUnaryOp op) (encodeWordProg a) + 5
  | .binop op a b =>
    12 * Nat.pair (encodeBinOp op) (Nat.pair (encodeWordProg a) (encodeWordProg b)) + 6
  | .ite c t e =>
    12 * Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e)) + 7
  | .letIn b body => 12 * Nat.pair (encodeWordProg b) (encodeWordProg body) + 8
  | .foldNat n init body =>
    12 * Nat.pair (encodeWordProg n) (Nat.pair (encodeWordProg init) (encodeWordProg body)) + 9
  | .query a => 12 * encodeWordProg a + 10
  | .simProg c f x =>
    12 * Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg f) (encodeWordProg x)) + 11

private theorem unpair1_div12_lt {code : ℕ} (h : code % 12 ≠ 0) :
    (Nat.unpair (code / 12)).1 < code := by have := Nat.unpair_left_le (code / 12); omega

private theorem unpair2_div12_lt {code : ℕ} (h : code % 12 ≠ 0) :
    (Nat.unpair (code / 12)).2 < code := by have := Nat.unpair_right_le (code / 12); omega

private theorem unpair21_div12_lt {code : ℕ} (h : code % 12 ≠ 0) :
    (Nat.unpair (Nat.unpair (code / 12)).2).1 < code := by
  have := Nat.unpair_left_le (Nat.unpair (code / 12)).2
  have := Nat.unpair_right_le (code / 12); omega

private theorem unpair22_div12_lt {code : ℕ} (h : code % 12 ≠ 0) :
    (Nat.unpair (Nat.unpair (code / 12)).2).2 < code := by
  have := Nat.unpair_right_le (Nat.unpair (code / 12)).2
  have := Nat.unpair_right_le (code / 12); omega

/-- Surjective decoder `decodeWordProg : ℕ → WordProg` inverting `encodeWordProg`. -/
def decodeWordProg (code : ℕ) : WordProg :=
  if h0 : code % 12 = 0 then .var (code / 12)
  else if code % 12 = 1 then .constNat (code / 12)
  else if code % 12 = 2 then .constBool (decide (code / 12 ≠ 0))
  else if code % 12 = 3 then .nilWord
  else if code % 12 = 4 then .nilList
  else if code % 12 = 5 then
    have _ := unpair2_div12_lt h0
    .unop (decodeUnaryOp (Nat.unpair (code / 12)).1) (decodeWordProg (Nat.unpair (code / 12)).2)
  else if code % 12 = 6 then
    have _ := unpair21_div12_lt h0; have _ := unpair22_div12_lt h0
    .binop (decodeBinOp (Nat.unpair (code / 12)).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).2)
  else if code % 12 = 7 then
    have _ := unpair1_div12_lt h0; have _ := unpair21_div12_lt h0; have _ := unpair22_div12_lt h0
    .ite (decodeWordProg (Nat.unpair (code / 12)).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).2)
  else if code % 12 = 8 then
    have _ := unpair1_div12_lt h0; have _ := unpair2_div12_lt h0
    .letIn (decodeWordProg (Nat.unpair (code / 12)).1) (decodeWordProg (Nat.unpair (code / 12)).2)
  else if code % 12 = 9 then
    have _ := unpair1_div12_lt h0; have _ := unpair21_div12_lt h0; have _ := unpair22_div12_lt h0
    .foldNat (decodeWordProg (Nat.unpair (code / 12)).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).2)
  else if code % 12 = 10 then
    have _ : code / 12 < code := by omega
    .query (decodeWordProg (code / 12))
  else
    have _ := unpair1_div12_lt h0; have _ := unpair21_div12_lt h0; have _ := unpair22_div12_lt h0
    .simProg (decodeWordProg (Nat.unpair (code / 12)).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).1)
      (decodeWordProg (Nat.unpair (Nat.unpair (code / 12)).2).2)
termination_by code

private theorem div_mod_12 (a r : ℕ) (hr : r < 12) :
    (12 * a + r) / 12 = a ∧ (12 * a + r) % 12 = r := by omega

/-- Exact round-trip law: `decodeWordProg (encodeWordProg p) = p`. -/
@[simp] theorem decodeWordProg_encodeWordProg (p : WordProg) :
    decodeWordProg (encodeWordProg p) = p := by
  induction p with
  | var i =>
    unfold decodeWordProg encodeWordProg
    simp
  | constNat n =>
    unfold decodeWordProg encodeWordProg
    have ⟨hq, hr⟩ := div_mod_12 n 1 (by omega); simp [hq, hr]
  | constBool b => cases b <;> unfold decodeWordProg encodeWordProg <;> decide
  | nilWord => unfold decodeWordProg encodeWordProg; decide
  | nilList => unfold decodeWordProg encodeWordProg; decide
  | unop op a iha =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12 (Nat.pair (encodeUnaryOp op) (encodeWordProg a)) 5 (by omega)
    simp [hq, hr, iha]
  | binop op a b iha ihb =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12
      (Nat.pair (encodeBinOp op) (Nat.pair (encodeWordProg a) (encodeWordProg b))) 6 (by omega)
    simp [hq, hr, iha, ihb]
  | ite c t e ihc iht ihe =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12
      (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e))) 7 (by omega)
    simp [hq, hr, ihc, iht, ihe]
  | letIn b body ihb ihbody =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12 (Nat.pair (encodeWordProg b) (encodeWordProg body)) 8 (by omega)
    simp [hq, hr, ihb, ihbody]
  | foldNat n init body ihn ihinit ihbody =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12
      (Nat.pair (encodeWordProg n) (Nat.pair (encodeWordProg init) (encodeWordProg body))) 9 (by omega)
    simp [hq, hr, ihn, ihinit, ihbody]
  | query a iha =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12 (encodeWordProg a) 10 (by omega); simp [hq, hr, iha]
  | simProg c f x ihc ihf ihx =>
    conv_lhs => unfold decodeWordProg
    simp only [encodeWordProg]
    have ⟨hq, hr⟩ := div_mod_12
      (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg f) (encodeWordProg x))) 11 (by omega)
    simp [hq, hr, ihc, ihf, ihx]

/-- Evaluate a unary primitive on a `Val`. -/
def evalUnaryOp : UnaryOp → Val → Val
  | .boolNot, .bool b => .bool (!b)
  | .natSucc, .nat n => .nat (n + 1)
  | .natPred, .nat n => .nat (n - 1)
  | .natIsZero, .nat n => .bool (decide (n = 0))
  | .natLog2, .nat n => .nat (Nat.log 2 n)
  | .natPow2, .nat n => .nat (2 ^ n)
  | .wordToNat, .word w => .nat (wordToNat w)
  | .natToWord, .nat n => .word (natToWord n)
  | .wordLen, .word w => .nat w.length
  | .wordHead, .word (b :: _) => .bool b
  | .wordTail, .word (_ :: ws) => .word ws
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | .listLen, .list xs => .nat xs.length
  | .listHead, .list (v :: _) => v
  | .listTail, .list (_ :: xs) => .list xs
  | .ratOfNat, .nat n => .rat (n : ℚ)
  | .ratIsZero, .rat q => .bool (decide (q = 0))
  | .ratHalfPow, .nat n => .rat ((1 : ℚ) / 2 ^ n)
  | _, _ => .nat 0

/-- Evaluate a binary primitive on two `Val`s. -/
def evalBinOp : BinOp → Val → Val → Val
  | .boolAnd, .bool a, .bool b => .bool (a && b)
  | .boolOr, .bool a, .bool b => .bool (a || b)
  | .boolEq, .bool a, .bool b => .bool (a == b)
  | .natAdd, .nat a, .nat b => .nat (a + b)
  | .natSub, .nat a, .nat b => .nat (a - b)
  | .natMul, .nat a, .nat b => .nat (a * b)
  | .natDiv, .nat a, .nat b => .nat (a / b)
  | .natMod, .nat a, .nat b => .nat (a % b)
  | .natLt, .nat a, .nat b => .bool (decide (a < b))
  | .natLe, .nat a, .nat b => .bool (decide (a ≤ b))
  | .natEq, .nat a, .nat b => .bool (decide (a = b))
  | .wordCons, .bool b, .word w => .word (b :: w)
  | .wordAppend, .word u, .word v => .word (u ++ v)
  | .wordTake, .nat n, .word w => .word (w.take n)
  | .wordDrop, .nat n, .word w => .word (w.drop n)
  | .wordGet, .nat i, .word w => .bool (w.getD i false)
  | .wordEq, .word u, .word v => .bool (decide (u = v))
  | .mkPair, a, b => .pair a b
  | .listCons, v, .list xs => .list (v :: xs)
  | .listAppend, .list xs, .list ys => .list (xs ++ ys)
  | .listGet, .nat i, .list xs => xs.getD i (.nat 0)
  | .ratAdd, .rat a, .rat b => .rat (a + b)
  | .ratSub, .rat a, .rat b => .rat (a - b)
  | .ratMul, .rat a, .rat b => .rat (a * b)
  | .ratDiv, .rat a, .rat b => .rat (a / b)
  | .ratLe, .rat a, .rat b => .bool (decide (a ≤ b))
  | _, _, _ => .nat 0

/-- Extract a `Bool` from a `Val` (`false` on non-Boolean values). -/
def Val.toBool : Val → Bool
  | .bool true => true
  | _ => false

/-- Extract a `ℕ` from a `Val` (`0` on non-natural values). -/
def Val.toNat : Val → ℕ
  | .nat n => n
  | _ => 0

/-- Extract a `Word` from a `Val` (`[]` on non-word values). -/
def Val.toWord : Val → Word
  | .word w => w
  | _ => []

/-- Charge `valSize v` from remaining fuel `rem`, failing with `none` if insufficient. -/
def chargeVal (v : Val) (rem : ℕ) : Option {r : Val × ℕ // r.2 ≤ rem} :=
  if h : valSize v ≤ rem then some ⟨(v, rem - valSize v), by omega⟩ else none

mutual
/-- Fuel-threading bit-charged operational semantics of `WordProg` with oracle `H`.
Every step consumes at least `1` unit of fuel, every output value consumes `valSize v`, and
`simProg` consumes the explicitly requested simulation budget `f` from the caller's fuel. -/
def evalProgAux (H : Oracle) : (fuel : ℕ) → List Val → WordProg →
    Option {r : Val × ℕ // r.2 ≤ fuel}
  | 0, _, _ => none
  | fuel + 1, env, p =>
    match p with
    | .var i =>
      let v := env.getD i (.nat 0)
      (chargeVal v fuel).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .constNat n =>
      (chargeVal (.nat n) fuel).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .constBool b =>
      (chargeVal (.bool b) fuel).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .nilWord =>
      (chargeVal (.word []) fuel).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .nilList =>
      (chargeVal (.list []) fuel).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .unop op a =>
      match evalProgAux H fuel env a with
      | none => none
      | some ⟨(va, rem), hrem⟩ =>
        (chargeVal (evalUnaryOp op va) rem).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .binop op a b =>
      match evalProgAux H fuel env a with
      | none => none
      | some ⟨(va, rem1), hrem1⟩ =>
        have _hlt1 : rem1 < fuel + 1 := by omega
        match evalProgAux H rem1 env b with
        | none => none
        | some ⟨(vb, rem2), hrem2⟩ =>
          (chargeVal (evalBinOp op va vb) rem2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .ite c t e =>
      match evalProgAux H fuel env c with
      | none => none
      | some ⟨(vc, rem1), hrem1⟩ =>
        have _hlt1 : rem1 < fuel + 1 := by omega
        let branch := if vc.toBool then t else e
        match evalProgAux H rem1 env branch with
        | none => none
        | some ⟨r, hr⟩ => some ⟨r, by omega⟩
    | .letIn b body =>
      match evalProgAux H fuel env b with
      | none => none
      | some ⟨(vb, rem1), hrem1⟩ =>
        have _hlt1 : rem1 < fuel + 1 := by omega
        match evalProgAux H rem1 (vb :: env) body with
        | none => none
        | some ⟨r, hr⟩ => some ⟨r, by omega⟩
    | .foldNat count init body =>
      match evalProgAux H fuel env count with
      | none => none
      | some ⟨(vc, rem1), hrem1⟩ =>
        have _hlt1 : rem1 < fuel + 1 := by omega
        match evalProgAux H rem1 env init with
        | none => none
        | some ⟨(v0, rem2), hrem2⟩ =>
          have _hlt2 : rem2 < fuel + 1 := by omega
          (evalFoldAux H rem2 env body 0 vc.toNat v0).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .query arg =>
      match evalProgAux H fuel env arg with
      | none => none
      | some ⟨(vq, rem1), hrem1⟩ =>
        (chargeVal (.bool (H vq.toWord)) rem1).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .simProg code fuelArg input =>
      match evalProgAux H fuel env code with
      | none => none
      | some ⟨(vc, rem1), hrem1⟩ =>
        have _hlt1 : rem1 < fuel + 1 := by omega
        match evalProgAux H rem1 env fuelArg with
        | none => none
        | some ⟨(vf, rem2), hrem2⟩ =>
          have _hlt2 : rem2 < fuel + 1 := by omega
          match evalProgAux H rem2 env input with
          | none => none
          | some ⟨(vx, rem3), hrem3⟩ =>
            let e := vc.toNat
            let f := vf.toNat
            if hf : f ≤ rem3 then
              have _hltf : f < fuel + 1 := by omega
              let res :=
                match evalProgAux (fun _ => false) f [vx] (decodeWordProg e) with
                | some ⟨(out, _), _⟩ => Val.pair (.bool true) out
                | none => Val.pair (.bool false) (.nat 0)
              (chargeVal res (rem3 - f)).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
            else none
termination_by fuel _ _ => (fuel, 1)

/-- Bounded loop helper mutually recursive with `evalProgAux`. -/
def evalFoldAux (H : Oracle) : (fuel : ℕ) → List Val → WordProg → ℕ → ℕ → Val →
    Option {r : Val × ℕ // r.2 ≤ fuel}
  | fuel, _, _, _, 0, acc => some ⟨(acc, fuel), le_refl _⟩
  | 0, _, _, _, _ + 1, _ => none
  | fuel + 1, env, body, idx, remIter + 1, acc =>
    match evalProgAux H fuel (.nat idx :: acc :: env) body with
    | none => none
    | some ⟨(acc', rem1), hrem1⟩ =>
      have _hlt1 : rem1 < fuel + 1 := by omega
      (evalFoldAux H rem1 env body (idx + 1) remIter acc').map fun ⟨r, hr⟩ => ⟨r, by omega⟩
termination_by fuel _ _ _ _ _ => (fuel, 0)
end

/-- Top-level evaluator forgetting the fuel-bound subtype proof. -/
def evalProg (H : Oracle) (fuel : ℕ) (env : List Val) (p : WordProg) : Option (Val × ℕ) :=
  (evalProgAux H fuel env p).map Subtype.val

/-- Evaluate an oracle-free `WordProg` on a single input value, returning the output `Val`. -/
def evalPure (fuel : ℕ) (v : Val) (p : WordProg) : Option Val :=
  (evalProg (fun _ => false) fuel [v] p).map Prod.fst

/-- Compositional fuel-bound judgment: `p` evaluates to `v` in `≤ cost` fuel units, leaving at least
`fuel - cost` remaining fuel whenever `cost ≤ fuel`. -/
def RunsIn (H : Oracle) (p : WordProg) (env : List Val) (v : Val) (cost : ℕ) : Prop :=
  ∀ fuel : ℕ, cost ≤ fuel →
    ∃ r : {r : Val × ℕ // r.2 ≤ fuel},
      evalProgAux H fuel env p = some r ∧ r.1.1 = v ∧ fuel - cost ≤ r.1.2

/-- Monotonicity of `RunsIn` in the cost upper bound. -/
theorem runsIn_mono {H : Oracle} {p : WordProg} {env : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂) (h : RunsIn H p env v c₁) : RunsIn H p env v c₂ := by
  intro fuel hf
  obtain ⟨r, hr, hv, hrem⟩ := h fuel (le_trans hle hf)
  exact ⟨r, hr, hv, by omega⟩

/-- Extracting `evalProg` from `RunsIn`. -/
theorem RunsIn.evalProg_eq {H : Oracle} {p : WordProg} {env : List Val} {v : Val} {cost fuel : ℕ}
    (h : RunsIn H p env v cost) (hf : cost ≤ fuel) :
    ∃ rem, evalProg H fuel env p = some (v, rem) ∧ fuel - cost ≤ rem := by
  obtain ⟨⟨⟨v', rem⟩, hle⟩, hr, hv, hrem⟩ := h fuel hf
  subst hv
  exact ⟨rem, by simp [evalProg, hr], hrem⟩

/-- Extracting `evalPure` from `RunsIn`. -/
theorem RunsIn.evalPure_eq {p : WordProg} {x v : Val} {cost fuel : ℕ}
    (h : RunsIn (fun _ => false) p [x] v cost) (hf : cost ≤ fuel) :
    evalPure fuel x p = some v := by
  obtain ⟨rem, hr, _⟩ := h.evalProg_eq hf
  simp [evalPure, hr]

/-- Fuel shift lemma for `chargeVal`. -/
private theorem chargeVal_ok {v : Val} {rem : ℕ} (h : valSize v ≤ rem) :
    chargeVal v rem = some ⟨(v, rem - valSize v), by omega⟩ := by
  simp [chargeVal, h]

/-- `RunsIn` rule for `.var i`. -/
theorem runsIn_var (H : Oracle) (env : List Val) (i : ℕ) :
    RunsIn H (.var i) env (env.getD i (.nat 0)) (valSize (env.getD i (.nat 0)) + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [evalProgAux, chargeVal_ok (by omega : valSize (env.getD i (.nat 0)) ≤ f),
      Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- Specialized `RunsIn` rule for `.var 0` on a non-empty environment. -/
theorem runsIn_var0 (H : Oracle) (v : Val) (env : List Val) :
    RunsIn H (.var 0) (v :: env) v (valSize v + 1) := by
  simpa [List.getD_eq_getElem?_getD] using runsIn_var H (v :: env) 0

/-- Specialized `RunsIn` rule for `.var 1`. -/
theorem runsIn_var1 (H : Oracle) (v₀ v₁ : Val) (env : List Val) :
    RunsIn H (.var 1) (v₀ :: v₁ :: env) v₁ (valSize v₁ + 1) := by
  simpa [List.getD_eq_getElem?_getD] using runsIn_var H (v₀ :: v₁ :: env) 1

/-- Specialized `RunsIn` rule for `.var 2`. -/
theorem runsIn_var2 (H : Oracle) (v₀ v₁ v₂ : Val) (env : List Val) :
    RunsIn H (.var 2) (v₀ :: v₁ :: v₂ :: env) v₂ (valSize v₂ + 1) := by
  simpa [List.getD_eq_getElem?_getD] using runsIn_var H (v₀ :: v₁ :: v₂ :: env) 2

/-- Specialized `RunsIn` rule for `.var 3`. -/
theorem runsIn_var3 (H : Oracle) (v₀ v₁ v₂ v₃ : Val) (env : List Val) :
    RunsIn H (.var 3) (v₀ :: v₁ :: v₂ :: v₃ :: env) v₃ (valSize v₃ + 1) := by
  simpa [List.getD_eq_getElem?_getD] using runsIn_var H (v₀ :: v₁ :: v₂ :: v₃ :: env) 3

/-- `RunsIn` rule for `.constNat n`. -/
theorem runsIn_constNat (H : Oracle) (env : List Val) (n : ℕ) :
    RunsIn H (.constNat n) env (.nat n) (valSize (.nat n) + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    simp only [evalProgAux, chargeVal_ok (by omega : valSize (.nat n) ≤ f), Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.constBool b`. -/
theorem runsIn_constBool (H : Oracle) (env : List Val) (b : Bool) :
    RunsIn H (.constBool b) env (.bool b) 2 := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    have hvs : valSize (.bool b) = 1 := by simp [valSize]
    simp only [evalProgAux, chargeVal_ok (by omega : valSize (.bool b) ≤ f), Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.nilWord`. -/
theorem runsIn_nilWord (H : Oracle) (env : List Val) : RunsIn H .nilWord env (.word []) 2 := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    have hvs : valSize (.word []) = 1 := by simp [valSize]
    simp only [evalProgAux, chargeVal_ok (by omega : valSize (.word []) ≤ f), Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.nilList`. -/
theorem runsIn_nilList (H : Oracle) (env : List Val) : RunsIn H .nilList env (.list []) 2 := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    have hvs : valSize (.list []) = 1 := by simp [valSize]
    simp only [evalProgAux, chargeVal_ok (by omega : valSize (.list []) ≤ f), Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.unop op a`. -/
theorem runsIn_unop {H : Oracle} {env : List Val} {op : UnaryOp} {a : WordProg}
    {va : Val} {ca : ℕ} (ha : RunsIn H a env va ca) :
    RunsIn H (.unop op a) env (evalUnaryOp op va) (ca + valSize (evalUnaryOp op va) + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨va', rem⟩, hle⟩, hr, hva, hrem⟩ := ha f (by omega); dsimp only at hva hrem; subst hva
    simp only [evalProgAux, hr, chargeVal_ok (by omega : valSize (evalUnaryOp op va') ≤ rem),
      Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.binop op a b`. -/
theorem runsIn_binop {H : Oracle} {env : List Val} {op : BinOp} {a b : WordProg}
    {va vb : Val} {ca cb : ℕ} (ha : RunsIn H a env va ca) (hb : RunsIn H b env vb cb) :
    RunsIn H (.binop op a b) env (evalBinOp op va vb)
      (ca + cb + valSize (evalBinOp op va vb) + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨va', rem1⟩, hle1⟩, hr1, hva, hrem1⟩ := ha f (by omega); dsimp only at hva hrem1; subst hva
    obtain ⟨⟨⟨vb', rem2⟩, hle2⟩, hr2, hvb, hrem2⟩ := hb rem1 (by omega); dsimp only at hvb hrem2; subst hvb
    simp only [evalProgAux, hr1, hr2, chargeVal_ok (by omega : valSize (evalBinOp op va' vb') ≤ rem2),
      Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.ite c t e` (true branch). -/
theorem runsIn_ite_true {H : Oracle} {env : List Val} {c t e : WordProg}
    {vt : Val} {cc ct : ℕ} (hc : RunsIn H c env (.bool true) cc) (ht : RunsIn H t env vt ct) :
    RunsIn H (.ite c t e) env vt (cc + ct + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨vc', rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc f (by omega); dsimp only at hvc hrem1; subst hvc
    obtain ⟨⟨⟨vt', rem2⟩, hle2⟩, hr2, hvt, hrem2⟩ := ht rem1 (by omega); dsimp only at hvt hrem2; subst hvt
    simp only [evalProgAux, hr1, Val.toBool, ↓reduceIte, hr2]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.ite c t e` (false branch). -/
theorem runsIn_ite_false {H : Oracle} {env : List Val} {c t e : WordProg}
    {ve : Val} {cc ce : ℕ} (hc : RunsIn H c env (.bool false) cc) (he : RunsIn H e env ve ce) :
    RunsIn H (.ite c t e) env ve (cc + ce + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨vc', rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc f (by omega); dsimp only at hvc hrem1; subst hvc
    obtain ⟨⟨⟨ve', rem2⟩, hle2⟩, hr2, hve, hrem2⟩ := he rem1 (by omega); dsimp only at hve hrem2; subst hve
    simp only [evalProgAux, hr1, Val.toBool, Bool.false_eq_true, ↓reduceIte, hr2]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- Unified `RunsIn` rule for `.ite c t e` over any Boolean condition `b`. -/
theorem runsIn_ite {H : Oracle} {env : List Val} {c t e : WordProg} {b : Bool}
    {vt ve : Val} {cc ct ce : ℕ}
    (hc : RunsIn H c env (.bool b) cc)
    (ht : b = true → RunsIn H t env vt ct)
    (he : b = false → RunsIn H e env ve ce) :
    RunsIn H (.ite c t e) env (if b then vt else ve) (cc + max ct ce + 1) := by
  cases b with
  | true => simpa using runsIn_mono (by omega : cc + ct + 1 ≤ cc + max ct ce + 1) (runsIn_ite_true hc (ht rfl))
  | false => simpa using runsIn_mono (by omega : cc + ce + 1 ≤ cc + max ct ce + 1) (runsIn_ite_false hc (he rfl))

/-- `RunsIn` rule for `.letIn b body`. -/
theorem runsIn_letIn {H : Oracle} {env : List Val} {b body : WordProg}
    {vb v : Val} {cb cbody : ℕ}
    (hb : RunsIn H b env vb cb) (hbody : RunsIn H body (vb :: env) v cbody) :
    RunsIn H (.letIn b body) env v (cb + cbody + 1) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨vb', rem1⟩, hle1⟩, hr1, hvb, hrem1⟩ := hb f (by omega); dsimp only at hvb hrem1; subst hvb
    obtain ⟨⟨⟨v', rem2⟩, hle2⟩, hr2, hv, hrem2⟩ := hbody rem1 (by omega); dsimp only at hv hrem2; subst hv
    simp only [evalProgAux, hr1, hr2]; exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.query arg`. -/
theorem runsIn_query {H : Oracle} {env : List Val} {arg : WordProg} {q : Word} {ca : ℕ}
    (ha : RunsIn H arg env (.word q) ca) : RunsIn H (.query arg) env (.bool (H q)) (ca + 2) := by
  intro fuel hf; cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨vq, rem1⟩, hle1⟩, hr1, hvq, hrem1⟩ := ha f (by omega); dsimp only at hvq hrem1; subst hvq
    have hvs : valSize (.bool (H q)) = 1 := by simp [valSize]
    simp only [evalProgAux, hr1, Val.toWord, chargeVal_ok (by omega : valSize (.bool (H q)) ≤ rem1),
      Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- Invariant-indexed `RunsIn` rule for `.foldNat count init body`: requires `body` to preserve a
trajectory `acc : ℕ → Val` only along the actual loop states `acc i` (`i < k`). -/
theorem runsIn_foldNat_inv {H : Oracle} {env : List Val} {count init body : WordProg}
    {k : ℕ} {cc ci stepCost : ℕ} (acc : ℕ → Val)
    (hc : RunsIn H count env (.nat k) cc)
    (hi : RunsIn H init env (acc 0) ci)
    (hstep : ∀ i < k, RunsIn H body (.nat i :: acc i :: env) (acc (i + 1)) stepCost) :
    RunsIn H (.foldNat count init body) env (acc k) (cc + ci + k * (stepCost + 1) + 1) := by
  have hfold : ∀ (remIter idx fuel : ℕ), idx + remIter = k →
      remIter * (stepCost + 1) ≤ fuel →
      ∃ r : {r : Val × ℕ // r.2 ≤ fuel},
        evalFoldAux H fuel env body idx remIter (acc idx) = some r ∧
        r.1.1 = acc k ∧ fuel - remIter * (stepCost + 1) ≤ r.1.2 := by
    intro remIter
    induction remIter with
    | zero =>
      intro idx fuel hsum _
      have hidx : idx = k := by omega
      rw [hidx]
      exact ⟨⟨(acc k, fuel), le_refl _⟩, by simp [evalFoldAux], rfl, by simp⟩
    | succ r ih =>
      intro idx fuel hsum hf
      cases fuel with
      | zero =>
        have hpos : 0 < (r + 1) * (stepCost + 1) := Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos _)
        omega
      | succ f =>
        have hm : (r + 1) * (stepCost + 1) = r * (stepCost + 1) + stepCost + 1 := by ring
        obtain ⟨⟨⟨acc', rem1⟩, hle1⟩, hr1, hacc', hrem1⟩ := hstep idx (by omega) f (by omega)
        dsimp only at hacc' hrem1 hle1; subst hacc'
        obtain ⟨⟨⟨out, rem2⟩, hle2⟩, hr2, hout, hrem2⟩ := ih (idx + 1) rem1 (by omega) (by omega)
        dsimp only at hout hrem2 hle2
        refine ⟨⟨(out, rem2), by omega⟩, ?_, hout, by dsimp only; omega⟩
        rw [evalFoldAux, hr1]; dsimp only; rw [hr2]; rfl
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨⟨vc, rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc f (by omega)
    dsimp only at hvc hrem1 hle1; subst hvc
    obtain ⟨⟨⟨vi, rem2⟩, hle2⟩, hr2, hvi, hrem2⟩ := hi rem1 (by omega)
    dsimp only at hvi hrem2 hle2; subst hvi
    obtain ⟨⟨⟨out, rem3⟩, hle3⟩, hr3, hout, hrem3⟩ := hfold k 0 rem2 (by omega) (by omega)
    dsimp only at hout hrem3 hle3
    refine ⟨⟨(out, rem3), by omega⟩, ?_, hout, by dsimp only; omega⟩
    rw [evalProgAux, hr1]; dsimp only; rw [hr2]; dsimp only [Val.toNat]; rw [hr3]; rfl

/-- `RunsIn` rule for `.foldNat count init body`. -/
theorem runsIn_foldNat {H : Oracle} {env : List Val} {count init body : WordProg}
    {k : ℕ} {v0 : Val} {cc ci stepCost : ℕ} (step : ℕ → Val → Val)
    (hc : RunsIn H count env (.nat k) cc)
    (hi : RunsIn H init env v0 ci)
    (hstep : ∀ i < k, ∀ acc, RunsIn H body (.nat i :: acc :: env) (step i acc) stepCost) :
    RunsIn H (.foldNat count init body) env
      ((List.range k).foldl (fun a j => step j a) v0)
      (cc + ci + k * (stepCost + 1) + 1) :=
  runsIn_foldNat_inv (fun i => (List.range i).foldl (fun a j => step j a) v0) hc hi fun i hi' => by
    simpa [List.range_succ, List.foldl_append] using hstep i hi' _

/-- `RunsIn` rule for `.simProg` when the simulated oracle-free program halts within budget `f`. -/
theorem runsIn_simProg_some {H : Oracle} {env : List Val} {code fuelArg input : WordProg}
    {e f : ℕ} {vx out : Val} {cc cf cx : ℕ}
    (hc : RunsIn H code env (.nat e) cc)
    (hf : RunsIn H fuelArg env (.nat f) cf)
    (hx : RunsIn H input env vx cx)
    (hsim : ∃ r, evalProgAux (fun _ => false) f [vx] (decodeWordProg e) = some r ∧ r.1.1 = out) :
    RunsIn H (.simProg code fuelArg input) env (.pair (.bool true) out)
      (cc + cf + cx + f + valSize (.pair (.bool true) out) + 1) := by
  intro fuel hfuel
  cases fuel with
  | zero => omega
  | succ fl =>
    obtain ⟨⟨⟨vc, rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc fl (by omega)
    dsimp only at hvc hrem1 hle1; subst hvc
    obtain ⟨⟨⟨vf, rem2⟩, hle2⟩, hr2, hvf, hrem2⟩ := hf rem1 (by omega)
    dsimp only at hvf hrem2 hle2; subst hvf
    obtain ⟨⟨⟨vx', rem3⟩, hle3⟩, hr3, hvx, hrem3⟩ := hx rem2 (by omega)
    dsimp only at hvx hrem3 hle3; subst hvx
    rcases hsim with ⟨⟨⟨out', rsim⟩, hsimle⟩, hsim_eq, hout⟩
    dsimp only at hout; subst hout
    have hfre : f ≤ rem3 := by omega
    have hch : valSize (.pair (.bool true) out') ≤ rem3 - f := by omega
    simp only [evalProgAux, hr1, hr2, hr3, Val.toNat, hfre, ↓reduceDIte, hsim_eq,
      chargeVal_ok hch, Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- `RunsIn` rule for `.simProg` regardless of whether the simulated program halts or times out. -/
theorem runsIn_simProg_any {H : Oracle} {env : List Val} {code fuelArg input : WordProg}
    {e f : ℕ} {vx : Val} {cc cf cx : ℕ}
    (hc : RunsIn H code env (.nat e) cc)
    (hf : RunsIn H fuelArg env (.nat f) cf)
    (hx : RunsIn H input env vx cx) :
    let res :=
      match evalProgAux (fun _ => false) f [vx] (decodeWordProg e) with
      | some ⟨(out, _), _⟩ => Val.pair (.bool true) out
      | none => Val.pair (.bool false) (.nat 0)
    RunsIn H (.simProg code fuelArg input) env res
      (cc + cf + cx + f + valSize res + 1) := by
  intro res fuel hfuel
  cases fuel with
  | zero => omega
  | succ fl =>
    obtain ⟨⟨⟨vc, rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc fl (by omega)
    dsimp only at hvc hrem1 hle1; subst hvc
    obtain ⟨⟨⟨vf, rem2⟩, hle2⟩, hr2, hvf, hrem2⟩ := hf rem1 (by omega)
    dsimp only at hvf hrem2 hle2; subst hvf
    obtain ⟨⟨⟨vx', rem3⟩, hle3⟩, hr3, hvx, hrem3⟩ := hx rem2 (by omega)
    dsimp only at hvx hrem3 hle3; subst hvx
    have hfre : f ≤ rem3 := by omega
    have hch : valSize res ≤ rem3 - f := by omega
    simp only [evalProgAux, hr1, hr2, hr3, Val.toNat, hfre, ↓reduceDIte]
    have hch' :
        chargeVal (match evalProgAux (fun _ => false) f [vx'] (decodeWordProg e) with
          | some ⟨(out, _), _⟩ => Val.pair (.bool true) out
          | none => Val.pair (.bool false) (.nat 0)) (rem3 - f) =
        some ⟨(res, rem3 - f - valSize res), by omega⟩ := chargeVal_ok hch
    rw [hch']
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- Oracle-free `WordProg`s evaluate identically under every oracle `H`. -/
theorem evalProgAux_oracleFree_indep (H₁ H₂ : Oracle) :
    ∀ (fuel : ℕ) (env : List Val) (p : WordProg),
      p.IsOracleFree → evalProgAux H₁ fuel env p = evalProgAux H₂ fuel env p := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro env p hof
    cases fuel with
    | zero => simp [evalProgAux]
    | succ f =>
      cases p with
      | var _ | constNat _ | constBool _ | nilWord | nilList => simp [evalProgAux]
      | query _ => cases hof
      | unop op a => simp only [evalProgAux, ih f (by omega) env a hof]
      | binop op a b =>
        simp only [evalProgAux, ih f (by omega) env a hof.1]
        cases evalProgAux H₂ f env a with
        | none => rfl
        | some r1 => rcases r1 with ⟨⟨_, rem1⟩, hle1⟩; dsimp only at hle1
                     simp only [ih rem1 (by omega) env b hof.2]
      | ite c t e =>
        simp only [evalProgAux, ih f (by omega) env c hof.1]
        cases evalProgAux H₂ f env c with
        | none => rfl
        | some r1 =>
          rcases r1 with ⟨⟨vc, rem1⟩, hle1⟩; dsimp only at hle1
          cases htb : vc.toBool with
          | true => simp only [htb, ↓reduceIte, ih rem1 (by omega) env t hof.2.1]
          | false => simp only [htb, Bool.false_eq_true, ↓reduceIte, ih rem1 (by omega) env e hof.2.2]
      | letIn b body =>
        simp only [evalProgAux, ih f (by omega) env b hof.1]
        cases evalProgAux H₂ f env b with
        | none => rfl
        | some r1 => rcases r1 with ⟨⟨vb, rem1⟩, hle1⟩; dsimp only at hle1
                     simp only [ih rem1 (by omega) (vb :: env) body hof.2]
      | foldNat count init body =>
        simp only [evalProgAux, ih f (by omega) env count hof.1]
        cases evalProgAux H₂ f env count with
        | none => rfl
        | some r1 =>
          rcases r1 with ⟨⟨vc, rem1⟩, hle1⟩; dsimp only at hle1
          simp only [ih rem1 (by omega) env init hof.2.1]
          cases evalProgAux H₂ rem1 env init with
          | none => rfl
          | some r2 =>
            rcases r2 with ⟨⟨v0, rem2⟩, hle2⟩; dsimp only at hle2
            have hfold : ∀ (remIter idx : ℕ) (acc : Val) (fl : ℕ), fl < f + 1 →
                evalFoldAux H₁ fl env body idx remIter acc =
                evalFoldAux H₂ fl env body idx remIter acc := by
              intro remIter; induction remIter with
              | zero => intros; simp [evalFoldAux]
              | succ r ihr =>
                intro idx acc fl hfl; cases fl with
                | zero => simp [evalFoldAux]
                | succ fl' =>
                  simp only [evalFoldAux, ih fl' (by omega) (.nat idx :: acc :: env) body hof.2.2]
                  cases evalProgAux H₂ fl' (.nat idx :: acc :: env) body with
                  | none => rfl
                  | some r3 => rcases r3 with ⟨⟨acc', rem3⟩, hle3⟩; dsimp only at hle3
                               simp only [ihr (idx + 1) acc' rem3 (by omega)]
            simp only [hfold vc.toNat 0 v0 rem2 (by omega)]
      | simProg c fl x =>
        simp only [evalProgAux, ih f (by omega) env c hof.1]
        cases evalProgAux H₂ f env c with
        | none => rfl
        | some r1 =>
          rcases r1 with ⟨⟨_, rem1⟩, hle1⟩; dsimp only at hle1
          simp only [ih rem1 (by omega) env fl hof.2.1]
          cases evalProgAux H₂ rem1 env fl with
          | none => rfl
          | some r2 => rcases r2 with ⟨⟨_, rem2⟩, hle2⟩; dsimp only at hle2
                       simp only [ih rem2 (by omega) env x hof.2.2]

/-- Oracle-free `RunsIn` transfers across any two oracles. -/
theorem runsIn_oracleFree_indep {H₁ H₂ : Oracle} {p : WordProg} {env : List Val}
    {v : Val} {cost : ℕ} (hof : p.IsOracleFree) (h : RunsIn H₁ p env v cost) :
    RunsIn H₂ p env v cost := by
  intro fuel hf
  rw [← evalProgAux_oracleFree_indep H₁ H₂ fuel env p hof]
  exact h fuel hf

/-- Helper: `chargeVal v rem = some r` implies `valSize r.1.1 ≤ rem`. -/
private theorem chargeVal_valSize_le {v : Val} {rem : ℕ} {r : {r : Val × ℕ // r.2 ≤ rem}}
    (h : chargeVal v rem = some r) : valSize r.1.1 ≤ rem := by
  unfold chargeVal at h
  split at h
  · rename_i hle
    cases h; exact hle
  · cases h

/-- Helper: mapped `chargeVal` still obeys `valSize ≤ bound`. -/
private theorem chargeVal_map_valSize_le {v : Val} {rem bound : ℕ}
    {r : {r : Val × ℕ // r.2 ≤ bound}} {g : {r : Val × ℕ // r.2 ≤ rem} → {r : Val × ℕ // r.2 ≤ bound}}
    (h : (chargeVal v rem).map g = some r) (hg : ∀ x, (g x).1 = x.1) (hle : rem ≤ bound) :
    valSize r.1.1 ≤ bound := by
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨r0, hr0, rfl⟩
  rw [hg r0]
  exact le_trans (chargeVal_valSize_le hr0) hle

/-- Every halted evaluation of `evalProgAux` produces a value whose bit-size is bounded by its
fuel budget (`valSize r.1.1 ≤ fuel`). -/
theorem evalProgAux_valSize_le (H : Oracle) :
    ∀ (fuel : ℕ) (env : List Val) (p : WordProg) (r : {r : Val × ℕ // r.2 ≤ fuel}),
      evalProgAux H fuel env p = some r → valSize r.1.1 ≤ fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro env p r hr
    cases fuel with
    | zero => simp [evalProgAux] at hr
    | succ f =>
      cases p with
      | var _ | constNat _ | constBool _ | nilWord | nilList =>
        simp only [evalProgAux] at hr
        exact chargeVal_map_valSize_le hr (fun _ => rfl) (Nat.le_succ f)
      | unop op a =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env a with
        | none => simp [h1] at hr
        | some r1 => rcases r1 with ⟨⟨va, rem⟩, hle⟩; simp only [h1] at hr
                     exact chargeVal_map_valSize_le hr (fun _ => rfl) (by dsimp only at hle; omega)
      | binop op a b =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env a with
        | none => simp [h1] at hr
        | some r1 =>
          rcases r1 with ⟨⟨va, rem1⟩, hle1⟩; simp only [h1] at hr
          cases h2 : evalProgAux H rem1 env b with
          | none => simp [h2] at hr
          | some r2 => rcases r2 with ⟨⟨vb, rem2⟩, hle2⟩; simp only [h2] at hr
                       exact chargeVal_map_valSize_le hr (fun _ => rfl) (by dsimp only at hle1 hle2; omega)
      | ite c t e =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env c with
        | none => simp [h1] at hr
        | some r1 =>
          rcases r1 with ⟨⟨vc, rem1⟩, hle1⟩; simp only [h1] at hr
          cases h2 : evalProgAux H rem1 env (if vc.toBool then t else e) with
          | none => simp [h2] at hr
          | some r2 => simp only [h2, Option.some.injEq] at hr; subst hr
                       have := ih rem1 (by dsimp only at hle1; omega) env _ r2 h2
                       dsimp only at hle1 ⊢; omega
      | letIn b body =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env b with
        | none => simp [h1] at hr
        | some r1 =>
          rcases r1 with ⟨⟨vb, rem1⟩, hle1⟩; simp only [h1] at hr
          cases h2 : evalProgAux H rem1 (vb :: env) body with
          | none => simp [h2] at hr
          | some r2 => simp only [h2, Option.some.injEq] at hr; subst hr
                       have := ih rem1 (by dsimp only at hle1; omega) (vb :: env) body r2 h2
                       dsimp only at hle1 ⊢; omega
      | foldNat count init body =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env count with
        | none => simp [h1] at hr
        | some r1 =>
          rcases r1 with ⟨⟨vc, rem1⟩, hle1⟩; simp only [h1] at hr
          cases h2 : evalProgAux H rem1 env init with
          | none => simp [h2] at hr
          | some r2 =>
            rcases r2 with ⟨⟨v0, rem2⟩, hle2⟩; simp only [h2, Option.map_eq_some_iff] at hr
            rcases hr with ⟨r3, hr3, rfl⟩
            have hv0 : valSize v0 ≤ f + 1 := by
              have := ih rem1 (by dsimp only at hle1; omega) env init ⟨(v0, rem2), hle2⟩ h2
              dsimp only at hle1 this; omega
            have hfold : ∀ (remIter idx fl : ℕ) (acc : Val) (rout : {r : Val × ℕ // r.2 ≤ fl}),
                fl < f + 1 → valSize acc ≤ f + 1 →
                evalFoldAux H fl env body idx remIter acc = some rout → valSize rout.1.1 ≤ f + 1 := by
              intro remIter; induction remIter with
              | zero =>
                intro _ _ _ _ _ hacc hres
                simp only [evalFoldAux, Option.some.injEq] at hres; subst hres; exact hacc
              | succ m ihm =>
                intro idx fl acc rout hfl _ hres
                cases fl with
                | zero => simp [evalFoldAux] at hres
                | succ fl' =>
                  simp only [evalFoldAux] at hres
                  cases hb : evalProgAux H fl' (.nat idx :: acc :: env) body with
                  | none => simp [hb] at hres
                  | some rb =>
                    rcases rb with ⟨⟨acc', remb⟩, hleb⟩; simp only [hb, Option.map_eq_some_iff] at hres
                    rcases hres with ⟨r4, hr4, rfl⟩
                    have hacc' : valSize acc' ≤ f + 1 := by
                      have := ih fl' (by omega) (.nat idx :: acc :: env) body ⟨(acc', remb), hleb⟩ hb
                      dsimp only at this; omega
                    exact ihm (idx + 1) remb acc' r4 (by dsimp only at hleb; omega) hacc' hr4
            exact hfold vc.toNat 0 rem2 v0 r3 (by dsimp only at hle1 hle2; omega) hv0 hr3
      | query arg =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env arg with
        | none => simp [h1] at hr
        | some r1 => rcases r1 with ⟨⟨vq, rem1⟩, hle1⟩; simp only [h1] at hr
                     exact chargeVal_map_valSize_le hr (fun _ => rfl) (by dsimp only at hle1; omega)
      | simProg c flArg x =>
        simp only [evalProgAux] at hr
        cases h1 : evalProgAux H f env c with
        | none => simp [h1] at hr
        | some r1 =>
          rcases r1 with ⟨⟨vc, rem1⟩, hle1⟩; simp only [h1] at hr
          cases h2 : evalProgAux H rem1 env flArg with
          | none => simp [h2] at hr
          | some r2 =>
            rcases r2 with ⟨⟨vf, rem2⟩, hle2⟩; simp only [h2] at hr
            cases h3 : evalProgAux H rem2 env x with
            | none => simp [h3] at hr
            | some r3 =>
              rcases r3 with ⟨⟨vx, rem3⟩, hle3⟩; simp only [h3] at hr
              split at hr
              · exact chargeVal_map_valSize_le hr (fun _ => rfl) (by dsimp only at hle1 hle2 hle3; omega)
              · cases hr

/-- Output bit-size consequence of `RunsIn`: `valSize v ≤ cost`. -/
theorem RunsIn.valSize_le {H : Oracle} {p : WordProg} {env : List Val} {v : Val} {cost : ℕ}
    (h : RunsIn H p env v cost) : valSize v ≤ cost := by
  obtain ⟨r, hr, hv, _⟩ := h cost (le_refl cost)
  have := evalProgAux_valSize_le H cost env p r hr
  rwa [hv] at this

/-! ### Bit-Size Bounds for Rational and Natural Arithmetic -/

/-- `Nat.log 2` bound for sums: `Nat.log 2 (a + b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem log2_add_le (a b : ℕ) : Nat.log 2 (a + b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases hab : a + b = 0
  · simp [hab]
  · refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hab ?_)
    have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
    have h1 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (Nat.log 2 a + Nat.log 2 b + 1 + 1) =
        2 * 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) := by ring
    omega

/-- `Nat.log 2` bound for products: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem log2_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases hab : a * b = 0
  · simp [hab]
  · refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hab ?_)
    have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
    have hmul : a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
      Nat.mul_lt_mul'' ha hb
    rw [← pow_add] at hmul
    have heq : Nat.log 2 a + 1 + (Nat.log 2 b + 1) = Nat.log 2 a + Nat.log 2 b + 1 + 1 := by omega
    rw [heq] at hmul
    exact hmul

/-- Maximum binary log of numerator magnitude and denominator of a rational number. -/
def ratMaxLog (q : ℚ) : ℕ :=
  max (Nat.log 2 q.num.natAbs) (Nat.log 2 q.den)

/-- `valSize (.rat q)` is bounded by `2 * ratMaxLog q + 2`. -/
theorem valSize_rat_le_ratMaxLog (q : ℚ) :
    valSize (.rat q) ≤ 2 * ratMaxLog q + 2 := by
  simp only [valSize, ratMaxLog]
  have h1 := le_max_left (Nat.log 2 q.num.natAbs) (Nat.log 2 q.den)
  have h2 := le_max_right (Nat.log 2 q.num.natAbs) (Nat.log 2 q.den)
  omega

/-- `ratMaxLog q` is bounded by `valSize (.rat q)`. -/
theorem ratMaxLog_le_valSize_rat (q : ℚ) :
    ratMaxLog q ≤ valSize (.rat q) := by
  simp only [valSize, ratMaxLog]
  omega

/-- Strictly additive bound on `ratMaxLog` under rational addition (avoiding exponential blowup
across iterated sums): `ratMaxLog (q₁ + q₂) ≤ ratMaxLog q₁ + ratMaxLog q₂ + 2`. -/
theorem ratMaxLog_add_le (q₁ q₂ : ℚ) :
    ratMaxLog (q₁ + q₂) ≤ ratMaxLog q₁ + ratMaxLog q₂ + 2 := by
  have hden_le : (q₁ + q₂).den ≤ q₁.den * q₂.den :=
    Nat.le_of_dvd (Nat.mul_pos q₁.den_pos q₂.den_pos) (Rat.add_den_dvd q₁ q₂)
  have hnum_le : (q₁ + q₂).num.natAbs ≤ q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by
    have hmul : (q₁ + q₂).num * (q₁.den * q₂.den : ℤ) =
        (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
      have h1 : (q₁ : ℚ) = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
      have h2 : (q₂ : ℚ) = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
      have h3 : (q₁ + q₂ : ℚ) = ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) :=
        (Rat.num_div_den (q₁ + q₂)).symm
      have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
      have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
      have hd3 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
      have hq : ((q₁ + q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
          ((q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)) * ((q₁ + q₂).den : ℚ) := by
        have hadd : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
            (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
          rw [← h3, ← h1, ← h2]
        field_simp [hd1, hd2, hd3] at hadd ⊢
        linarith
      exact_mod_cast hq
    have habs : (q₁ + q₂).num.natAbs * (q₁.den * q₂.den) =
        (q₁.num * q₂.den + q₂.num * q₁.den).natAbs * (q₁ + q₂).den := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    have htri : (q₁.num * q₂.den + q₂.num * q₁.den).natAbs ≤
        q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by
      calc (q₁.num * q₂.den + q₂.num * q₁.den).natAbs
          ≤ (q₁.num * q₂.den).natAbs + (q₂.num * q₁.den).natAbs := Int.natAbs_add_le _ _
        _ = q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by simp [Int.natAbs_mul]
    have hpos : 0 < q₁.den * q₂.den := Nat.mul_pos q₁.den_pos q₂.den_pos
    have hmul_le : (q₁ + q₂).num.natAbs * (q₁.den * q₂.den) ≤
        (q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den) * (q₁.den * q₂.den) := by
      calc (q₁ + q₂).num.natAbs * (q₁.den * q₂.den)
          = (q₁.num * q₂.den + q₂.num * q₁.den).natAbs * (q₁ + q₂).den := habs
        _ ≤ (q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den) * (q₁.den * q₂.den) :=
            Nat.mul_le_mul htri hden_le
    exact Nat.le_of_mul_le_mul_right hmul_le hpos
  have hl_den : Nat.log 2 (q₁ + q₂).den ≤ ratMaxLog q₁ + ratMaxLog q₂ + 2 := by
    have h1 := le_trans (Nat.log_mono_right hden_le) (log2_mul_le q₁.den q₂.den)
    have h2 : Nat.log 2 q₁.den ≤ ratMaxLog q₁ := le_max_right _ _
    have h3 : Nat.log 2 q₂.den ≤ ratMaxLog q₂ := le_max_right _ _
    omega
  have hl_num : Nat.log 2 (q₁ + q₂).num.natAbs ≤ ratMaxLog q₁ + ratMaxLog q₂ + 2 := by
    by_cases h0 : (q₁ + q₂).num.natAbs = 0
    · simp [h0]
    · refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h0 ?_)
      have hlt_pow : ∀ q : ℚ,
          q.num.natAbs < 2 ^ (ratMaxLog q + 1) ∧ q.den < 2 ^ (ratMaxLog q + 1) := fun q =>
        ⟨lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) _)
          (Nat.pow_le_pow_right (by omega) (by unfold ratMaxLog; omega)),
         lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) _)
          (Nat.pow_le_pow_right (by omega) (by unfold ratMaxLog; omega))⟩
      have hp1 : q₁.num.natAbs * q₂.den < 2 ^ (ratMaxLog q₁ + 1) * 2 ^ (ratMaxLog q₂ + 1) :=
        Nat.mul_lt_mul'' (hlt_pow q₁).1 (hlt_pow q₂).2
      have hp2 : q₂.num.natAbs * q₁.den < 2 ^ (ratMaxLog q₂ + 1) * 2 ^ (ratMaxLog q₁ + 1) :=
        Nat.mul_lt_mul'' (hlt_pow q₂).1 (hlt_pow q₁).2
      have hpow : 2 ^ (ratMaxLog q₁ + ratMaxLog q₂ + 2 + 1) =
          2 ^ (ratMaxLog q₁ + 1) * 2 ^ (ratMaxLog q₂ + 1) +
          2 ^ (ratMaxLog q₂ + 1) * 2 ^ (ratMaxLog q₁ + 1) := by
        rw [← pow_add, ← pow_add]
        have h1 : ratMaxLog q₁ + 1 + (ratMaxLog q₂ + 1) = ratMaxLog q₁ + ratMaxLog q₂ + 2 := by omega
        have h2 : ratMaxLog q₂ + 1 + (ratMaxLog q₁ + 1) = ratMaxLog q₁ + ratMaxLog q₂ + 2 := by omega
        rw [h1, h2, pow_succ]; ring
      omega
  exact max_le hl_num hl_den

/-- Bit-size bound for `Val.rat`: `valSize (.rat (q₁ + q₂))` grows at most linearly in
`valSize (.rat q₁) + valSize (.rat q₂)`. -/
theorem valSize_ratAdd_le (q₁ q₂ : ℚ) :
    valSize (.rat (q₁ + q₂)) ≤ 2 * (valSize (.rat q₁) + valSize (.rat q₂)) + 6 := by
  have h1 := valSize_rat_le_ratMaxLog (q₁ + q₂)
  have h2 := ratMaxLog_add_le q₁ q₂
  have h3 := ratMaxLog_le_valSize_rat q₁
  have h4 := ratMaxLog_le_valSize_rat q₂
  omega

/-- Bit-size bound for `Val.rat` multiplication. -/
theorem valSize_ratMul_le (q₁ q₂ : ℚ) :
    valSize (.rat (q₁ * q₂)) ≤ valSize (.rat q₁) + valSize (.rat q₂) + 2 := by
  simp only [valSize]
  have hden_le : (q₁ * q₂).den ≤ q₁.den * q₂.den :=
    Nat.le_of_dvd (Nat.mul_pos q₁.den_pos q₂.den_pos) (Rat.mul_den_dvd q₁ q₂)
  have hnum_le : (q₁ * q₂).num.natAbs ≤ q₁.num.natAbs * q₂.num.natAbs := by
    have hmul : (q₁ * q₂).num * (q₁.den * q₂.den : ℤ) =
        (q₁.num * q₂.num) * (q₁ * q₂).den := by
      have h1 : (q₁ : ℚ) = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
      have h2 : (q₂ : ℚ) = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
      have h3 : (q₁ * q₂ : ℚ) = ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) :=
        (Rat.num_div_den (q₁ * q₂)).symm
      have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
      have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
      have hd3 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
      have hq : ((q₁ * q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
          ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by
        have hm : ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) =
            ((q₁.num : ℚ) / (q₁.den : ℚ)) * ((q₂.num : ℚ) / (q₂.den : ℚ)) := by
          rw [← h3, ← h1, ← h2]
        field_simp [hd1, hd2, hd3] at hm ⊢
        linarith
      exact_mod_cast hq
    have habs : (q₁ * q₂).num.natAbs * (q₁.den * q₂.den) =
        (q₁.num.natAbs * q₂.num.natAbs) * (q₁ * q₂).den := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    have hpos : 0 < q₁.den * q₂.den := Nat.mul_pos q₁.den_pos q₂.den_pos
    have hle : (q₁ * q₂).num.natAbs * (q₁.den * q₂.den) ≤
        (q₁.num.natAbs * q₂.num.natAbs) * (q₁.den * q₂.den) := by
      rw [habs]; exact Nat.mul_le_mul_left _ hden_le
    exact Nat.le_of_mul_le_mul_right hle hpos
  have hl1 := le_trans (Nat.log_mono_right hden_le) (log2_mul_le q₁.den q₂.den)
  have hl2 := le_trans (Nat.log_mono_right hnum_le) (log2_mul_le q₁.num.natAbs q₂.num.natAbs)
  omega

/-- Bit-size bound for `Val.rat` inversion `q⁻¹`. -/
theorem valSize_ratInv_le (q : ℚ) : valSize (.rat q⁻¹) ≤ valSize (.rat q) := by
  by_cases hq : q = 0
  · subst hq; simp [valSize]
  · simp only [valSize]
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_ne
    have hden_pos : 0 < q.den := q.den_pos
    have heq : q⁻¹.num * (q.num : ℤ) = (q.den : ℤ) * q⁻¹.den := by
      have h1 : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have h2 : (q⁻¹ : ℚ) = (q⁻¹.num : ℚ) / (q⁻¹.den : ℚ) := (Rat.num_div_den q⁻¹).symm
      have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hd2 : (q⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q⁻¹.den_nz
      have hq1 : (q⁻¹.num : ℚ) / (q⁻¹.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = 1 := by
        rw [← h1, ← h2, inv_mul_cancel₀ hq]
      have hq2 : (q⁻¹.num : ℚ) * (q.num : ℚ) = (q.den : ℚ) * (q⁻¹.den : ℚ) := by
        field_simp [hd1, hd2] at hq1 ⊢; linarith
      exact_mod_cast hq2
    have habs : q⁻¹.num.natAbs * q.num.natAbs = q.den * q⁻¹.den := by
      have h := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
      exact h
    have hcop2 : Nat.Coprime q⁻¹.num.natAbs q⁻¹.den := q⁻¹.reduced
    have hdvd1 : q⁻¹.num.natAbs ∣ q.den := by
      have : q⁻¹.num.natAbs ∣ q.den * q⁻¹.den := ⟨q.num.natAbs, habs.symm⟩
      exact hcop2.dvd_of_dvd_mul_right this
    have hdvd2 : q⁻¹.den ∣ q.num.natAbs := by
      have : q⁻¹.den ∣ q⁻¹.num.natAbs * q.num.natAbs := ⟨q.den, by linarith⟩
      exact hcop2.symm.dvd_of_dvd_mul_left this
    have hl1 : Nat.log 2 q⁻¹.num.natAbs ≤ Nat.log 2 q.den :=
      Nat.log_mono_right (Nat.le_of_dvd hden_pos hdvd1)
    have hl2 : Nat.log 2 q⁻¹.den ≤ Nat.log 2 q.num.natAbs :=
      Nat.log_mono_right (Nat.le_of_dvd hnum_pos hdvd2)
    omega

/-- Bit-size bound for `Val.rat` division `q₁ / q₂`. -/
theorem valSize_ratDiv_le (q₁ q₂ : ℚ) :
    valSize (.rat (q₁ / q₂)) ≤ valSize (.rat q₁) + valSize (.rat q₂) + 2 := by
  rw [div_eq_mul_inv]
  exact le_trans (valSize_ratMul_le q₁ q₂⁻¹) (by have := valSize_ratInv_le q₂; omega)

/-- Bit-size bound for `(1 : ℚ) / 2 ^ n`. -/
theorem valSize_ratHalfPow_le (n : ℕ) :
    valSize (.rat ((1 : ℚ) / 2 ^ n)) ≤ n + 3 := by
  have hq : ((1 : ℚ) / 2 ^ n) = (((2 ^ n : ℕ) : ℚ))⁻¹ := by simp
  rw [hq]
  have h2 : valSize (.rat ((2 ^ n : ℕ) : ℚ)) ≤ n + 3 := by
    simp only [valSize, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.log_one_right]
    have hlog : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by omega) n
    omega
  exact le_trans (valSize_ratInv_le _) h2

/-- Bit-size of `Val.list` satisfies an additive recursion on `cons`. -/
theorem valSize_list_cons (v : Val) (xs : List Val) :
    valSize (.list (v :: xs)) = valSize v + 1 + valSize (.list xs) := by
  simp only [valSize, List.foldl_cons]
  suffices h : ∀ (a b : ℕ) (ys : List Val),
      ys.foldl (fun acc x => acc + valSize x + 1) (a + b) =
      a + ys.foldl (fun acc x => acc + valSize x + 1) b by
    have := h (valSize v + 1) 1 xs
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using this
  intro a b ys
  induction ys generalizing b with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have heq : a + b + valSize y + 1 = a + (b + valSize y + 1) := by omega
    rw [heq, ih]

/-- Bit-size of a word list encoded as `Val.list (ws.map Val.word)`. -/
theorem valSize_wordList_le (ws : List Word) (L : ℕ) (hL : ∀ w ∈ ws, w.length ≤ L) :
    valSize (.list (ws.map Val.word)) ≤ ws.length * (L + 2) + 1 := by
  induction ws with
  | nil => simp [valSize]
  | cons w ws ih =>
    rw [List.map_cons, valSize_list_cons, List.length_cons]
    have hw : w.length ≤ L := hL w (List.mem_cons_self ..)
    have htl := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    have hvw : valSize (.word w) = w.length + 1 := by simp [valSize]
    rw [hvw]
    nlinarith

/-! ## Section 4: Concrete Complexity Classes, Reducibility Hierarchy, and Universal `NP` -/

/-- A concrete oracle-free polynomial-time `WordProg` with explicit clock `c * (|x| + 1) ^ k`. -/
structure PolyWordProg where
  -- Underlying oracle-free program AST.
  prog : WordProg
  -- Syntactic proof that `prog` makes no oracle queries.
  oracleFree : prog.IsOracleFree
  -- Multiplicative clock constant.
  c : ℕ
  -- Polynomial degree exponent.
  k : ℕ

/-- `PolyWordProg` computes a word-indexed function `f : Word → Val` within its polynomial clock. -/
def PolyWordProg.Computes (P : PolyWordProg) (f : Word → Val) : Prop :=
  ∀ x : Word, RunsIn (fun _ => false) P.prog [.word x] (f x) (P.c * (x.length + 1) ^ P.k)

/-- A concrete polynomial-time oracle `WordProg` with explicit clock `c * (|x| + 1) ^ k`. -/
structure OracleProg where
  -- Underlying oracle-accessing program AST.
  prog : WordProg
  -- Multiplicative clock constant.
  c : ℕ
  -- Polynomial degree exponent.
  k : ℕ

/-- Concrete deterministic polynomial time `P` via oracle-free `WordProg`s. -/
def InP (L : Lang) : Prop :=
  ∃ P : PolyWordProg, P.Computes (fun x => .bool (L x))

/-- Concrete nondeterministic polynomial time `NP` via polynomial-time `WordProg` verifiers
taking input-witness pairs `.pair (.word x) (.word w)`. -/
def InNP (L : Lang) : Prop :=
  ∃ (v : WordProg) (c k cw kw : ℕ),
    v.IsOracleFree ∧
    (∀ x w : Word, ∃ b : Bool,
      RunsIn (fun _ => false) v [.pair (.word x) (.word w)] (.bool b)
        (c * (x.length + w.length + 1) ^ k)) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        RunsIn (fun _ => false) v [.pair (.word x) (.word w)] (.bool true)
          (c * (x.length + w.length + 1) ^ k))

/-- Concrete linear-exponential deterministic time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : ℕ),
    p.IsOracleFree ∧
    ∀ x : Word, RunsIn (fun _ => false) p [.word x] (.bool (L x)) (2 ^ (c * (x.length + 1)))

/-- Concrete polynomial-exponential deterministic time `EXP = DTIME(2^{poly(n)})`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ),
    p.IsOracleFree ∧
    ∀ x : Word, RunsIn (fun _ => false) p [.word x] (.bool (L x)) (2 ^ (c * (x.length + 1) ^ k))

/-- Elementary polynomial-to-exponential inequality: for all `c k`, there exists `C` such that
`c * (n + 1) ^ k ≤ 2 ^ (C * (n + 1))` for all `n`. -/
theorem poly_le_two_pow_lin (c k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, c * (n + 1) ^ k ≤ 2 ^ (C * (n + 1)) := by
  refine ⟨c + k + 1, fun n => ?_⟩
  have h1 : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h2 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h3 : (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h2 k
  rw [← pow_mul] at h3
  have h4 : c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ ((n + 1) * k) := Nat.mul_le_mul h1 h3
  rw [← pow_add] at h4
  refine le_trans h4 (Nat.pow_le_pow_right (by omega) ?_)
  have : c ≤ c * (n + 1) := Nat.le_mul_of_pos_right c (by omega)
  have : (n + 1) * k = k * (n + 1) := Nat.mul_comm _ _
  nlinarith

/-- `P ⊆ E`: every polynomial-time language is decidable in linear-exponential time. -/
theorem inP_subset_inE {L : Lang} (h : InP L) : InE L := by
  rcases h with ⟨P, hP⟩
  obtain ⟨C, hC⟩ := poly_le_two_pow_lin P.c P.k
  exact ⟨P.prog, C, P.oracleFree, fun x => runsIn_mono (hC x.length) (hP x)⟩

/-- `E ⊆ EXP`: every linear-exponential language is decidable in exponential time. -/
theorem inE_subset_inEXP {L : Lang} (h : InE L) : InEXP L := by
  rcases h with ⟨p, c, hof, hp⟩
  exact ⟨p, c, 1, hof, fun x => by simpa using hp x⟩

/-- `P ⊆ EXP`. -/
theorem inP_subset_inEXP {L : Lang} (h : InP L) : InEXP L :=
  inE_subset_inEXP (inP_subset_inE h)

/-- Unrolled `k`-th power `WordProg` computing `base ^ k` for a fixed constant exponent `k`. -/
def powProg (base : WordProg) : ℕ → WordProg
  | 0 => .constNat 1
  | k + 1 => .binop .natMul base (powProg base k)

/-- `powProg` is oracle-free whenever `base` is oracle-free. -/
theorem powProg_isOracleFree {base : WordProg} (h : base.IsOracleFree) :
    ∀ k, (powProg base k).IsOracleFree
  | 0 => trivial
  | k + 1 => ⟨h, powProg_isOracleFree h k⟩

/-- Bit-size bound for `nat` powers: `valSize (.nat (n ^ k)) ≤ k * (Nat.log 2 n + 2) + 2`. -/
theorem valSize_nat_pow_le (n k : ℕ) :
    valSize (.nat (n ^ k)) ≤ k * (Nat.log 2 n + 2) + 2 := by
  induction k with
  | zero => simp [valSize]
  | succ k ih =>
    simp only [valSize, pow_succ] at ih ⊢
    have hmul := log2_mul_le (n ^ k) n
    nlinarith

/-- `RunsIn` rule for `powProg base k`. -/
theorem runsIn_powProg {H : Oracle} {env : List Val} {base : WordProg} {n cb : ℕ}
    (hb : RunsIn H base env (.nat n) cb) (k : ℕ) :
    RunsIn H (powProg base k) env (.nat (n ^ k))
      (k * (cb + k * (Nat.log 2 n + 2) + 4) + 3) := by
  induction k with
  | zero =>
    have h1 := runsIn_constNat H env 1
    refine runsIn_mono ?_ h1
    simp [valSize]
  | succ k ih =>
    have hmul := runsIn_binop (op := .natMul) hb ih
    simp only [evalBinOp, ← pow_succ'] at hmul
    refine runsIn_mono ?_ hmul
    have hvs := valSize_nat_pow_le n (k + 1)
    have h1 : (k + 1) * (cb + (k + 1) * (Nat.log 2 n + 2) + 4) + 3 ≥
        cb + (k * (cb + k * (Nat.log 2 n + 2) + 4) + 3) +
        ((k + 1) * (Nat.log 2 n + 2) + 2) + 1 := by
      have : k * (k * (Nat.log 2 n + 2)) ≤ (k + 1) * ((k + 1) * (Nat.log 2 n + 2)) := by
        nlinarith
      nlinarith
    omega

/-- Polynomial fuel program computing `c * (n + 1) ^ k`. -/
def polyFuelProg (c k : ℕ) (nExpr : WordProg) : WordProg :=
  .binop .natMul (.constNat c) (powProg (.unop .natSucc nExpr) k)

/-- `polyFuelProg` is oracle-free whenever `nExpr` is oracle-free. -/
theorem polyFuelProg_isOracleFree (c k : ℕ) {nExpr : WordProg} (h : nExpr.IsOracleFree) :
    (polyFuelProg c k nExpr).IsOracleFree :=
  ⟨trivial, powProg_isOracleFree (base := .unop .natSucc nExpr) h k⟩

/-- Polynomial cost bound for `polyFuelProg c k nExpr`. -/
theorem runsIn_polyFuelProg {H : Oracle} {env : List Val} {nExpr : WordProg} {n cn : ℕ}
    (hn : RunsIn H nExpr env (.nat n) cn) (c k : ℕ) :
    RunsIn H (polyFuelProg c k nExpr) env (.nat (c * (n + 1) ^ k))
      (valSize (.nat c) + 1 +
        (k * (cn + valSize (.nat (n + 1)) + 1 + k * (Nat.log 2 (n + 1) + 2) + 4) + 3) +
        valSize (.nat (c * (n + 1) ^ k)) + 1) := by
  have hc := runsIn_constNat H env c
  have hs := runsIn_unop (op := .natSucc) hn
  simp only [evalUnaryOp] at hs
  have hp := runsIn_powProg hs k
  have hm := runsIn_binop (op := .natMul) hc hp
  simpa [evalBinOp, polyFuelProg] using hm

/-- Invoke an oracle-free `WordProg` on a fresh 1-element environment `[arg]` using `simProg`. -/
def callPureProg (p : WordProg) (fuelExpr argExpr : WordProg) : WordProg :=
  .unop .snd (.simProg (.constNat (encodeWordProg p)) fuelExpr argExpr)

/-- `callPureProg` is oracle-free whenever `fuelExpr` and `argExpr` are oracle-free. -/
theorem callPureProg_isOracleFree (p : WordProg) {fuelExpr argExpr : WordProg}
    (hf : fuelExpr.IsOracleFree) (ha : argExpr.IsOracleFree) :
    (callPureProg p fuelExpr argExpr).IsOracleFree :=
  ⟨trivial, hf, ha⟩

/-- `RunsIn` rule for `callPureProg p fuelExpr argExpr`. -/
theorem runsIn_callPureProg {H : Oracle} {env : List Val} {p fuelExpr argExpr : WordProg}
    {f cf ca : ℕ} {vx out : Val}
    (hf : RunsIn H fuelExpr env (.nat f) cf)
    (ha : RunsIn H argExpr env vx ca)
    (hp : RunsIn (fun _ => false) p [vx] out f) :
    RunsIn H (callPureProg p fuelExpr argExpr) env out
      (valSize (.nat (encodeWordProg p)) + 1 + cf + ca + f +
        valSize (.pair (.bool true) out) + 1 + valSize out + 1) := by
  obtain ⟨r, hr, hv, _⟩ := hp f (le_refl f)
  have hcode := runsIn_constNat H env (encodeWordProg p)
  have hsim := runsIn_simProg_some hcode hf ha ⟨r, by simpa using hr, hv⟩
  have hsnd := runsIn_unop (op := .snd) hsim
  simpa [callPureProg, evalUnaryOp, Nat.add_assoc] using hsnd

/-- Elementary helper: `(n + 1) * (n + 1) ^ k = (n + 1) ^ (k + 1)`. -/
theorem nat_mul_pow_succ (n k : ℕ) : (n + 1) * (n + 1) ^ k = (n + 1) ^ (k + 1) := by
  rw [pow_succ']

/-- `Nat.log 2 n ≤ n` for every `n : ℕ`. -/
theorem log2_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact le_of_lt (Nat.log_lt_self 2 hn)

/-- `P ⊆ NP`: every polynomial-time language is verifiable with an empty witness. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  rcases h with ⟨P, hP⟩
  let xExpr : WordProg := .unop .fst (.var 0)
  let lenExpr : WordProg := .unop .wordLen xExpr
  let fuelExpr : WordProg := polyFuelProg P.c P.k lenExpr
  let v : WordProg := callPureProg P.prog fuelExpr xExpr
  have hvof : v.IsOracleFree :=
    callPureProg_isOracleFree P.prog (polyFuelProg_isOracleFree P.c P.k trivial) trivial
  let C := valSize (.nat (encodeWordProg P.prog)) + valSize (.nat P.c) +
    P.c * 2 + (P.k + 1) * (P.k + 1) * 16 + 32
  have hv_runs : ∀ x w : Word,
      RunsIn (fun _ => false) v [.pair (.word x) (.word w)] (.bool (L x))
        (C * (x.length + w.length + 1) ^ (P.k + 2)) := by
    intro x w
    set n := x.length
    set m := x.length + w.length
    have hvar := runsIn_var0 (fun _ => false) (.pair (.word x) (.word w)) []
    have hx := runsIn_unop (op := .fst) hvar
    simp only [evalUnaryOp] at hx
    have hlen := runsIn_unop (op := .wordLen) hx
    simp only [evalUnaryOp] at hlen
    have hfuel := runsIn_polyFuelProg hlen P.c P.k
    have hcall := runsIn_callPureProg hfuel hx (hP x)
    refine runsIn_mono ?_ hcall
    have hvs_pair : valSize (.pair (.word x) (.word w)) = m + 3 := by simp [valSize, m]; omega
    have hvs_x : valSize (.word x) = n + 1 := by simp [valSize, n]
    have hvs_n : valSize (.nat n) ≤ n + 1 := by simp [valSize]; have := log2_le_self n; omega
    have hvs_n1 : valSize (.nat (n + 1)) ≤ n + 2 := by
      simp [valSize]; have := log2_le_self (n + 1); omega
    have hlog_n1 : Nat.log 2 (n + 1) ≤ n + 1 := log2_le_self (n + 1)
    have hvs_f : valSize (.nat (P.c * (n + 1) ^ P.k)) ≤ P.c * (n + 1) ^ P.k + 1 := by
      simp [valSize]; have := log2_le_self (P.c * (n + 1) ^ P.k); omega
    have hvs_b : valSize (.bool (L x)) = 1 := by simp [valSize]
    have hvs_pb : valSize (.pair (.bool true) (.bool (L x))) = 3 := by simp [valSize]
    have hnm : n ≤ m := Nat.le_add_right _ _
    set PM := (m + 1) ^ (P.k + 2)
    have hpow1 : (n + 1) ^ P.k ≤ (m + 1) ^ P.k := Nat.pow_le_pow_left (by omega) P.k
    have hpow2 : (m + 1) ^ P.k ≤ PM := Nat.pow_le_pow_right (by omega) (by omega)
    have hm1_le : m + 1 ≤ PM := by
      calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
        _ ≤ PM := Nat.pow_le_pow_right (by omega) (by omega)
    have h1_le : 1 ≤ PM := Nat.one_le_pow _ _ (by omega)
    have hcpow : P.c * (n + 1) ^ P.k ≤ P.c * PM :=
      Nat.mul_le_mul_left P.c (le_trans hpow1 hpow2)
    have hinner : valSize (.pair (.word x) (.word w)) + 1 + valSize (.word x) + 1 +
        valSize (.nat n) + 1 + valSize (.nat (n + 1)) + 1 +
        P.k * (Nat.log 2 (n + 1) + 2) + 4 ≤ (P.k + 1) * 16 * PM := by
      have hk_mul : P.k * (Nat.log 2 (n + 1) + 2) ≤ P.k * (3 * PM) :=
        Nat.mul_le_mul_left P.k (by omega)
      nlinarith
    have hk_all : P.k * (valSize (.pair (.word x) (.word w)) + 1 + valSize (.word x) + 1 +
        valSize (.nat n) + 1 + valSize (.nat (n + 1)) + 1 +
        P.k * (Nat.log 2 (n + 1) + 2) + 4) ≤ (P.k + 1) * (P.k + 1) * 16 * PM := by
      calc P.k * _ ≤ P.k * ((P.k + 1) * 16 * PM) := Nat.mul_le_mul_left P.k hinner
        _ ≤ (P.k + 1) * ((P.k + 1) * 16 * PM) := Nat.mul_le_mul_right _ (by omega)
        _ = (P.k + 1) * (P.k + 1) * 16 * PM := by ring
    dsimp only [C]
    nlinarith
  refine ⟨v, C, P.k + 2, 0, 0, hvof, fun x w => ⟨L x, hv_runs x w⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    refine ⟨[], by simp, ?_⟩
    simpa [hLx] using hv_runs x []
  · rintro ⟨w, _, hw⟩
    set F := C * (x.length + w.length + 1) ^ (P.k + 2)
    obtain ⟨r1, hr1, hv1, _⟩ := hw F (le_refl F)
    obtain ⟨r2, hr2, hv2, _⟩ := hv_runs x w F (le_refl F)
    have heq : r1 = r2 := Option.some.inj (hr1.symm.trans hr2)
    subst heq
    exact (Val.bool.inj (hv1.symm.trans hv2)).symm

/-- Polynomial-time many-one reduction `A ≤_m^p H`. -/
def PolyManyOneRed (A H : Lang) : Prop :=
  ∃ (f : Word → Word) (P : PolyWordProg),
    P.Computes (fun x => .word (f x)) ∧ ∀ x : Word, A x = H (f x)

/-- Parameterized polynomial-time truth-table reduction `A ≤_{bound-tt}^p H` with query generator
`Q : Word → List Word` (`|Q x| ≤ bound |x|`) and polynomial-time truth-table evaluator `E`. -/
def PolyTTRedWith (bound : ℕ → ℕ) (A H : Lang) : Prop :=
  ∃ (Q : Word → List Word) (E : Word → List Bool → Bool)
    (Pq Pe : WordProg) (cq kq ce ke : ℕ),
    Pq.IsOracleFree ∧ Pe.IsOracleFree ∧
    (∀ x : Word, (Q x).length ≤ bound x.length) ∧
    (∀ x : Word,
      RunsIn (fun _ => false) Pq [.word x] (.list ((Q x).map Val.word))
        (cq * (x.length + 1) ^ kq)) ∧
    (∀ (x : Word) (bs : List Bool), bs.length = (Q x).length →
      RunsIn (fun _ => false) Pe [.pair (.word x) (.word bs)] (.bool (E x bs))
        (ce * (x.length + bs.length + 1) ^ ke)) ∧
    (∀ x : Word, A x = E x ((Q x).map H))

/-- Bounded truth-table reduction `A ≤_{k-tt}^p H` (`≤ k` non-adaptive queries). -/
def BoundedTTRed (k : ℕ) (A H : Lang) : Prop :=
  PolyTTRedWith (fun _ => k) A H

/-- Logarithmic truth-table reduction `A ≤_{c·log n-tt}^p H`. -/
def LogTTRed (c : ℕ) (A H : Lang) : Prop :=
  PolyTTRedWith (fun n => c * (Nat.log 2 (n + 2) + 1)) A H

/-- Sublinear `n^α`-truth-table reduction `A ≤_{n^α-tt}^p H` for rational `α ≥ 0`, expressed via
exact integer power bounds `(bound n) ^ α.den ≤ C * (n + 1) ^ α.num.toNat`. -/
def SublinearTTRed (α : ℚ) (A H : Lang) : Prop :=
  ∃ (bound : ℕ → ℕ) (C : ℕ),
    (∀ n : ℕ, (bound n) ^ α.den ≤ C * (n + 1) ^ α.num.toNat) ∧
    PolyTTRedWith bound A H

/-- Unrestricted polynomial-time truth-table reduction `A ≤_{tt}^p H`. -/
def PolyTTRed (A H : Lang) : Prop :=
  ∃ (c k : ℕ), PolyTTRedWith (fun n => c * (n + 1) ^ k) A H

/-- Polynomial-time adaptive Turing reduction `A ≤_T^p H` via clocked `OracleProg`. -/
def PolyTuringRed (A H : Lang) : Prop :=
  ∃ M : OracleProg, ∀ x : Word,
    RunsIn H M.prog [.word x] (.bool (A x)) (M.c * (x.length + 1) ^ M.k)

/-- Monotonicity of `PolyTTRedWith` in the query bound. -/
theorem polyTTRedWith_mono {b₁ b₂ : ℕ → ℕ} {A H : Lang}
    (hle : ∀ n, b₁ n ≤ b₂ n) (h : PolyTTRedWith b₁ A H) : PolyTTRedWith b₂ A H := by
  rcases h with ⟨Q, E, Pq, Pe, cq, kq, ce, ke, hqof, heof, hlen, hQ, hE, hacc⟩
  exact ⟨Q, E, Pq, Pe, cq, kq, ce, ke, hqof, heof,
    fun x => le_trans (hlen x) (hle x.length), hQ, hE, hacc⟩

/-- Every `≤_m^p` reduction is a `≤_{1-tt}^p` reduction. -/
theorem polyManyOneRed_imp_boundedTTRed_one {A H : Lang} (h : PolyManyOneRed A H) :
    BoundedTTRed 1 A H := by
  rcases h with ⟨f, P, hP, hacc⟩
  let Pq : WordProg := .binop .listCons P.prog .nilList
  let Pe : WordProg := .binop .wordGet (.constNat 0) (.unop .snd (.var 0))
  refine ⟨fun x => [f x], fun _ bs => bs.getD 0 false, Pq, Pe, 2 * P.c + 8, P.k, 16, 1,
    ⟨P.oracleFree, trivial⟩, ⟨trivial, trivial⟩, fun _ => le_refl 1, ?_, ?_, ?_⟩
  · intro x
    have hrun := runsIn_binop (op := .listCons) (hP x) (runsIn_nilList (fun _ => false) [.word x])
    simp only [evalBinOp] at hrun
    refine runsIn_mono ?_ hrun
    have hvsf : valSize (.word (f x)) ≤ P.c * (x.length + 1) ^ P.k := (hP x).valSize_le
    have hvsl : valSize (.list [.word (f x)]) = valSize (.word (f x)) + 2 := by
      rw [valSize_list_cons]; simp [valSize]
    have h1 : 1 ≤ (x.length + 1) ^ P.k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · intro x bs _
    have hvar := runsIn_var0 (fun _ => false) (.pair (.word x) (.word bs)) []
    have hsnd := runsIn_unop (op := .snd) hvar
    simp only [evalUnaryOp] at hsnd
    have h0 := runsIn_constNat (fun _ => false) [.pair (.word x) (.word bs)] 0
    have hget := runsIn_binop (op := .wordGet) h0 hsnd
    simp only [evalBinOp] at hget
    refine runsIn_mono ?_ hget
    have hvs1 : valSize (.pair (.word x) (.word bs)) = x.length + bs.length + 3 := by
      simp [valSize]; omega
    have hvs2 : valSize (.word bs) = bs.length + 1 := by simp [valSize]
    have hvs3 : valSize (.nat 0) = 1 := by simp [valSize]
    have hvs4 : valSize (.bool (bs.getD 0 false)) = 1 := by simp [valSize]
    rw [hvs1, hvs2, hvs3, hvs4, pow_one]
    omega
  · intro x; simp [hacc x]

/-- Every `≤_{k-tt}^p` reduction is a `≤_{n^α-tt}^p` reduction for every `α ≥ 0`. -/
theorem boundedTTRed_imp_sublinearTTRed {k : ℕ} {α : ℚ} (_hα : 0 ≤ α) {A H : Lang}
    (h : BoundedTTRed k A H) : SublinearTTRed α A H := by
  refine ⟨fun _ => k, k ^ α.den, fun n => ?_, h⟩
  have h1 : 1 ≤ (n + 1) ^ α.num.toNat := Nat.one_le_pow _ _ (by omega)
  exact le_trans (by simp) (Nat.mul_le_mul_left (k ^ α.den) h1)

/-- Elementary log-to-power bound: for all `q ≥ 1`, there exists `C` such that
`(Nat.log 2 (n + 2) + 1) ^ q ≤ C * (n + 1)` for all `n`. -/
theorem log2_pow_le_linear (q : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (Nat.log 2 (n + 2) + 1) ^ q ≤ C * (n + 1) := by
  have hpow : ∀ k : ℕ, (k + 1) ^ q ≤ (2 * (q + 1)) ^ q * 2 ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, one_pow, pow_zero, mul_one]
      exact Nat.one_le_pow _ _ (by omega)
    | succ k ih =>
      by_cases hk : k + 1 < 2 * (q + 1)
      · have h1 : (k + 1 + 1) ^ q ≤ (2 * (q + 1)) ^ q := Nat.pow_le_pow_left (by omega) q
        have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
      · -- For `k + 1 ≥ 2 (q + 1)`, `(k + 2)^q ≤ 2 * (k + 1)^q` via Bernoulli / induction on `q`
        have hstep : (k + 2) ^ q ≤ 2 * (k + 1) ^ q := by
          -- Use `(a + 1)^q * (a)^0` via `(a + 1)^q ≤ 2 * a^q` when `a ≥ 2 * q`:
          -- actually `2 * a^q - (a + 1)^q ≥ 0` follows from `∀ j ≤ q, (a + 1)^j * (2q - j) ...`
          -- Cleanest: prove `∀ j ≤ q, (k + 2) ^ j * (2 * q + 1 - j) ≤ (k + 1) ^ j * (2 * q + 1)`!
          have hind : ∀ j ≤ q, (k + 2) ^ j * (2 * q + 1 - j) ≤ (k + 1) ^ j * (2 * q + 1) := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro hj
              have hj' := ihj (by omega)
              have hlin : (k + 2) * (2 * q + 1 - (j + 1)) ≤ (k + 1) * (2 * q + 1 - j) := by
                have h1 : 2 * q + 1 - j = (2 * q + 1 - (j + 1)) + 1 := by omega
                rw [h1]
                have h2 : 2 * q + 1 - (j + 1) ≤ 2 * q := by omega
                nlinarith
              calc (k + 2) ^ (j + 1) * (2 * q + 1 - (j + 1))
                  = (k + 2) ^ j * ((k + 2) * (2 * q + 1 - (j + 1))) := by ring
                _ ≤ (k + 2) ^ j * ((k + 1) * (2 * q + 1 - j)) := Nat.mul_le_mul_left _ hlin
                _ = (k + 1) * ((k + 2) ^ j * (2 * q + 1 - j)) := by ring
                _ ≤ (k + 1) * ((k + 1) ^ j * (2 * q + 1)) := Nat.mul_le_mul_left _ hj'
                _ = (k + 1) ^ (j + 1) * (2 * q + 1) := by ring
          have hq' := hind q (le_refl q)
          have h1 : 2 * q + 1 - q = q + 1 := by omega
          rw [h1] at hq'
          have h2 : 2 * q + 1 ≤ 2 * (q + 1) := by omega
          have h3 : (k + 2) ^ q * (q + 1) ≤ (k + 1) ^ q * (2 * (q + 1)) :=
            le_trans hq' (Nat.mul_le_mul_left _ h2)
          have h4 : (k + 2) ^ q * (q + 1) ≤ (2 * (k + 1) ^ q) * (q + 1) := by
            simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h3
          exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos q)
        rw [pow_succ']
        calc (k + 1 + 1) ^ q = (k + 2) ^ q := rfl
          _ ≤ 2 * (k + 1) ^ q := hstep
          _ ≤ 2 * ((2 * (q + 1)) ^ q * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = (2 * (q + 1)) ^ q * (2 * 2 ^ k) := by ring
  refine ⟨2 * (2 * (q + 1)) ^ q, fun n => ?_⟩
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : n + 2 ≤ 2 * (n + 1) := by omega
  calc (Nat.log 2 (n + 2) + 1) ^ q
      ≤ (2 * (q + 1)) ^ q * 2 ^ Nat.log 2 (n + 2) := hpow (Nat.log 2 (n + 2))
    _ ≤ (2 * (q + 1)) ^ q * (2 * (n + 1)) := Nat.mul_le_mul_left _ (le_trans hlog h2)
    _ = 2 * (2 * (q + 1)) ^ q * (n + 1) := by ring

/-- Every `≤_{O(\log n)-tt}^p` reduction is a `≤_{n^α-tt}^p` reduction for every `0 < α`. -/
theorem logTTRed_imp_sublinearTTRed {c : ℕ} {α : ℚ} (hα : 0 < α) {A H : Lang}
    (h : LogTTRed c A H) : SublinearTTRed α A H := by
  obtain ⟨C, hC⟩ := log2_pow_le_linear α.den
  refine ⟨fun n => c * (Nat.log 2 (n + 2) + 1), c ^ α.den * C, fun n => ?_, h⟩
  have hnum_pos : 1 ≤ α.num.toNat := by
    have hnum : 0 < α.num := Rat.num_pos.mpr hα
    omega
  have hpow_ge : n + 1 ≤ (n + 1) ^ α.num.toNat := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ α.num.toNat := Nat.pow_le_pow_right (by omega) hnum_pos
  calc (c * (Nat.log 2 (n + 2) + 1)) ^ α.den
      = c ^ α.den * (Nat.log 2 (n + 2) + 1) ^ α.den := Nat.mul_pow _ _ _
    _ ≤ c ^ α.den * (C * (n + 1)) := Nat.mul_le_mul_left _ (hC n)
    _ = c ^ α.den * C * (n + 1) := by ring
    _ ≤ c ^ α.den * C * (n + 1) ^ α.num.toNat := Nat.mul_le_mul_left _ hpow_ge

/-- Helper: polynomial upper bound for `runsIn_polyFuelProg`. -/
theorem polyFuelProg_cost_le {cn n c k A P : ℕ}
    (h1 : 1 ≤ P) (hn : n + 1 ≤ A * P) (hcn : cn ≤ A * P) (hpow : (n + 1) ^ k ≤ A * P) :
    valSize (.nat c) + 1 +
      (k * (cn + valSize (.nat (n + 1)) + 1 + k * (Nat.log 2 (n + 1) + 2) + 4) + 3) +
      valSize (.nat (c * (n + 1) ^ k)) + 1 ≤
    (valSize (.nat c) + k * (2 * A + 3 * k * A + 10) + c * A + 10) * P := by
  have hvs_n1 : valSize (.nat (n + 1)) ≤ n + 2 := by
    simp [valSize]; have := log2_le_self (n + 1); omega
  have hlog : Nat.log 2 (n + 1) ≤ n + 1 := log2_le_self (n + 1)
  have hvs_f : valSize (.nat (c * (n + 1) ^ k)) ≤ c * (A * P) + 1 := by
    have h1' := log2_le_self (c * (n + 1) ^ k)
    have h2' : c * (n + 1) ^ k ≤ c * (A * P) := Nat.mul_le_mul_left c hpow
    simp [valSize]; omega
  have hinner : cn + valSize (.nat (n + 1)) + 1 + k * (Nat.log 2 (n + 1) + 2) + 4 ≤
      (2 * A + 3 * k * A + 10) * P := by
    by_cases hA : A = 0
    · subst hA; simp at hn
    · have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
      have h2P : 2 * P ≤ 2 * A * P := by nlinarith
      have hmul2 : k * (Nat.log 2 (n + 1) + 2) ≤ (3 * k * A) * P := by
        calc k * (Nat.log 2 (n + 1) + 2) ≤ k * (3 * A * P) :=
              Nat.mul_le_mul_left k (by nlinarith)
          _ = (3 * k * A) * P := by ring
      nlinarith
  have hk_mul : k * (cn + valSize (.nat (n + 1)) + 1 + k * (Nat.log 2 (n + 1) + 2) + 4) ≤
      (k * (2 * A + 3 * k * A + 10)) * P := by
    calc k * _ ≤ k * ((2 * A + 3 * k * A + 10) * P) := Nat.mul_le_mul_left k hinner
      _ = (k * (2 * A + 3 * k * A + 10)) * P := by ring
  nlinarith

/-- List length is bounded by the `valSize` of its `Val.list` encoding. -/
theorem valSize_list_length_le (ws : List Word) :
    ws.length ≤ valSize (.list (ws.map Val.word)) := by
  induction ws with
  | nil => simp [valSize]
  | cons w ws ih =>
    rw [List.map_cons, valSize_list_cons, List.length_cons]
    have := valSize_pos (.word w)
    omega

/-- Any element's `valSize` is bounded by the enclosing `Val.list` encoding. -/
theorem valSize_list_getElem_le (ws : List Word) (i : ℕ) (hi : i < ws.length) :
    valSize (.word ws[i]) ≤ valSize (.list (ws.map Val.word)) := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w ws ih =>
    rw [List.map_cons, valSize_list_cons]
    cases i with
    | zero => simp; omega
    | succ i' =>
      have hi' : i' < ws.length := by simpa using hi
      exact le_trans (ih i' hi') (by omega)

/-- Concrete query-loop `WordProg` querying each word in `var 0` against the oracle and returning
the list of answer bits as a `Word`. -/
def qLoopProg : WordProg :=
  .foldNat (.unop .listLen (.var 0)) .nilWord
    (.binop .wordAppend (.var 1)
      (.binop .wordCons (.query (.binop .listGet (.var 0) (.var 2))) .nilWord))

/-- Exact fuel bound for executing `qLoopProg` on `[.list (qs.map Val.word), .word x]`. -/
theorem runsIn_qLoopProg (H : Oracle) (qs : List Word) (x : Word) :
    let stepC := 3 * qs.length + 4 * valSize (.list (qs.map Val.word)) + 32
    RunsIn H qLoopProg [.list (qs.map Val.word), .word x] (.word (qs.map H))
      (valSize (.list (qs.map Val.word)) + 1 + valSize (.nat qs.length) + 1 + 2 +
        qs.length * (stepC + 1) + 1) := by
  intro stepC
  let env2 : List Val := [.list (qs.map Val.word), .word x]
  have hlen_l : RunsIn H (.unop .listLen (.var 0)) env2 (.nat qs.length)
      (valSize (.list (qs.map Val.word)) + 1 + valSize (.nat qs.length) + 1) := by
    simpa [env2, evalUnaryOp] using runsIn_unop (op := .listLen) (runsIn_var H env2 0)
  have hbody_ok : ∀ i < qs.length,
      RunsIn H (.binop .wordAppend (.var 1)
        (.binop .wordCons (.query (.binop .listGet (.var 0) (.var 2))) .nilWord))
        (.nat i :: .word ((qs.take i).map H) :: env2)
        (.word ((qs.take (i + 1)).map H)) stepC := by
    intro i hi
    have hv0 := runsIn_var H (.nat i :: .word ((qs.take i).map H) :: env2) 0
    have hv1 := runsIn_var H (.nat i :: .word ((qs.take i).map H) :: env2) 1
    have hv2 := runsIn_var H (.nat i :: .word ((qs.take i).map H) :: env2) 2
    have hget := runsIn_binop (op := .listGet) hv0 hv2
    have hget_v : (qs.map Val.word).getD i (.nat 0) = Val.word qs[i] := by
      have hi' : i < (qs.map Val.word).length := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp only [env2, evalBinOp, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hv0 hv1 hv2 hget
    rw [← List.getD_eq_getElem?_getD, hget_v] at hget
    have hcons := runsIn_binop (op := .wordCons) (runsIn_query hget) (runsIn_nilWord H _)
    simp only [evalBinOp] at hcons
    have happ := runsIn_binop (op := .wordAppend) hv1 hcons
    have happ_eq : evalBinOp .wordAppend (.word ((qs.take i).map H)) (.word [H qs[i]]) =
        .word ((qs.take (i + 1)).map H) := by
      simp only [evalBinOp]
      congr 1
      rw [List.map_take, List.map_take]
      have hi' : i < (qs.map H).length := by simpa using hi
      rw [List.take_add_one, List.getElem?_eq_getElem hi']
      simp
    rw [happ_eq] at happ
    refine runsIn_mono ?_ happ
    have hvi : valSize (.nat i) ≤ valSize (.list (qs.map Val.word)) := by
      have h1' := valSize_list_length_le qs
      have h2' : valSize (.nat i) ≤ i + 1 := by simp [valSize]; have := log2_le_self i; omega
      omega
    have hvqi := valSize_list_getElem_le qs i hi
    have hvsa1 : valSize (.word ((qs.take i).map H)) ≤ qs.length + 1 := by simp [valSize]
    have hvsa2 : valSize (.word ((qs.take (i + 1)).map H)) ≤ qs.length + 1 := by simp [valSize]
    have hvsb : valSize (.word [H qs[i]]) = 2 := by simp [valSize]
    dsimp only [stepC]; omega
  simpa [qLoopProg] using
    runsIn_foldNat_inv (fun i => .word ((qs.take i).map H)) hlen_l
      (by simpa using runsIn_nilWord H env2) hbody_ok

/-- Every `≤_{tt}^p` reduction is a `≤_T^p` reduction (`PolyTTRed → PolyTuringRed`). -/
theorem polyTTRed_imp_polyTuringRed {A H : Lang} (h : PolyTTRed A H) : PolyTuringRed A H := by
  rcases h with ⟨cb, kb, Q, E, Pq, Pe, cq, kq, ce, ke, _hqof, _heof, hlen, hQ, hE, hacc⟩
  let evalCall : WordProg :=
    callPureProg Pe
      (polyFuelProg ce ke (.binop .natAdd (.unop .wordLen (.var 2)) (.unop .wordLen (.var 0))))
      (.binop .mkPair (.var 2) (.var 0))
  let Mprog : WordProg :=
    .letIn (callPureProg Pq (polyFuelProg cq kq (.unop .wordLen (.var 0))) (.var 0))
      (.letIn qLoopProg evalCall)
  let D := max kq (max kb (max ke 1))
  let K := D * (ke + 2) + 2
  let Ap := 6 * (cb + cq + 4)
  let Aq := (cb + 2) ^ ke + Ap + 4
  let C1 := valSize (.nat (encodeWordProg Pq)) + valSize (.nat cq) +
    kq * (2 * 4 + 3 * kq * 4 + 10) + cq * 4 + 4 * cq + 24
  let C2 := (cb + 2) * (3 * cb + 4 * cq + 40) + cq + cb + 16
  let C3 := valSize (.nat (encodeWordProg Pe)) + valSize (.nat ce) +
    ke * (2 * Aq + 3 * ke * Aq + 10) + ce * Aq * 2 + 4 * Ap + 32
  refine ⟨⟨Mprog, C1 + C2 + C3 + 4, K⟩, fun x => ?_⟩
  set n := x.length
  set qs := Q x
  set ans := qs.map H
  set PK := (n + 1) ^ K
  have h1 : 1 ≤ PK := Nat.one_le_pow _ _ (by omega)
  have hD_le : D ≤ K := by dsimp only [K]; nlinarith
  have hnl : n + 1 ≤ (n + 1) ^ D := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowD : (n + 1) ^ D ≤ PK := Nat.pow_le_pow_right (by omega) hD_le
  have hpow2D : (n + 1) ^ D * (n + 1) ^ D ≤ PK := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [K]; nlinarith)
  have hkq_le : (n + 1) ^ kq ≤ (n + 1) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have hkb_le : (n + 1) ^ kb ≤ (n + 1) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have hqs_len : qs.length ≤ cb * (n + 1) ^ D :=
    le_trans (hlen x) (Nat.mul_le_mul_left _ hkb_le)
  have hqs_vs : valSize (.list (qs.map Val.word)) ≤ cq * (n + 1) ^ D :=
    le_trans (hQ x).valSize_le (Nat.mul_le_mul_left _ hkq_le)
  have hstep1 : RunsIn H (callPureProg Pq (polyFuelProg cq kq (.unop .wordLen (.var 0))) (.var 0))
      [.word x] (.list (qs.map Val.word)) (C1 * PK) := by
    have hvar0 := runsIn_var0 H (.word x) []
    have hlenx := runsIn_unop (op := .wordLen) hvar0
    simp only [evalUnaryOp] at hlenx
    refine runsIn_mono ?_ (runsIn_callPureProg (runsIn_polyFuelProg hlenx cq kq) hvar0 (hQ x))
    have hcn : valSize (.word x) + 1 + valSize (.nat n) + 1 ≤ 4 * PK := by
      have hvsx : valSize (.word x) = n + 1 := by simp [valSize, n]
      have hvsn : valSize (.nat n) ≤ n + 1 := by simp [valSize]; have := log2_le_self n; omega
      have : n + 1 ≤ PK := le_trans hnl hpowD
      omega
    have hpf := polyFuelProg_cost_le (c := cq) (k := kq) (A := 4) h1
      (le_trans hnl (le_trans hpowD (by nlinarith))) hcn
      (le_trans hkq_le (le_trans hpowD (by nlinarith)))
    have hvsx : valSize (.word x) ≤ PK := by
      have : valSize (.word x) = n + 1 := by simp [valSize, n]
      have : n + 1 ≤ PK := le_trans hnl hpowD; omega
    have hqsP : valSize (.list (qs.map Val.word)) ≤ cq * PK :=
      le_trans hqs_vs (Nat.mul_le_mul_left _ hpowD)
    have hcqP : cq * (n + 1) ^ kq ≤ cq * PK :=
      Nat.mul_le_mul_left _ (le_trans hkq_le hpowD)
    have hpqs : valSize (.pair (.bool true) (.list (qs.map Val.word))) ≤ cq * PK + 2 := by
      rw [valSize_pair, valSize_bool]; omega
    have hC1 : C1 * PK =
        (valSize (.nat (encodeWordProg Pq)) + valSize (.nat cq) +
          kq * (2 * 4 + 3 * kq * 4 + 10) + cq * 4 + 4 * cq + 24) * PK := rfl
    nlinarith
  have hstep2 : RunsIn H qLoopProg [.list (qs.map Val.word), .word x] (.word ans) (C2 * PK) := by
    refine runsIn_mono ?_ (runsIn_qLoopProg H qs x)
    have hD1 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hinner2 : 3 * qs.length + 4 * valSize (.list (qs.map Val.word)) + 32 + 1 ≤
        (3 * cb + 4 * cq + 40) * (n + 1) ^ D := by nlinarith
    have hmul2 : qs.length * (3 * qs.length + 4 * valSize (.list (qs.map Val.word)) + 32 + 1) ≤
        (cb * (3 * cb + 4 * cq + 40)) * PK := by
      calc qs.length * _ ≤ (cb * (n + 1) ^ D) * ((3 * cb + 4 * cq + 40) * (n + 1) ^ D) :=
            Nat.mul_le_mul hqs_len hinner2
        _ = (cb * (3 * cb + 4 * cq + 40)) * ((n + 1) ^ D * (n + 1) ^ D) := by ring
        _ ≤ (cb * (3 * cb + 4 * cq + 40)) * PK := Nat.mul_le_mul_left _ hpow2D
    have hvs_qsP : valSize (.list (qs.map Val.word)) ≤ cq * PK :=
      le_trans hqs_vs (Nat.mul_le_mul_left _ hpowD)
    have hvs_qlP : valSize (.nat qs.length) ≤ cb * PK + 1 := by
      have := log2_le_self qs.length
      have : qs.length ≤ cb * PK := le_trans hqs_len (Nat.mul_le_mul_left _ hpowD)
      simp [valSize]; omega
    have hC2 : C2 * PK = ((cb + 2) * (3 * cb + 4 * cq + 40) + cq + cb + 16) * PK := rfl
    nlinarith
  have hstep3 : RunsIn H evalCall [.word ans, .list (qs.map Val.word), .word x]
      (.bool (A x)) (C3 * PK) := by
    let env3 : List Val := [.word ans, .list (qs.map Val.word), .word x]
    have hv0 := runsIn_var H env3 0
    have hv2 := runsIn_var H env3 2
    simp only [env3, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hv0 hv2
    have hwx := runsIn_unop (op := .wordLen) hv2
    have hwa := runsIn_unop (op := .wordLen) hv0
    simp only [evalUnaryOp] at hwx hwa
    have hsum := runsIn_binop (op := .natAdd) hwx hwa
    simp only [evalBinOp] at hsum
    have hpair := runsIn_binop (op := .mkPair) hv2 hv0
    simp only [evalBinOp] at hpair
    have hcall := runsIn_callPureProg (runsIn_polyFuelProg hsum ce ke) hpair
      (hE x ans (by simp [ans, qs]))
    rw [← hacc x] at hcall
    refine runsIn_mono ?_ hcall
    have hans_len : ans.length = qs.length := by simp [ans]
    have hnP : n + 1 ≤ PK := le_trans hnl hpowD
    have hqP : qs.length ≤ cb * PK := le_trans hqs_len (Nat.mul_le_mul_left _ hpowD)
    have hna_le : n + ans.length + 1 ≤ (cb + 2) * (n + 1) ^ D := by
      rw [hans_len]; have : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega); nlinarith
    have hna_pow : (n + ans.length + 1) ^ ke ≤ Aq * PK := by
      have hpowDke : (n + 1) ^ (D * ke) ≤ PK :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [K]; nlinarith)
      calc (n + ans.length + 1) ^ ke
          ≤ ((cb + 2) * (n + 1) ^ D) ^ ke := Nat.pow_le_pow_left hna_le ke
        _ = (cb + 2) ^ ke * ((n + 1) ^ D) ^ ke := Nat.mul_pow _ _ _
        _ = (cb + 2) ^ ke * (n + 1) ^ (D * ke) := by rw [← pow_mul]
        _ ≤ Aq * PK := Nat.mul_le_mul (by dsimp only [Aq]; omega) hpowDke
    have hcn3 : valSize (.word x) + 1 + valSize (.nat n) + 1 +
        (valSize (.word ans) + 1 + valSize (.nat ans.length) + 1) +
        valSize (.nat (n + ans.length)) + 1 ≤ Aq * PK := by
      have hvsx : valSize (.word x) = n + 1 := by simp [valSize, n]
      have hvsa : valSize (.word ans) = qs.length + 1 := by simp [valSize, hans_len]
      have hvsn : valSize (.nat n) ≤ n + 1 := by simp [valSize]; have := log2_le_self n; omega
      have hvsal : valSize (.nat ans.length) ≤ qs.length + 1 := by
        simp [valSize, hans_len]; have := log2_le_self qs.length; omega
      have hvsna : valSize (.nat (n + ans.length)) ≤ n + qs.length + 1 := by
        simp [valSize, hans_len]; have := log2_le_self (n + qs.length); omega
      have hAp : Ap ≤ Aq := by dsimp only [Aq]; omega
      have hAp_mul : Ap * PK ≤ Aq * PK := Nat.mul_le_mul_right PK hAp
      have hAp_def : Ap * PK = 6 * (cb * PK + cq * PK + 4 * PK) := by dsimp only [Ap]; ring
      omega
    have hnaP : n + ans.length + 1 ≤ Aq * PK := by
      rw [hans_len]
      have hAp : Ap ≤ Aq := by dsimp only [Aq]; omega
      have hAp_mul : Ap * PK ≤ Aq * PK := Nat.mul_le_mul_right PK hAp
      have hAp_def : Ap * PK = 6 * (cb * PK + cq * PK + 4 * PK) := by dsimp only [Ap]; ring
      omega
    have hpf := polyFuelProg_cost_le (c := ce) (k := ke) (A := Aq) h1 hnaP hcn3 hna_pow
    have hpair_c : valSize (.word x) + 1 + (valSize (.word ans) + 1) +
        valSize (.pair (.word x) (.word ans)) + 1 ≤ 4 * Ap * PK := by
      have hvsx : valSize (.word x) = n + 1 := by simp [valSize, n]
      have hvsa : valSize (.word ans) = qs.length + 1 := by simp [valSize, hans_len]
      have hvsp : valSize (.pair (.word x) (.word ans)) = n + qs.length + 3 := by
        rw [valSize_pair, hvsx, hvsa]; omega
      have hAp_def : 4 * Ap * PK = 24 * (cb * PK + cq * PK + 4 * PK) := by dsimp only [Ap]; ring
      omega
    have hceP : ce * (n + ans.length + 1) ^ ke ≤ ce * (Aq * PK) := Nat.mul_le_mul_left ce hna_pow
    have hvsb : valSize (.bool (A x)) = 1 := valSize_bool _
    have hvspb : valSize (.pair (.bool true) (.bool (A x))) = 3 := by
      rw [valSize_pair, valSize_bool, valSize_bool]
    have hC3 : C3 * PK =
        (valSize (.nat (encodeWordProg Pe)) + valSize (.nat ce) +
          ke * (2 * Aq + 3 * ke * Aq + 10) + ce * Aq * 2 + 4 * Ap + 32) * PK := rfl
    have hC3_exp : (valSize (.nat (encodeWordProg Pe)) + valSize (.nat ce) +
          ke * (2 * Aq + 3 * ke * Aq + 10) + ce * Aq * 2 + 4 * Ap + 32) * PK =
        valSize (.nat (encodeWordProg Pe)) * PK +
        (valSize (.nat ce) + ke * (2 * Aq + 3 * ke * Aq + 10) + ce * Aq + 10) * PK +
        ce * (Aq * PK) + 4 * Ap * PK + 22 * PK := by ring
    have hpe1 : valSize (.nat (encodeWordProg Pe)) ≤ valSize (.nat (encodeWordProg Pe)) * PK :=
      Nat.le_mul_of_pos_right _ h1
    linarith [hpf, hpair_c, hceP, hvsb, hvspb, hC3, hC3_exp, hpe1, h1]
  have hfull := runsIn_letIn hstep1 (runsIn_letIn hstep2 hstep3)
  refine runsIn_mono ?_ hfull
  have : C1 * PK + (C2 * PK + C3 * PK + 1) + 1 ≤ (C1 + C2 + C3 + 4) * PK := by nlinarith
  exact this

/-! ## Section 5: Resource-Bounded `p`-Measure, `p₂`-Measure, Unions, and Conservation -/

/-- A `p`-computable rational martingale (`poly(|w|)` fuel bound in characteristic prefix length). -/
structure PTimeMartingale where
  -- Underlying rational martingale function.
  d : RatMartingale
  -- Proof that `d` is an exact non-negative rational martingale.
  isMart : IsMartingale d
  -- Concrete oracle-free `WordProg` computing `d w`.
  prog : WordProg
  -- Proof that `prog` makes no oracle queries.
  oracleFree : prog.IsOracleFree
  -- Multiplicative clock constant.
  c : ℕ
  -- Polynomial degree exponent.
  k : ℕ
  -- Fuel-bounded correctness on every characteristic prefix `w`.
  computes : ∀ w : List Bool,
    RunsIn (fun _ => false) prog [.word w] (.rat (d w)) (c * (w.length + 1) ^ k)

/-- A `p₂`-computable rational martingale (`2^{poly(log |w|)}` fuel bound, matching `EXP`-time in
the queried string length `n ≈ log₂ |w|`). -/
structure P2TimeMartingale where
  -- Underlying rational martingale function.
  d : RatMartingale
  -- Proof that `d` is an exact non-negative rational martingale.
  isMart : IsMartingale d
  -- Concrete oracle-free `WordProg` computing `d w`.
  prog : WordProg
  -- Proof that `prog` makes no oracle queries.
  oracleFree : prog.IsOracleFree
  -- Multiplicative exponent constant.
  c : ℕ
  -- Polylogarithmic degree exponent.
  k : ℕ
  -- Fuel-bounded correctness on every characteristic prefix `w`.
  computes : ∀ w : List Bool,
    RunsIn (fun _ => false) prog [.word w] (.rat (d w))
      (2 ^ (c * (Nat.log 2 (w.length + 2) + 1) ^ k))

/-- Lutz `p`-measure zero: there exists a `p`-computable martingale succeeding on every `L ∈ X`. -/
def HasPMeasureZero (X : Set Lang) : Prop :=
  ∃ M : PTimeMartingale, ∀ L ∈ X, Succeeds M.d L

/-- Lutz `p₂`-measure zero: there exists a `p₂`-computable martingale succeeding on every `L ∈ X`. -/
def HasP2MeasureZero (X : Set Lang) : Prop :=
  ∃ M : P2TimeMartingale, ∀ L ∈ X, Succeeds M.d L

/-- Every `p`-measure-zero class has `p₂`-measure zero (`μ_p(X) = 0 → μ_{p₂}(X) = 0`). -/
theorem hasPMeasureZero_imp_hasP2MeasureZero {X : Set Lang} (h : HasPMeasureZero X) :
    HasP2MeasureZero X := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨M.d, M.isMart, M.prog, M.oracleFree, M.c + M.k + 2, 1, fun w => ?_⟩, hM⟩
  refine runsIn_mono ?_ (M.computes w)
  have h1 : M.c ≤ 2 ^ M.c := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : w.length + 1 < 2 ^ (Nat.log 2 (w.length + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (w.length + 2); omega
  have h3 : (w.length + 1) ^ M.k ≤ (2 ^ (Nat.log 2 (w.length + 2) + 1)) ^ M.k :=
    Nat.pow_le_pow_left (le_of_lt h2) M.k
  rw [← pow_mul] at h3
  have h4 : M.c * (w.length + 1) ^ M.k ≤ 2 ^ M.c * 2 ^ ((Nat.log 2 (w.length + 2) + 1) * M.k) :=
    Nat.mul_le_mul h1 h3
  rw [← pow_add] at h4
  refine le_trans h4 (Nat.pow_le_pow_right (by omega) ?_)
  simp only [pow_one]
  have hlog_pos : 1 ≤ Nat.log 2 (w.length + 2) + 1 := by omega
  have : M.c ≤ M.c * (Nat.log 2 (w.length + 2) + 1) := Nat.le_mul_of_pos_right _ hlog_pos
  nlinarith

/-- Empty class has `p`-measure zero. -/
theorem hasPMeasureZero_empty : HasPMeasureZero (∅ : Set Lang) := by
  let p : WordProg := .unop .ratOfNat (.constNat 1)
  refine ⟨⟨fun _ => 1, isMartingale_const (by norm_num), p, trivial, 8, 0, fun w => ?_⟩,
    fun _ h => False.elim h⟩
  have h1 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) [.word w] 1)
  simpa [evalUnaryOp, p] using runsIn_mono (by simp [evalUnaryOp, valSize]) h1

/-- Monotonicity of `HasPMeasureZero`. -/
theorem hasPMeasureZero_mono {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasPMeasureZero Y) :
    HasPMeasureZero X := let ⟨M, hM⟩ := hY; ⟨M, fun L hL => hM L (hsub hL)⟩

/-- Monotonicity of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_mono {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasP2MeasureZero Y) :
    HasP2MeasureZero X := let ⟨M, hM⟩ := hY; ⟨M, fun L hL => hM L (hsub hL)⟩

/-- Finite union closure of `HasPMeasureZero`. -/
theorem hasPMeasureZero_union {X Y : Set Lang}
    (hX : HasPMeasureZero X) (hY : HasPMeasureZero Y) : HasPMeasureZero (X ∪ Y) := by
  rcases hX with ⟨M₁, hM₁⟩
  rcases hY with ⟨M₂, hM₂⟩
  let f1 := polyFuelProg M₁.c M₁.k (.unop .wordLen (.var 0))
  let f2 := polyFuelProg M₂.c M₂.k (.unop .wordLen (.var 0))
  let p : WordProg := .binop .ratAdd (callPureProg M₁.prog f1 (.var 0))
    (callPureProg M₂.prog f2 (.var 0))
  have hof : p.IsOracleFree :=
    ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
     callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial⟩
  let K := max M₁.k M₂.k + 1
  let C := valSize (.nat (encodeWordProg M₁.prog)) + valSize (.nat (encodeWordProg M₂.prog)) +
    valSize (.nat M₁.c) + valSize (.nat M₂.c) +
    M₁.k * (8 + 12 * M₁.k + 10) + M₂.k * (8 + 12 * M₂.k + 10) + 12 * (M₁.c + M₂.c) + 64
  refine ⟨⟨fun w => M₁.d w + M₂.d w, isMartingale_add M₁.isMart M₂.isMart, p, hof, C, K, fun w => ?_⟩,
    fun L hL => ?_⟩
  · set n := w.length
    set PK := (n + 1) ^ K
    have h1 : 1 ≤ PK := Nat.one_le_pow _ _ (by omega)
    have hnP : n + 1 ≤ PK := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ PK := Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega)
    have hvar := runsIn_var0 (fun _ => false) (.word w) []
    have hlen := runsIn_unop (op := .wordLen) hvar
    simp only [evalUnaryOp] at hlen
    have hc1 := runsIn_callPureProg (runsIn_polyFuelProg hlen M₁.c M₁.k) hvar (M₁.computes w)
    have hc2 := runsIn_callPureProg (runsIn_polyFuelProg hlen M₂.c M₂.k) hvar (M₂.computes w)
    have hadd := runsIn_binop (op := .ratAdd) hc1 hc2
    simp only [evalBinOp] at hadd
    refine runsIn_mono ?_ hadd
    have hcn : valSize (.word w) + 1 + valSize (.nat n) + 1 ≤ 4 * PK := by
      have : valSize (.word w) = n + 1 := by simp [valSize, n]
      have : valSize (.nat n) ≤ n + 1 := by simp [valSize]; have := log2_le_self n; omega
      omega
    have hk1 : (n + 1) ^ M₁.k ≤ PK := Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega)
    have hk2 : (n + 1) ^ M₂.k ≤ PK := Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega)
    have hpf1 := polyFuelProg_cost_le (c := M₁.c) (k := M₁.k) (A := 4) h1
      (le_trans hnP (by omega)) hcn (le_trans hk1 (by omega))
    have hpf2 := polyFuelProg_cost_le (c := M₂.c) (k := M₂.k) (A := 4) h1
      (le_trans hnP (by omega)) hcn (le_trans hk2 (by omega))
    have hvs1 : valSize (.rat (M₁.d w)) ≤ M₁.c * PK :=
      le_trans (M₁.computes w).valSize_le (Nat.mul_le_mul_left _ hk1)
    have hvs2 : valSize (.rat (M₂.d w)) ≤ M₂.c * PK :=
      le_trans (M₂.computes w).valSize_le (Nat.mul_le_mul_left _ hk2)
    have hvsp1 : valSize (.pair (.bool true) (.rat (M₁.d w))) ≤ M₁.c * PK + 2 := by
      rw [valSize_pair, valSize_bool]; omega
    have hvsp2 : valSize (.pair (.bool true) (.rat (M₂.d w))) ≤ M₂.c * PK + 2 := by
      rw [valSize_pair, valSize_bool]; omega
    have hvsadd := valSize_ratAdd_le (M₁.d w) (M₂.d w)
    have hvw : valSize (.word w) ≤ PK := by simp [valSize]; exact hnP
    have hmc1 : M₁.c * (n + 1) ^ M₁.k ≤ M₁.c * PK := Nat.mul_le_mul_left _ hk1
    have hmc2 : M₂.c * (n + 1) ^ M₂.k ≤ M₂.c * PK := Nat.mul_le_mul_left _ hk2
    dsimp only [C] at *
    nlinarith
  · rcases hL with hL1 | hL2
    · intro B
      obtain ⟨m, hm⟩ := hM₁ L hL1 B
      exact ⟨m, by linarith [M₂.isMart.1 (charPrefix L m)]⟩
    · intro B
      obtain ⟨m, hm⟩ := hM₂ L hL2 B
      exact ⟨m, by linarith [M₁.isMart.1 (charPrefix L m)]⟩

/-- A `p`-uniform countable family of rational martingales computable by a single oracle-free
`WordProg` on `.pair (.nat e) (.word w)` in uniform polynomial time `c * (|w| + 1) ^ k` whenever
`e ≤ w.length`. -/
structure PUniformMartingaleFamily where
  -- Indexed family of rational martingales.
  ds : ℕ → RatMartingale
  -- Every component `ds e` is an exact rational martingale.
  isMart : ∀ e, IsMartingale (ds e)
  -- Single oracle-free program computing `ds e w` from `.pair (.nat e) (.word w)`.
  prog : WordProg
  -- Syntactic oracle-freeness of `prog`.
  oracleFree : prog.IsOracleFree
  -- Uniform polynomial clock constant.
  c : ℕ
  -- Uniform polynomial degree exponent.
  k : ℕ
  -- Correctness for all indices `e ≤ w.length`.
  computes : ∀ (e : ℕ) (w : List Bool), e ≤ w.length →
    RunsIn (fun _ => false) prog [.pair (.nat e) (.word w)] (.rat (ds e w))
      (c * (w.length + 1) ^ k)

/-- **Uniform `p`-Union Closure (`bvm99_p_union_measure_zero`):**
Every `p`-uniform countable union of `p`-measure-zero classes has `p`-measure zero, witnessed by
the exact finite-truncation delayed martingale `truncatedUnionMartingale id F.ds (· + 1)`. -/
theorem bvm99_p_union_measure_zero (F : PUniformMartingaleFamily) :
    HasPMeasureZero (⋃ e : ℕ, {L : Lang | Succeeds (F.ds e) L}) := by
  let starts : ℕ → ℕ := id
  let Kfn : ℕ → ℕ := fun m => m + 1
  -- In `foldNat (wordLen w + 1) (ratHalfPow (wordLen w + 1)) body`, env inside `body` is
  -- `[.nat e, .rat acc, .word w]`.
  let fBase : WordProg := polyFuelProg F.c F.k (.var 0)
  let fFull : WordProg := polyFuelProg F.c F.k (.unop .wordLen (.var 2))
  let wTake : WordProg := .binop .wordTake (.var 0) (.var 2)
  let dBase : WordProg := callPureProg F.prog fBase (.binop .mkPair (.var 0) wTake)
  let dFull : WordProg := callPureProg F.prog fFull (.binop .mkPair (.var 0) (.var 2))
  let delExpr : WordProg :=
    .ite (.binop .natLe (.unop .wordLen (.var 2)) (.var 0))
      (.unop .ratOfNat (.constNat 1))
      (.letIn dBase
        (.ite (.unop .ratIsZero (.var 0))
          (.unop .ratOfNat (.constNat 1))
          (.binop .ratDiv (callPureProg F.prog (polyFuelProg F.c F.k (.unop .wordLen (.var 3)))
            (.binop .mkPair (.var 1) (.var 3))) (.var 0))))
  let termExpr : WordProg :=
    .binop .ratMul (.unop .ratHalfPow (.unop .natSucc (.var 0))) delExpr
  let loopBody : WordProg := .binop .ratAdd (.var 1) termExpr
  let uProg : WordProg :=
    .foldNat (.unop .natSucc (.unop .wordLen (.var 0)))
      (.unop .ratHalfPow (.unop .natSucc (.unop .wordLen (.var 0))))
      loopBody
  have huof : uProg.IsOracleFree := by
    refine ⟨trivial, trivial, ⟨trivial, ⟨trivial, ?_⟩⟩⟩
    refine ⟨⟨trivial, trivial⟩, trivial, ?_, ?_⟩
    · exact callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩
    · exact ⟨trivial, trivial,
        ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
          trivial⟩⟩
  let K := F.k + 3
  let Cp := valSize (.nat (encodeWordProg F.prog)) + valSize (.nat F.c) +
    F.k * (2 * 4 + 3 * F.k * 4 + 10) + F.c * 4 + 8 * F.c + 48
  let Cstep := 2 * Cp + 20 * F.c + 200
  let C := Cstep + 32
  have hu_mart : IsMartingale (truncatedUnionMartingale starts F.ds Kfn) :=
    isMartingale_truncatedUnionMartingale F.isMart
      (fun m => Nat.le_succ (m + 1)) (fun _ _ he => he)
  have hu_runs : ∀ w : List Bool,
      RunsIn (fun _ => false) uProg [.word w] (.rat (truncatedUnionMartingale starts F.ds Kfn w))
        (C * (w.length + 1) ^ K) := by
    intro w
    set n := w.length
    set P := (n + 1) ^ F.k
    set P2 := (n + 1) ^ (F.k + 2)
    set PK := (n + 1) ^ K
    have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have h1P2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by omega)
    have h1PK : 1 ≤ PK := Nat.one_le_pow _ _ (by omega)
    have hn1_P2 : (n + 1) * (n + 1) ≤ P2 := by
      calc (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
        _ ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hP_le2 : P ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hnP_le2 : (n + 1) * P ≤ P2 := by
      calc (n + 1) * P = (n + 1) ^ (F.k + 1) := by rw [pow_succ']
        _ ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hn1_le2 : n + 1 ≤ P2 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ P2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep_mul : (n + 1) * P2 = PK := by dsimp only [P2, PK, K]; rw [← pow_succ']
    let term : ℕ → ℚ := fun e => ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale e (F.ds e) w
    let acc : ℕ → ℚ := fun i => (1 : ℚ) / 2 ^ (n + 1) + ∑ e ∈ Finset.range i, term e
    have hacc_step : ∀ i, acc (i + 1) = acc i + term i := by
      intro i; dsimp only [acc]; rw [Finset.sum_range_succ, add_assoc]
    have hacc_end : acc (n + 1) = truncatedUnionMartingale starts F.ds Kfn w := by
      dsimp only [acc, term, truncatedUnionMartingale, starts, Kfn, n, id]; rw [add_comm]
    let B := 2 * F.c * P + n + 14
    have hterm_vs : ∀ e < n + 1, valSize (.rat (term e)) ≤ B := by
      intro e he
      have hdel_vs : valSize (.rat (delayUnitMartingale e (F.ds e) w)) ≤ 2 * F.c * P + 4 := by
        unfold delayUnitMartingale
        by_cases hle : w.length ≤ e
        · simp [hle, valSize]
        · by_cases hz : F.ds e (w.take e) = 0
          · simp [hle, hz, valSize]
          · simp only [hle, hz, ↓reduceIte]
            have he_lt : e < n := by omega
            have hw_len : (w.take e).length = e := by simp [n, le_of_lt he_lt]
            have h1 := (F.computes e (w.take e) (by omega)).valSize_le
            rw [hw_len] at h1
            have h1' : valSize (.rat (F.ds e (w.take e))) ≤ F.c * P :=
              le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) F.k))
            have h2 : valSize (.rat (F.ds e w)) ≤ F.c * P := (F.computes e w (by omega)).valSize_le
            have hdiv := valSize_ratDiv_le (F.ds e w) (F.ds e (w.take e))
            have h2FP : 2 * F.c * P = 2 * (F.c * P) := by ring
            omega
      have hhp := valSize_ratHalfPow_le (e + 1)
      have hmul := valSize_ratMul_le ((1 : ℚ) / 2 ^ (e + 1)) (delayUnitMartingale e (F.ds e) w)
      dsimp only [term, B]; omega
    have hacc_log : ∀ i ≤ n + 1, ratMaxLog (acc i) ≤ (i + 1) * (B + 2) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0 : acc 0 = (1 : ℚ) / 2 ^ (n + 1) := by simp [acc]
        rw [h0]
        have h1 := ratMaxLog_le_valSize_rat ((1 : ℚ) / 2 ^ (n + 1))
        have h2 := valSize_ratHalfPow_le (n + 1)
        dsimp only [B]; omega
      | succ i ih =>
        intro hi
        rw [hacc_step]
        have h1 := ratMaxLog_add_le (acc i) (term i)
        have h2 := ih (by omega)
        have h3 := le_trans (ratMaxLog_le_valSize_rat (term i)) (hterm_vs i (by omega))
        linarith
    have hB_le : ∀ i ≤ n + 1, valSize (.rat (acc i)) ≤ (8 * F.c + 72) * P2 := by
      intro i hi
      have h1 := valSize_rat_le_ratMaxLog (acc i)
      have h2 := hacc_log i hi
      have h3 : 2 * ((i + 1) * (B + 2)) ≤ 2 * (n + 2) * (B + 2) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
      have hB2 : B + 2 ≤ (2 * F.c + 16) * P + (n + 1) := by dsimp only [B]; nlinarith
      have hmul : 2 * (n + 2) * (B + 2) ≤ 4 * (n + 1) * ((2 * F.c + 16) * P + (n + 1)) := by
        calc 2 * (n + 2) * (B + 2)
            ≤ 2 * (2 * (n + 1)) * ((2 * F.c + 16) * P + (n + 1)) :=
              Nat.mul_le_mul (by omega) hB2
          _ = 4 * (n + 1) * ((2 * F.c + 16) * P + (n + 1)) := by ring
      have h4 : 4 * (n + 1) * ((2 * F.c + 16) * P + (n + 1)) =
          (8 * F.c + 64) * ((n + 1) * P) + 4 * ((n + 1) * (n + 1)) := by ring
      have h5 : (8 * F.c + 64) * ((n + 1) * P) ≤ (8 * F.c + 64) * P2 :=
        Nat.mul_le_mul_left _ hnP_le2
      have h6 : (8 * F.c + 72) * P2 = (8 * F.c + 64) * P2 + 8 * P2 := by ring
      omega
    have hbody_ok : ∀ e < n + 1,
        RunsIn (fun _ => false) loopBody [.nat e, .rat (acc e), .word w]
          (.rat (acc (e + 1))) (Cstep * P2) := by
      intro e he
      let envB : List Val := [.nat e, .rat (acc e), .word w]
      have hv0 := runsIn_var (fun _ => false) envB 0
      have hv1 := runsIn_var (fun _ => false) envB 1
      have hv2 := runsIn_var (fun _ => false) envB 2
      simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hv0 hv1 hv2
      have hwl := runsIn_unop (op := .wordLen) hv2
      simp only [evalUnaryOp] at hwl
      have hcond := runsIn_binop (op := .natLe) hwl hv0
      simp only [evalBinOp] at hcond
      have hdel_runs : RunsIn (fun _ => false) delExpr envB
          (.rat (delayUnitMartingale e (F.ds e) w)) ((2 * Cp + 16) * P2) := by
        have hite := runsIn_ite (b := decide (n ≤ e))
          (t := .unop .ratOfNat (.constNat 1))
          (e := .letIn dBase (.ite (.unop .ratIsZero (.var 0)) (.unop .ratOfNat (.constNat 1))
            (.binop .ratDiv (callPureProg F.prog (polyFuelProg F.c F.k (.unop .wordLen (.var 3)))
              (.binop .mkPair (.var 1) (.var 3))) (.var 0))))
          (vt := .rat (1 : ℚ)) (ve := .rat (delayUnitMartingale e (F.ds e) w))
          (ct := 8) (ce := (2 * Cp + 4) * P2) hcond ?_ ?_
        · have heq_val : (if decide (n ≤ e) then Val.rat (1 : ℚ) else
              Val.rat (delayUnitMartingale e (F.ds e) w)) =
              Val.rat (delayUnitMartingale e (F.ds e) w) := by
            by_cases hle : n ≤ e
            · simp only [hle, decide_true, ↓reduceIte]
              exact (delayUnitMartingale_of_le e (F.ds e) hle).symm ▸ rfl
            · simp [hle]
          rw [heq_val] at hite
          refine runsIn_mono ?_ hite
          have hvsn : valSize (.nat n) ≤ P2 := by have := log2_le_self n; simp [valSize]; omega
          have hvse : valSize (.nat e) ≤ P2 := by have := log2_le_self e; simp [valSize]; omega
          have hvsw : valSize (.word w) ≤ P2 := by simp [valSize]; exact hn1_le2
          have hvsb : valSize (.bool (decide (n ≤ e))) = 1 := valSize_bool _
          have h8le : 8 ≤ (2 * Cp + 4) * P2 := by
            have : 48 ≤ Cp := by dsimp only [Cp]; omega
            nlinarith
          have hmax : max 8 ((2 * Cp + 4) * P2) = (2 * Cp + 4) * P2 := max_eq_right h8le
          rw [hmax]
          linarith [hvsn, hvse, hvsw, hvsb, h1P2]
        · intro _
          have h1 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) envB 1)
          simpa [evalUnaryOp] using runsIn_mono (by simp [evalUnaryOp, valSize]) h1
        · intro hne
          have he_lt : e < n := by simp at hne; omega
          have hw_len : (w.take e).length = e := by simp [n, le_of_lt he_lt]
          have hwtake := runsIn_binop (op := .wordTake) hv0 hv2
          simp only [evalBinOp] at hwtake
          have hpairB := runsIn_binop (op := .mkPair) hv0 hwtake
          simp only [evalBinOp] at hpairB
          have hbase_f := F.computes e (w.take e) (by omega)
          rw [hw_len] at hbase_f
          have hbase_call := runsIn_callPureProg (runsIn_polyFuelProg hv0 F.c F.k) hpairB hbase_f
          set base := F.ds e (w.take e)
          let envL : List Val := .rat base :: envB
          have hlv0 := runsIn_var (fun _ => false) envL 0
          have hlv1 := runsIn_var (fun _ => false) envL 1
          have hlv3 := runsIn_var (fun _ => false) envL 3
          simp only [envL, envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hlv0 hlv1 hlv3
          have hisz := runsIn_unop (op := .ratIsZero) hlv0
          simp only [evalUnaryOp] at hisz
          have hinner_ite := runsIn_ite (b := decide (base = 0))
            (t := .unop .ratOfNat (.constNat 1))
            (e := .binop .ratDiv (callPureProg F.prog
              (polyFuelProg F.c F.k (.unop .wordLen (.var 3)))
              (.binop .mkPair (.var 1) (.var 3))) (.var 0))
            (vt := .rat (1 : ℚ)) (ve := .rat (F.ds e w / base))
            (ct := 8) (ce := Cp * P2) hisz ?_ ?_
          · have hlet := runsIn_letIn hbase_call hinner_ite
            have hval_eq : (if decide (base = 0) then Val.rat (1 : ℚ) else
                Val.rat (F.ds e w / base)) = Val.rat (delayUnitMartingale e (F.ds e) w) := by
              have hnot : ¬(w.length ≤ e) := by omega
              unfold delayUnitMartingale; dsimp only
              by_cases hz : base = 0 <;> simp [hnot, hz, base]
            rw [hval_eq] at hlet
            refine runsIn_mono ?_ hlet
            have hvse : valSize (.nat e) ≤ P2 := by have := log2_le_self e; simp [valSize]; omega
            have hvsw : valSize (.word w) ≤ P2 := by simp [valSize]; exact hn1_le2
            have hvswt : valSize (.word (w.take e)) ≤ P2 := by simp [valSize]; omega
            have hvs_pairB : valSize (.pair (.nat e) (.word (w.take e))) ≤ 3 * P2 := by
              rw [valSize_pair]; omega
            have hbase_vs : valSize (.rat base) ≤ F.c * P2 :=
              le_trans ((F.computes e (w.take e) (by omega)).valSize_le)
                (by rw [hw_len]; exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) F.k) hP_le2))
            have hpbase_vs : valSize (.pair (.bool true) (.rat base)) ≤ F.c * P2 + 2 := by
              rw [valSize_pair, valSize_bool]; omega
            have hpfB := polyFuelProg_cost_le (cn := valSize (.nat e) + 1) (n := e) (c := F.c)
              (k := F.k) (A := 4) h1P2 (by omega) (by omega)
              (le_trans (Nat.pow_le_pow_left (by omega) F.k) (le_trans hP_le2 (by omega)))
            have hfe_le : F.c * (e + 1) ^ F.k ≤ F.c * P2 :=
              Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) F.k) hP_le2)
            have hvsb_z : valSize (.bool (decide (base = 0))) = 1 := valSize_bool _
            have h8le : 8 ≤ Cp * P2 := by
              have : 48 ≤ Cp := by dsimp only [Cp]; omega
              nlinarith
            have hmax : max 8 (Cp * P2) = Cp * P2 := max_eq_right h8le
            rw [hmax]
            have hCp_exp : Cp * P2 =
                valSize (.nat (encodeWordProg F.prog)) * P2 +
                (valSize (.nat F.c) + F.k * (2 * 4 + 3 * F.k * 4 + 10) + F.c * 4 + 10) * P2 +
                8 * (F.c * P2) + 38 * P2 := by dsimp only [Cp]; ring
            have hpe1 : valSize (.nat (encodeWordProg F.prog)) ≤
                valSize (.nat (encodeWordProg F.prog)) * P2 := Nat.le_mul_of_pos_right _ h1P2
            linarith [hpfB, hvse, hvsw, hvswt, hvs_pairB, hbase_vs, hpbase_vs, hfe_le, hvsb_z, hCp_exp, hpe1, h1P2]
          · intro _
            have h1 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) envL 1)
            simpa [evalUnaryOp] using runsIn_mono (by simp [evalUnaryOp, valSize]) h1
          · intro _
            have hwl3 := runsIn_unop (op := .wordLen) hlv3
            simp only [evalUnaryOp] at hwl3
            have hpairF := runsIn_binop (op := .mkPair) hlv1 hlv3
            simp only [evalBinOp] at hpairF
            have hfull_call := runsIn_callPureProg (runsIn_polyFuelProg hwl3 F.c F.k) hpairF
              (F.computes e w (by omega))
            have hdiv := runsIn_binop (op := .ratDiv) hfull_call hlv0
            simp only [evalBinOp] at hdiv
            refine runsIn_mono ?_ hdiv
            have hvsn : valSize (.nat n) ≤ P2 := by have := log2_le_self n; simp [valSize]; omega
            have hvse : valSize (.nat e) ≤ P2 := by have := log2_le_self e; simp [valSize]; omega
            have hvsw : valSize (.word w) ≤ P2 := by simp [valSize]; exact hn1_le2
            have hvs_pairF : valSize (.pair (.nat e) (.word w)) ≤ 3 * P2 := by
              rw [valSize_pair]; omega
            have hbase_vs : valSize (.rat base) ≤ F.c * P2 :=
              le_trans ((F.computes e (w.take e) (by omega)).valSize_le)
                (by rw [hw_len]; exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) F.k) hP_le2))
            have hfull_vs : valSize (.rat (F.ds e w)) ≤ F.c * P2 :=
              le_trans ((F.computes e w (by omega)).valSize_le) (Nat.mul_le_mul_left _ hP_le2)
            have hpfull_vs : valSize (.pair (.bool true) (.rat (F.ds e w))) ≤ F.c * P2 + 2 := by
              rw [valSize_pair, valSize_bool]; omega
            have hdiv_vs : valSize (.rat (F.ds e w / base)) ≤ 2 * F.c * P2 + 2 := by
              have h2F : 2 * F.c * P2 = 2 * (F.c * P2) := by ring
              have := valSize_ratDiv_le (F.ds e w) base; omega
            have hpfF := polyFuelProg_cost_le (cn := valSize (.word w) + 1 + valSize (.nat n) + 1)
              (n := n) (c := F.c) (k := F.k) (A := 4) h1P2 (by omega) (by omega) (by omega)
            have hfn_le : F.c * (n + 1) ^ F.k ≤ F.c * P2 := Nat.mul_le_mul_left _ hP_le2
            have hCp_exp : Cp * P2 =
                valSize (.nat (encodeWordProg F.prog)) * P2 +
                (valSize (.nat F.c) + F.k * (2 * 4 + 3 * F.k * 4 + 10) + F.c * 4 + 10) * P2 +
                8 * (F.c * P2) + 38 * P2 := by dsimp only [Cp]; ring
            have hpe1 : valSize (.nat (encodeWordProg F.prog)) ≤
                valSize (.nat (encodeWordProg F.prog)) * P2 := Nat.le_mul_of_pos_right _ h1P2
            linarith [hpfF, hvsn, hvse, hvsw, hvs_pairF, hbase_vs, hfull_vs, hpfull_vs, hdiv_vs,
              hfn_le, hCp_exp, hpe1, h1P2]
      have hsucc := runsIn_unop (op := .natSucc) hv0
      simp only [evalUnaryOp] at hsucc
      have hhp := runsIn_unop (op := .ratHalfPow) hsucc
      simp only [evalUnaryOp] at hhp
      have hterm_runs := runsIn_binop (op := .ratMul) hhp hdel_runs
      simp only [evalBinOp] at hterm_runs
      have hadd := runsIn_binop (op := .ratAdd) hv1 hterm_runs
      simp only [evalBinOp] at hadd
      have hadd_eq : acc e + ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale e (F.ds e) w =
          acc (e + 1) := (hacc_step e).symm
      rw [hadd_eq] at hadd
      refine runsIn_mono ?_ hadd
      have hvse : valSize (.nat e) ≤ P2 := by have := log2_le_self e; simp [valSize]; omega
      have hvse1 : valSize (.nat (e + 1)) ≤ 2 * P2 := by
        have := log2_le_self (e + 1); simp [valSize]; omega
      have hvshp : valSize (.rat ((1 : ℚ) / 2 ^ (e + 1))) ≤ 4 * P2 := by
        have := valSize_ratHalfPow_le (e + 1); omega
      have hvs_term : valSize (.rat (term e)) ≤ (2 * F.c + 16) * P2 := by
        have hte := hterm_vs e he
        have hFP : 2 * F.c * P ≤ 2 * F.c * P2 := Nat.mul_le_mul_left _ hP_le2
        have h216 : (2 * F.c + 16) * P2 = 2 * F.c * P2 + 16 * P2 := by ring
        dsimp only [B] at hte; omega
      have hvs_acc1 := hB_le e (by omega)
      have hvs_acc2 := hB_le (e + 1) (by omega)
      have hCs : Cstep * P2 = (2 * Cp + 16) * P2 + 20 * (F.c * P2) + 184 * P2 := by
        dsimp only [Cstep]; ring
      have h18 : (8 * F.c + 72) * P2 + (8 * F.c + 72) * P2 + (2 * F.c + 16) * P2 =
          18 * (F.c * P2) + 160 * P2 := by ring
      change _ + (_ + _ + _ + _ + valSize (.rat (term e)) + _) + _ + _ ≤ _
      omega
    have hv0w := runsIn_var0 (fun _ => false) (.word w) []
    have hwlw := runsIn_unop (op := .wordLen) hv0w
    simp only [evalUnaryOp] at hwlw
    have hcnt := runsIn_unop (op := .natSucc) hwlw
    simp only [evalUnaryOp] at hcnt
    have hinit := runsIn_unop (op := .ratHalfPow) hcnt
    simp only [evalUnaryOp] at hinit
    have hu_raw := runsIn_foldNat_inv (fun i => .rat (acc i)) hcnt
      (by simpa [acc] using hinit) hbody_ok
    rw [hacc_end] at hu_raw
    refine runsIn_mono ?_ hu_raw
    have hn1_PK : n + 1 ≤ PK := le_trans hn1_le2 (by rw [← hstep_mul]; exact Nat.le_mul_of_pos_left _ (by omega))
    have hvsw : valSize (.word w) ≤ PK := by simp [valSize]; exact hn1_PK
    have hvsn : valSize (.nat n) ≤ PK := by have := log2_le_self n; simp [valSize]; omega
    have hvsn1 : valSize (.nat (n + 1)) ≤ 2 * PK := by have := log2_le_self (n + 1); simp [valSize]; omega
    have hvshp : valSize (.rat ((1 : ℚ) / 2 ^ (n + 1))) ≤ 4 * PK := by
      have := valSize_ratHalfPow_le (n + 1); omega
    rw [one_div] at hvshp
    have hmul_step : (n + 1) * (Cstep * P2 + 1) ≤ (Cstep + 1) * PK := by
      have h1 : (n + 1) * (Cstep * P2) = Cstep * ((n + 1) * P2) := by ring
      rw [Nat.mul_add, Nat.mul_one, h1, hstep_mul]
      linarith [hn1_PK]
    have hC_def : C * PK = (Cstep + 1) * PK + 31 * PK := by dsimp only [C]; ring
    change _ ≤ C * PK
    dsimp only [n] at hvsn hvsn1 hvshp hmul_step
    omega
  refine ⟨⟨truncatedUnionMartingale starts F.ds Kfn, hu_mart, uProg, huof, C, K, hu_runs⟩, ?_⟩
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨e, he⟩
  exact succeeds_truncatedUnionMartingale F.isMart
    (fun i => ⟨i, fun m hm => by dsimp only [Kfn]; omega⟩) he

/-- A `p₂`-uniform countable family of rational martingales computable by a single oracle-free
`WordProg` on `.pair (.nat e) (.word w)` in uniform `p₂`-time `2^{c * (log₂(|w|+2)+1)^k}` whenever
`2 ^ e ≤ w.length`. -/
structure P2UniformMartingaleFamily where
  -- Indexed family of rational martingales.
  ds : ℕ → RatMartingale
  -- Every component `ds e` is an exact rational martingale.
  isMart : ∀ e, IsMartingale (ds e)
  -- Single oracle-free program computing `ds e w` from `.pair (.nat e) (.word w)`.
  prog : WordProg
  -- Syntactic oracle-freeness of `prog`.
  oracleFree : prog.IsOracleFree
  -- Uniform `p₂` exponent constant.
  c : ℕ
  -- Uniform `p₂` polylogarithmic degree.
  k : ℕ
  -- Correctness for all active indices `2 ^ e ≤ w.length`.
  computes : ∀ (e : ℕ) (w : List Bool), 2 ^ e ≤ w.length →
    RunsIn (fun _ => false) prog [.pair (.nat e) (.word w)] (.rat (ds e w))
      (2 ^ (c * (Nat.log 2 (w.length + 2) + 1) ^ k))

/-! ## Section 6: Hardness Classes & Query-Correlation Betting Engine -/

/-- The class of all `R`-hard sets for a complexity class `C`: `{H | ∀ A ∈ C, R A H}`. -/
def HardSetsOf (C : Set Lang) (R : Lang → Lang → Prop) : Set Lang :=
  {H : Lang | ∀ A ∈ C, R A H}

/-- The class of all `R`-complete sets for a complexity class `C`: `{H ∈ C | ∀ A ∈ C, R A H}`. -/
def CompleteSetsOf (C : Set Lang) (R : Lang → Lang → Prop) : Set Lang :=
  {H : Lang | H ∈ C ∧ ∀ A ∈ C, R A H}

/-- Number of window assignments `u : Fin len → Bool` satisfying `P u = true` and matching `w` on
every bit position `lo + i < w.length`. -/
def condEventCount (lo len : ℕ) (P : (Fin len → Bool) → Bool) (w : List Bool) : ℕ :=
  (Finset.univ.filter fun u : Fin len → Bool =>
    P u = true ∧ ∀ i : Fin len, lo + i.1 < w.length → u i = w.getD (lo + i.1) false).card

/-- Exact finite-window conditional probability martingale on `[lo, lo + len)` betting on event
`P : (Fin len → Bool) → Bool`. Starts at `1` on `|w| ≤ lo`, doubles/scales conditionally across
`[lo, lo + len)`, and freezes after `|w| ≥ lo + len`. -/
def condEventMartingale (lo len : ℕ) (P : (Fin len → Bool) → Bool) : RatMartingale :=
  fun w =>
    let total := (Finset.univ.filter fun u : Fin len → Bool => P u = true).card
    if total = 0 then 1
    else (2 : ℚ) ^ (min w.length (lo + len) - lo) *
      (condEventCount lo len P w : ℚ) / (total : ℚ)

/-- `condEventMartingale` is an exact rational martingale, equals `1` on `|w| ≤ lo`, and is
constant after `|w| ≥ lo + len`. -/
theorem isMartingale_condEventMartingale (lo len : ℕ) (P : (Fin len → Bool) → Bool) :
    IsMartingale (condEventMartingale lo len P) ∧
    (∀ w : List Bool, w.length ≤ lo → condEventMartingale lo len P w = 1) ∧
    (∀ (w : List Bool) (b : Bool), lo + len ≤ w.length →
      condEventMartingale lo len P (w ++ [b]) = condEventMartingale lo len P w) := by
  set total := (Finset.univ.filter fun u : Fin len → Bool => P u = true).card
  have hcount_le : ∀ w : List Bool, w.length ≤ lo → condEventCount lo len P w = total := by
    intro w hw; unfold condEventCount; congr 1; ext u
    simp [show ∀ i : Fin len, ¬(lo + i.1 < w.length) from fun i => by omega]
  have hcount_ge : ∀ (w : List Bool) (b : Bool), lo + len ≤ w.length →
      condEventCount lo len P (w ++ [b]) = condEventCount lo len P w := by
    intro w b hw; unfold condEventCount; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append, List.length_singleton]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    have hlt : lo + i.1 < w.length := by omega
    have hlt' : lo + i.1 < w.length + 1 := by omega
    simp only [hlt, hlt', forall_const, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  have hcount_split : ∀ w : List Bool, lo ≤ w.length → w.length < lo + len →
      condEventCount lo len P (w ++ [false]) + condEventCount lo len P (w ++ [true]) =
      condEventCount lo len P w := by
    intro w hlo hhi
    let j : Fin len := ⟨w.length - lo, by omega⟩
    let S := Finset.univ.filter fun u : Fin len → Bool =>
      P u = true ∧ ∀ i : Fin len, lo + i.1 < w.length → u i = w.getD (lo + i.1) false
    have hS : ∀ b : Bool, (Finset.univ.filter fun u : Fin len → Bool =>
        P u = true ∧ ∀ i : Fin len, lo + i.1 < (w ++ [b]).length →
          u i = (w ++ [b]).getD (lo + i.1) false) = S.filter (fun u => u j = b) := by
      intro b; ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
        List.length_singleton]
      constructor
      · rintro ⟨hP, hall⟩
        refine ⟨⟨hP, fun i hi => ?_⟩, ?_⟩
        · have := hall i (by omega); simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi] using this
        · have := hall j (by dsimp only [j]; omega)
          simpa [j, show lo + (w.length - lo) = w.length by omega,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl w.length)] using this
      · rintro ⟨⟨hP, hall⟩, hjb⟩
        refine ⟨hP, fun i hi => ?_⟩
        by_cases hlt : lo + i.1 < w.length
        · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hall i hlt
        · have hij : i = j := Fin.ext (by dsimp only [j]; omega)
          subst hij
          simpa [j, show lo + (w.length - lo) = w.length by omega,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl w.length)] using hjb
    unfold condEventCount
    rw [hS false, hS true]
    have hdisj : Disjoint (S.filter fun u => u j = false) (S.filter fun u => u j = true) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
    rw [← Finset.card_union_of_disjoint hdisj]
    change (S.filter (fun u => u j = false) ∪ S.filter (fun u => u j = true)).card = S.card
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u j <;> simp
  refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun w hw => ?_, fun w b hw => ?_⟩
  · unfold condEventMartingale; dsimp only; split_ifs <;> positivity
  · unfold condEventMartingale; dsimp only
    split_ifs with h0
    · ring
    · by_cases hlt : w.length < lo
      · have h0' : (w ++ [false]).length ≤ lo := by simp; omega
        have h1' : (w ++ [true]).length ≤ lo := by simp; omega
        rw [hcount_le w (by omega), hcount_le _ h0', hcount_le _ h1',
          show min (w ++ [false]).length (lo + len) - lo = 0 by simp; omega,
          show min (w ++ [true]).length (lo + len) - lo = 0 by simp; omega,
          show min w.length (lo + len) - lo = 0 by omega]; ring
      · by_cases hhi : w.length < lo + len
        · have hspq : (condEventCount lo len P (w ++ [false]) : ℚ) +
              (condEventCount lo len P (w ++ [true]) : ℚ) = (condEventCount lo len P w : ℚ) := by
            exact_mod_cast hcount_split w (by omega) hhi
          rw [show min (w ++ [false]).length (lo + len) - lo = (w.length - lo) + 1 by simp; omega,
            show min (w ++ [true]).length (lo + len) - lo = (w.length - lo) + 1 by simp; omega,
            show min w.length (lo + len) - lo = w.length - lo by omega, pow_succ]
          calc 2 * ((2 : ℚ) ^ (w.length - lo) * (condEventCount lo len P w : ℚ) / (total : ℚ))
              = 2 * ((2 : ℚ) ^ (w.length - lo) * ((condEventCount lo len P (w ++ [false]) : ℚ) +
                  (condEventCount lo len P (w ++ [true]) : ℚ)) / (total : ℚ)) := by rw [← hspq]
            _ = (2 : ℚ) ^ (w.length - lo) * 2 * (condEventCount lo len P (w ++ [false]) : ℚ) /
                  (total : ℚ) +
                (2 : ℚ) ^ (w.length - lo) * 2 * (condEventCount lo len P (w ++ [true]) : ℚ) /
                  (total : ℚ) := by ring
        · rw [hcount_ge w false (by omega), hcount_ge w true (by omega),
            show min (w ++ [false]).length (lo + len) - lo = len by simp; omega,
            show min (w ++ [true]).length (lo + len) - lo = len by simp; omega,
            show min w.length (lo + len) - lo = len by omega]; ring
  · unfold condEventMartingale; dsimp only
    split_ifs with h0
    · rfl
    · rw [hcount_le w hw, show min w.length (lo + len) - lo = 0 by omega, pow_zero, one_mul]
      exact div_self (Nat.cast_ne_zero.mpr h0)
  · unfold condEventMartingale; dsimp only
    split_ifs with h0
    · rfl
    · rw [hcount_ge w b hw, show min (w ++ [b]).length (lo + len) - lo = len by simp; omega,
        show min w.length (lo + len) - lo = len by omega]

/-- **Low-Fiber Averaging (`bvm99_exists_low_fiber_target`):** For any finite function
`F : (Fin len → Bool) → (Fin m → Bool)`, there exists a target bit-vector `a : Fin m → Bool` whose
fiber satisfies `|{u | F u = a}| * 2 ^ m ≤ 2 ^ len`. -/
theorem bvm99_exists_low_fiber_target {len m : ℕ} (F : (Fin len → Bool) → (Fin m → Bool)) :
    ∃ a : Fin m → Bool, (Finset.univ.filter fun u => F u = a).card * 2 ^ m ≤ 2 ^ len := by
  have hsum : ∑ a : Fin m → Bool, (Finset.univ.filter fun u => F u = a).card = 2 ^ len := by
    have h := Finset.card_eq_sum_card_fiberwise (f := F) (s := (Finset.univ : Finset (Fin len → Bool)))
      (t := (Finset.univ : Finset (Fin m → Bool))) (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h.symm
  by_contra hall
  push Not at hall
  have hgt : (Finset.univ : Finset (Fin m → Bool)).card * (2 ^ len + 1) ≤
      (∑ a : Fin m → Bool, (Finset.univ.filter fun u => F u = a).card) * 2 ^ m := by
    rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => hall a
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [hcard, hsum] at hgt
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  nlinarith

/-- **Query-Tree Entropy & Betting Gain Engine (`bvm99_block_query_tree_entropy`):**
1. If `F : (Fin len → Bool) → (Fin m → Bool)` factors through `r` bits (`π : _ → Fin r → Bool`),
   its image has cardinality `≤ 2 ^ r` (so `r < m` forces an unreachable target `a`).
2. Whenever `a : Fin m → Bool` has non-empty fiber `S` with `S.card * gain ≤ 2 ^ len`, the exact
   conditional martingale `condEventMartingale lo len (fun u => decide (F u = a))` achieves
   capital `≥ gain` on every oracle prefix `w` of length `≥ lo + len` realizing `a`. -/
theorem bvm99_block_query_tree_entropy {lo len m r : ℕ}
    (F : (Fin len → Bool) → (Fin m → Bool)) :
    ((∃ (g : (Fin r → Bool) → (Fin m → Bool)) (π : (Fin len → Bool) → (Fin r → Bool)),
        ∀ u, F u = g (π u)) →
      (Finset.univ.image F).card ≤ 2 ^ r ∧
      (r < m → ∃ a : Fin m → Bool, ∀ u, F u ≠ a)) ∧
    (∀ (a : Fin m → Bool) (gain : ℕ),
      0 < (Finset.univ.filter fun u => F u = a).card →
      (Finset.univ.filter fun u => F u = a).card * gain ≤ 2 ^ len →
      ∀ w : List Bool, lo + len ≤ w.length →
        F (fun i : Fin len => w.getD (lo + i.1) false) = a →
        (gain : ℚ) ≤ condEventMartingale lo len (fun u => decide (F u = a)) w) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, π, hfac⟩
    have hsub : Finset.univ.image F ⊆ Finset.univ.image g := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      exact Finset.mem_image.mpr ⟨π u, Finset.mem_univ _, (hfac u).symm⟩
    have hcard : (Finset.univ.image F).card ≤ 2 ^ r := by
      calc (Finset.univ.image F).card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_image_le
        _ = 2 ^ r := by simp
    refine ⟨hcard, fun hrm => ?_⟩
    have hlt : (Finset.univ.image F).card < (Finset.univ : Finset (Fin m → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact lt_of_le_of_lt hcard (Nat.pow_lt_pow_right (by omega) hrm)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, fun u hu => ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)⟩
  · intro a gain hpos hbound w hw hFw
    let u0 : Fin len → Bool := fun i => w.getD (lo + i.1) false
    have htot_eq : (Finset.univ.filter fun u : Fin len → Bool => decide (F u = a) = true) =
        Finset.univ.filter fun u => F u = a := by ext u; simp
    have hcnt1 : condEventCount lo len (fun u => decide (F u = a)) w = 1 := by
      unfold condEventCount
      have heq : (Finset.univ.filter fun u : Fin len → Bool =>
          decide (F u = a) = true ∧ ∀ i : Fin len, lo + i.1 < w.length →
            u i = w.getD (lo + i.1) false) = {u0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq]
        constructor
        · rintro ⟨_, hall⟩; funext i; exact hall i (by omega)
        · rintro rfl; exact ⟨hFw, fun _ _ => rfl⟩
      rw [heq, Finset.card_singleton]
    unfold condEventMartingale; dsimp only
    rw [htot_eq, ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      show min w.length (lo + len) - lo = len by omega, hcnt1]
    simp only [Nat.cast_one, mul_one]
    have hposq : (0 : ℚ) < ((Finset.univ.filter fun u => F u = a).card : ℚ) := Nat.cast_pos.mpr hpos
    rw [le_div_iff₀ hposq]
    have hb : ((Finset.univ.filter fun u => F u = a).card : ℚ) * (gain : ℚ) ≤ (2 : ℚ) ^ len := by
      exact_mod_cast hbound
    linarith

end PNP.BvM99MeasureAndQueryHardnessCore
