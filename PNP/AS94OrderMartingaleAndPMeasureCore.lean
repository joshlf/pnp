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
# Allender–Strauss (1994) Core: Rational Martingales, Dependency Sets, and `P`-Measure

This module builds the foundational measure-theoretic and complexity-theoretic infrastructure for
Eric Allender and Martin Strauss, *"Measure on Small Complexity Classes, with Applications for
BPP"*, *Proceedings of the 35th Annual Symposium on Foundations of Computer Science (FOCS '94)*,
pp. 807–818, IEEE Computer Society, 1994 (`doi:10.1109/sfcs.1994.365713`).

## Contents

1. **Length-Lexicographic Binary Words (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `Oracle := Word → Bool`.
   - Exact length-monotone bijection `wordToNat` / `natToWord` ordering `{0,1}*` in standard
     length-lexicographic order (`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false,false] ↦ 3`, …),
     together with `nextWord`, `zerosWord`, `wordsOfLen`, and characteristic prefixes `charPrefix`.
2. **Pure-`ℚ` Martingales, Conservation, and Doob/Ville Prefix Inequality (`Section 2`):**
   - `RatMartingale := List Bool → ℚ`, `IsMartingale`, `IsSuperMartingale`, `Succeeds`.
   - Exact Kraft–Kolmogorov conservation law (`kraft_conservation`, `kraft_supermartingale_le`,
     `kraft_conservation_list`) and the maximal Doob/Ville finite-prefix hitting inequality
     (`ville_maximal_prefix_inequality`, `ville_endpoint_inequality`).
3. **Concrete Bit-Cost-Clocked Programs (`Section 3`):**
   - First-order inductive value type `Val` (`nil`, `word`, `rat`, `pair`) with exact bit-size
     `valSize`, countable first-order program AST `WordProg` with explicit universal simulator
     instruction `simProg` (unary-clocked) and explicit surjection `decodeWordProg : ℕ → WordProg`,
     charging `valSize` on every value-constructing step (preventing exponential repeated-squaring
     or DAG-doubling blowups).
   - Operational evaluator `evalProg` with fuel shift/monotonicity (`evalProg_shift_mutual`,
     `evalProg_mono`), trace-agreement invariance (`evalProg_oracle_congr`), oracle-free
     independence (`evalProg_oracleFree_indep`), and concrete classes `InP`, `InPA`.
4. **Allender–Strauss Dependency Sets and Resource-Bounded Measures (`Section 4`):**
   - `DepSet`, `ValidDepSet` (strict length-lex precedence, prefix-monotonicity / downward closure,
     strict sorting, polynomial cardinality, and `WordProg` polynomial-time computability).
   - `PTimeMartingale`, `HasPMeasureZero`, Lutz `EMeasureMartingale` / `HasEMeasureZero`, and
     the inclusion `hasPMeasureZero_imp_hasEMeasureZero`.
5. **Rational Bit-Size Algebra and Compositional Fuel Calculus (`Section 5`):**
   - Exact base-2 log bit-size bounds (`ratMaxLog`, `ratMaxLog_add_le`, `ratMaxLog_mul_le`,
     `ratMaxLog_div_le`, `ratMaxLog_half_pow`), output-size soundness (`evalProg_valSize_le`),
     and the compositional fuel calculus (`RunsIn`, `runsIn_var`, `runsIn_prim`, `runsIn_mkPair`,
     `runsIn_ite`, `runsIn_letIn`, `runsIn_query`, `runsIn_call`, `runsIn_simProg`,
     `runsIn_repeatW`).
-/

set_option autoImplicit false

namespace PNP.AS94OrderMartingaleAndPMeasureCore

open scoped BigOperators

/-! ## Section 1: Length-Lexicographic Binary Words and Characteristic Prefixes -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language represented as its characteristic function `{0,1}* → Bool`. -/
abbrev Lang := Word → Bool

/-- An oracle over binary query strings `{0,1}* → Bool`. -/
abbrev Oracle := Word → Bool

/-- Standard length-lexicographic bijective base-2 encoding of `{0,1}*` onto `ℕ`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, `[false, true] ↦ 4`, …. -/
def wordToNat (w : Word) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- Appending a single bit updates `wordToNat` by `2 * wordToNat w + (1 or 2)`. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 2 else 1 := by
  simp [wordToNat, List.foldl_append]

/-- `wordToNat [] = 0`. -/
@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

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
theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact natToWord_zero
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton]
    cases b with
    | false =>
      have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w) % 2 = 0 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, natToWord_succ, hdiv, hmod, ih]
      rfl
    | true =>
      have h1 : 2 * wordToNat w + 2 = (2 * wordToNat w + 1) + 1 := by omega
      have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w + 1) % 2 = 1 := by omega
      simp only [↓reduceIte, h1, natToWord_succ, hdiv, hmod, ih]
      rfl

/-- Encoding after decoding recovers the original natural number. -/
theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToWord_zero]
    | succ m =>
      rw [natToWord_succ, wordToNat_append_singleton, ih (m / 2) (by omega)]
      by_cases h : m % 2 = 1
      · simp [h]; omega
      · have h0 : m % 2 = 0 := by omega
        simp [h0]; omega

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro w₁ w₂ h
  have := congrArg natToWord h
  rwa [natToWord_wordToNat, natToWord_wordToNat] at this

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := by
  intro n₁ n₂ h
  have := congrArg wordToNat h
  rwa [wordToNat_natToWord, wordToNat_natToWord] at this

/-- Exact length-range bounds: `2^|w| - 1 ≤ wordToNat w < 2^(|w| + 1) - 1`. -/
theorem wordToNat_bounds (w : Word) :
    2 ^ w.length - 1 ≤ wordToNat w ∧ wordToNat w < 2 ^ (w.length + 1) - 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton]
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    have hpow1 : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by ring
    have hpow2 : 2 ^ (w.length + 1 + 1) = 2 * 2 ^ (w.length + 1) := by ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Shorter words strictly precede longer words in length-lexicographic order. -/
theorem wordToNat_length_lt {w₁ w₂ : Word} (h : w₁.length < w₂.length) :
    wordToNat w₁ < wordToNat w₂ := by
  have hb₁ := (wordToNat_bounds w₁).2
  have hb₂ := (wordToNat_bounds w₂).1
  have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length :=
    Nat.pow_le_pow_right (by omega) h
  omega

/-- Length is monotone with respect to length-lexicographic index. -/
theorem length_le_of_wordToNat_le {w₁ w₂ : Word} (h : wordToNat w₁ ≤ wordToNat w₂) :
    w₁.length ≤ w₂.length := by
  by_contra hlt
  exact absurd (wordToNat_length_lt (Nat.lt_of_not_ge hlt)) (Nat.not_lt.mpr h)

/-- All-`false` binary word of length `n`. -/
def zerosWord (n : ℕ) : Word := List.replicate n false

/-- Length of `zerosWord n` is `n`. -/
@[simp] theorem zerosWord_length (n : ℕ) : (zerosWord n).length = n :=
  List.length_replicate

/-- `zerosWord n` is the first word of length `n`, at index `2^n - 1`. -/
theorem wordToNat_zerosWord (n : ℕ) : wordToNat (zerosWord n) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq : zerosWord (n + 1) = zerosWord n ++ [false] := by
      simp [zerosWord, List.replicate_succ']
    rw [heq, wordToNat_append_singleton, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Successor word in length-lexicographic order. -/
def nextWord (w : Word) : Word := natToWord (wordToNat w + 1)

/-- Predecessor word in length-lexicographic order (`[]` maps to `[]`). -/
def prevWord (w : Word) : Word := natToWord (wordToNat w - 1)

/-- `wordToNat (nextWord w) = wordToNat w + 1`. -/
@[simp] theorem wordToNat_nextWord (w : Word) : wordToNat (nextWord w) = wordToNat w + 1 :=
  wordToNat_natToWord _

/-- `nextWord` increases length by at most `1`. -/
theorem nextWord_length_le (w : Word) : (nextWord w).length ≤ w.length + 1 := by
  have hb := wordToNat_bounds (nextWord w)
  have hbw := wordToNat_bounds w
  rw [wordToNat_nextWord] at hb
  by_contra hgt
  have hge : w.length + 2 ≤ (nextWord w).length := by omega
  have hpow : 2 ^ (w.length + 2) ≤ 2 ^ (nextWord w).length :=
    Nat.pow_le_pow_right (by omega) hge
  have hpow2 : 2 ^ (w.length + 2) = 2 * 2 ^ (w.length + 1) := by ring
  have hpos : 1 ≤ 2 ^ (w.length + 1) := Nat.one_le_two_pow
  omega

/-- The length of `natToWord i` is at most `n` iff `i < 2^(n + 1) - 1`. -/
theorem natToWord_length_le_iff (i n : ℕ) :
    (natToWord i).length ≤ n ↔ i < 2 ^ (n + 1) - 1 := by
  have hb := wordToNat_bounds (natToWord i)
  rw [wordToNat_natToWord] at hb
  constructor
  · intro hle
    have hpow : 2 ^ ((natToWord i).length + 1) ≤ 2 ^ (n + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hle)
    omega
  · intro hlt
    by_contra hgt
    have hge : n + 1 ≤ (natToWord i).length := by omega
    have hpow : 2 ^ (n + 1) ≤ 2 ^ (natToWord i).length :=
      Nat.pow_le_pow_right (by omega) hge
    omega

/-- The length of `natToWord i` is at least `k` iff `2^k - 1 ≤ i`. -/
theorem natToWord_length_ge_iff (i k : ℕ) :
    k ≤ (natToWord i).length ↔ 2 ^ k - 1 ≤ i := by
  have hb := wordToNat_bounds (natToWord i)
  rw [wordToNat_natToWord] at hb
  constructor
  · intro hle
    have hpow : 2 ^ k ≤ 2 ^ (natToWord i).length := Nat.pow_le_pow_right (by omega) hle
    omega
  · intro hge
    by_contra hlt
    have hle : (natToWord i).length + 1 ≤ k := by omega
    have hpow : 2 ^ ((natToWord i).length + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    omega

/-- Exact list of all `2^n` binary words of length `n` in lexicographic order. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has exact length `2^n`. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLen, ih, pow_succ, two_mul, mul_comm]

/-- A word belongs to `wordsOfLen n` iff its length is `n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    rw [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

/-- The `m`-bit characteristic prefix of a language `L` in length-lexicographic order. -/
def charPrefix (L : Lang) (m : ℕ) : List Bool :=
  List.ofFn (fun i : Fin m => L (natToWord i.val))

/-- Length of `charPrefix L m` is `m`. -/
@[simp] theorem charPrefix_length (L : Lang) (m : ℕ) : (charPrefix L m).length = m :=
  List.length_ofFn

/-- `charPrefix L 0 = []`. -/
@[simp] theorem charPrefix_zero (L : Lang) : charPrefix L 0 = [] := rfl

/-- Indexing into `charPrefix L m` at `i < m` recovers `L (natToWord i)`. -/
theorem charPrefix_getElem (L : Lang) (m i : ℕ) (hi : i < (charPrefix L m).length) :
    (charPrefix L m)[i] = L (natToWord i) := by
  simp only [charPrefix, List.getElem_ofFn]

/-- Extending `charPrefix L m` by one bit appends `L (natToWord m)`. -/
theorem charPrefix_succ (L : Lang) (m : ℕ) :
    charPrefix L (m + 1) = charPrefix L m ++ [L (natToWord m)] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    by_cases hlt : i < m
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [charPrefix, List.getElem_ofFn]
    · have heq : i = m := by simp only [charPrefix_length] at hi₁; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [charPrefix, List.getElem_ofFn, List.length_ofFn, Nat.sub_self,
        List.getElem_singleton]

/-- Taking the first `k ≤ m` bits of `charPrefix L m` yields `charPrefix L k`. -/
theorem charPrefix_take (L : Lang) {k m : ℕ} (hkm : k ≤ m) :
    (charPrefix L m).take k = charPrefix L k := by
  apply List.ext_getElem
  · simp [hkm]
  · intro i hi₁ hi₂
    simp only [charPrefix, List.getElem_take, List.getElem_ofFn]

/-- Two languages agreeing on all words with `wordToNat y < m` have identical `charPrefix` of
length `m`. -/
theorem charPrefix_congr {L₁ L₂ : Lang} {m : ℕ}
    (h : ∀ y : Word, wordToNat y < m → L₁ y = L₂ y) :
    charPrefix L₁ m = charPrefix L₂ m := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [charPrefix_length] at hi₁
    simp only [charPrefix, List.getElem_ofFn]
    exact h (natToWord i) (by rwa [wordToNat_natToWord])

/-- Characteristic prefix of `Function.update L x b` at `wordToNat x + 1` equals
`charPrefix L (wordToNat x) ++ [b]`. -/
theorem charPrefix_update_next (L : Lang) (x : Word) (b : Bool) :
    charPrefix (Function.update L x b) (wordToNat x + 1) =
      charPrefix L (wordToNat x) ++ [b] := by
  rw [charPrefix_succ, natToWord_wordToNat, Function.update_self]
  congr 1
  apply charPrefix_congr
  intro y hy
  have hne : y ≠ x := fun heq => by subst heq; omega
  exact Function.update_of_ne hne b L

/-- Language induced by a finite characteristic prefix `w` (defaulting to `false` beyond `|w|`). -/
def prefixLang (w : List Bool) : Lang :=
  fun x => w.getD (wordToNat x) false

/-- `charPrefix (prefixLang w) w.length = w`. -/
@[simp] theorem charPrefix_prefixLang (w : List Bool) :
    charPrefix (prefixLang w) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [charPrefix_length] at hi₁
    simp [charPrefix, prefixLang, wordToNat_natToWord]

/-! ## Section 2: Pure-`ℚ` Martingales, Conservation, and Doob/Ville Prefix Inequality -/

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

/-- Pointwise sum of two supermartingales is a supermartingale. -/
theorem isSuperMartingale_add {d₁ d₂ : RatMartingale}
    (h₁ : IsSuperMartingale d₁) (h₂ : IsSuperMartingale d₂) :
    IsSuperMartingale (fun w => d₁ w + d₂ w) :=
  ⟨fun w => add_nonneg (h₁.1 w) (h₂.1 w), fun w => by linarith [h₁.2 w, h₂.2 w]⟩

/-- Non-negative rational scalar multiple of a supermartingale is a supermartingale. -/
theorem isSuperMartingale_smul {c : ℚ} (hc : 0 ≤ c) {d : RatMartingale}
    (hd : IsSuperMartingale d) :
    IsSuperMartingale (fun w => c * d w) :=
  ⟨fun w => mul_nonneg hc (hd.1 w), fun w => by
    have h := mul_le_mul_of_nonneg_left (hd.2 w) hc
    linarith⟩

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

/-- Every supermartingale grows by at most a factor of `2^|u|` over extension `u`. -/
theorem isSuperMartingale_append_le_pow {d : RatMartingale} (hd : IsSuperMartingale d)
    (w u : List Bool) : d (w ++ u) ≤ (2 : ℚ) ^ u.length * d w := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc, List.length_append, List.length_singleton, pow_succ]
    have hstep := isSuperMartingale_step_le_two_mul hd (w ++ u) b
    linarith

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

/-- **Kraft–Kolmogorov Conservation Law (`kraft_conservation`):**
For every exact rational martingale `d`, prefix `w`, and block length `n`,
`∑_{x ∈ {0,1}^n} d (w ++ x) = 2^n · d w`. -/
theorem kraft_conservation {d : RatMartingale} (hd : IsMartingale d)
    (w : List Bool) (n : ℕ) :
    ∑ x : Fin n → Bool, d (w ++ List.ofFn x) = (2 : ℚ) ^ n * d w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [sum_fin_succ_bool]
    simp_rw [append_ofFn_cons]
    rw [ih (w ++ [false]), ih (w ++ [true])]
    have hfair := hd.2 w
    calc (2 : ℚ) ^ n * d (w ++ [false]) + (2 : ℚ) ^ n * d (w ++ [true])
        = (2 : ℚ) ^ n * (d (w ++ [false]) + d (w ++ [true])) := by ring
      _ = (2 : ℚ) ^ n * (2 * d w) := by rw [hfair]
      _ = (2 : ℚ) ^ (n + 1) * d w := by rw [pow_succ]; ring

/-- **Kraft–Kolmogorov Supermartingale Conservation (`kraft_supermartingale_le`):**
For every rational supermartingale `d`, `∑_{x ∈ {0,1}^n} d (w ++ x) ≤ 2^n · d w`. -/
theorem kraft_supermartingale_le {d : RatMartingale} (hd : IsSuperMartingale d)
    (w : List Bool) (n : ℕ) :
    ∑ x : Fin n → Bool, d (w ++ List.ofFn x) ≤ (2 : ℚ) ^ n * d w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [sum_fin_succ_bool]
    simp_rw [append_ofFn_cons]
    have h0 := ih (w ++ [false])
    have h1 := ih (w ++ [true])
    have hfair := hd.2 w
    have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
    calc (∑ y : Fin n → Bool, d ((w ++ [false]) ++ List.ofFn y)) +
            (∑ y : Fin n → Bool, d ((w ++ [true]) ++ List.ofFn y))
        ≤ (2 : ℚ) ^ n * d (w ++ [false]) + (2 : ℚ) ^ n * d (w ++ [true]) := add_le_add h0 h1
      _ = (2 : ℚ) ^ n * (d (w ++ [false]) + d (w ++ [true])) := by ring
      _ ≤ (2 : ℚ) ^ n * (2 * d w) := mul_le_mul_of_nonneg_left hfair hpow_nn
      _ = (2 : ℚ) ^ (n + 1) * d w := by rw [pow_succ]; ring

/-- List-level Kraft–Kolmogorov conservation over `wordsOfLen n`. -/
theorem kraft_conservation_list {d : RatMartingale} (hd : IsMartingale d)
    (w : List Bool) (n : ℕ) :
    ((wordsOfLen n).map (fun x => d (w ++ x))).sum = (2 : ℚ) ^ n * d w := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map]
    have hf : ((wordsOfLen n).map (fun x => d (w ++ (false :: x)))).sum =
        ((wordsOfLen n).map (fun x => d ((w ++ [false]) ++ x))).sum := by
      congr 1; apply List.map_congr_left; intro x _; simp [List.append_assoc]
    have ht : ((wordsOfLen n).map (fun x => d (w ++ (true :: x)))).sum =
        ((wordsOfLen n).map (fun x => d ((w ++ [true]) ++ x))).sum := by
      congr 1; apply List.map_congr_left; intro x _; simp [List.append_assoc]
    change ((wordsOfLen n).map (fun x => d (w ++ (false :: x)))).sum +
        ((wordsOfLen n).map (fun x => d (w ++ (true :: x)))).sum = _
    rw [hf, ht, ih (w ++ [false]), ih (w ++ [true])]
    have hfair := hd.2 w
    calc (2 : ℚ) ^ n * d (w ++ [false]) + (2 : ℚ) ^ n * d (w ++ [true])
        = (2 : ℚ) ^ n * (d (w ++ [false]) + d (w ++ [true])) := by ring
      _ = (2 : ℚ) ^ n * (2 * d w) := by rw [hfair]
      _ = (2 : ℚ) ^ (n + 1) * d w := by rw [pow_succ]; ring

/-- Auxiliary cardinality splitting for predicates on `Fin (n + 1) → Bool`. -/
private theorem card_filter_fin_succ_bool (n : ℕ) (p : (Fin (n + 1) → Bool) → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun y : Fin n → Bool => p (Fin.cons false y))).card +
      (Finset.univ.filter (fun y : Fin n → Bool => p (Fin.cons true y))).card := by
  have h1 : ∀ (q : (Fin (n + 1) → Bool) → Prop) [DecidablePred q],
      (Finset.univ.filter q).card = ∑ x : Fin (n + 1) → Bool, if q x then 1 else 0 := by
    intro q _; simp [Finset.sum_boole]
  rw [h1 p, sum_fin_succ_bool]
  simp [Finset.sum_boole]

/-- **Doob / Ville Maximal Finite Prefix Inequality (`ville_maximal_prefix_inequality`):**
For any rational supermartingale `d`, threshold `k > 0`, prefix `w`, and horizon `n`, the number
of length-`n` extensions `x` along which `d` EVER reaches capital `≥ k` at some intermediate
prefix `j ≤ n` is at most `2^n · d w / k`. -/
theorem ville_maximal_prefix_inequality {d : RatMartingale} (hd : IsSuperMartingale d)
    {k : ℚ} (hk : 0 < k) (w : List Bool) (n : ℕ) :
    ((Finset.univ.filter (fun x : Fin n → Bool =>
      ∃ j : Fin (n + 1), k ≤ d (w ++ (List.ofFn x).take j.val))).card : ℚ) ≤
      (2 : ℚ) ^ n * d w / k := by
  induction n generalizing w with
  | zero =>
    by_cases hw : k ≤ d w
    · have hcard : (Finset.univ.filter (fun x : Fin 0 → Bool =>
          ∃ j : Fin 1, k ≤ d (w ++ (List.ofFn x).take j.val))).card ≤ 1 := by
        calc _ ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 1 := by simp
      have h1 : (1 : ℚ) ≤ d w / k := (one_le_div hk).mpr hw
      have hle : ((Finset.univ.filter (fun x : Fin 0 → Bool =>
          ∃ j : Fin 1, k ≤ d (w ++ (List.ofFn x).take j.val))).card : ℚ) ≤ 1 := by
        exact_mod_cast hcard
      simpa using le_trans hle h1
    · have hemp : Finset.univ.filter (fun x : Fin 0 → Bool =>
          ∃ j : Fin 1, k ≤ d (w ++ (List.ofFn x).take j.val)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨j, hj⟩
        have hj0 : j.val = 0 := by omega
        rw [hj0] at hj
        simp at hj
        exact hw hj
      rw [hemp]; simp; exact div_nonneg (hd.1 w) hk.le
  | succ n ih =>
    by_cases hw : k ≤ d w
    · have hcard : (Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
          ∃ j : Fin (n + 2), k ≤ d (w ++ (List.ofFn x).take j.val))).card ≤ 2 ^ (n + 1) := by
        calc _ ≤ (Finset.univ : Finset (Fin (n + 1) → Bool)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ (n + 1) := by simp
      have hq : ((Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
          ∃ j : Fin (n + 2), k ≤ d (w ++ (List.ofFn x).take j.val))).card : ℚ) ≤
          (2 : ℚ) ^ (n + 1) := by exact_mod_cast hcard
      have h1 : (1 : ℚ) ≤ d w / k := (one_le_div hk).mpr hw
      have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ (n + 1) := by positivity
      calc _ ≤ (2 : ℚ) ^ (n + 1) * 1 := by simpa using hq
        _ ≤ (2 : ℚ) ^ (n + 1) * (d w / k) := mul_le_mul_of_nonneg_left h1 hpow_nn
        _ = (2 : ℚ) ^ (n + 1) * d w / k := by ring
    · rw [card_filter_fin_succ_bool]
      have hred : ∀ (b : Bool),
          (Finset.univ.filter (fun y : Fin n → Bool =>
            ∃ j : Fin (n + 2), k ≤ d (w ++ (List.ofFn (Fin.cons b y)).take j.val))).card =
          (Finset.univ.filter (fun y : Fin n → Bool =>
            ∃ j : Fin (n + 1), k ≤ d ((w ++ [b]) ++ (List.ofFn y).take j.val))).card := by
        intro b
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · simp [hj0] at hj; exact absurd hj hw
          · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
            have htake : (List.ofFn (Fin.cons b y)).take j.val =
                b :: (List.ofFn y).take (j.val - 1) := by
              rw [List.ofFn_succ]
              cases h : j.val with
              | zero => omega
              | succ m => simp
            rw [htake] at hj
            simpa [List.append_assoc] using hj
        · rintro ⟨j, hj⟩
          refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
          rw [List.ofFn_succ, List.take_succ_cons]
          simpa [List.append_assoc] using hj
      rw [hred false, hred true, Nat.cast_add]
      have hf := ih (w ++ [false])
      have ht := ih (w ++ [true])
      have hfair := hd.2 w
      have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
      calc _ ≤ (2 : ℚ) ^ n * d (w ++ [false]) / k + (2 : ℚ) ^ n * d (w ++ [true]) / k :=
            add_le_add hf ht
        _ = (2 : ℚ) ^ n * (d (w ++ [false]) + d (w ++ [true])) / k := by ring
        _ ≤ (2 : ℚ) ^ n * (2 * d w) / k := by
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hfair hpow_nn
            · exact hk.le
        _ = (2 : ℚ) ^ (n + 1) * d w / k := by rw [pow_succ]; ring

/-- **Endpoint Ville / Markov Inequality (`ville_endpoint_inequality`):**
At most `2^n · d w / k` extensions of length `n` end with capital `≥ k`. -/
theorem ville_endpoint_inequality {d : RatMartingale} (hd : IsSuperMartingale d)
    {k : ℚ} (hk : 0 < k) (w : List Bool) (n : ℕ) :
    ((Finset.univ.filter (fun x : Fin n → Bool => k ≤ d (w ++ List.ofFn x))).card : ℚ) ≤
      (2 : ℚ) ^ n * d w / k := by
  have hsub : Finset.univ.filter (fun x : Fin n → Bool => k ≤ d (w ++ List.ofFn x)) ⊆
      Finset.univ.filter (fun x : Fin n → Bool =>
        ∃ j : Fin (n + 1), k ≤ d (w ++ (List.ofFn x).take j.val)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
    simpa [List.take_of_length_le] using hx
  have hle : ((Finset.univ.filter (fun x : Fin n → Bool => k ≤ d (w ++ List.ofFn x))).card : ℚ) ≤
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        ∃ j : Fin (n + 1), k ≤ d (w ++ (List.ofFn x).take j.val))).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle (ville_maximal_prefix_inequality hd hk w n)

/-! ## Section 3: Concrete Bit-Cost-Clocked `WordProg` Model, `InP`, and `InPA` -/

/-- First-order runtime values for concrete clocked programs: unit/nil, binary words,
exact rationals, and pairs (encoding lists and lookup tables without delimiter ambiguity). -/
inductive Val : Type where
  | nil : Val
  | word (w : Word) : Val
  | rat (q : ℚ) : Val
  | pair (a b : Val) : Val
  deriving DecidableEq

/-- Exact bit-length measure of a rational number `q` (`≥ 2`). -/
def ratSize (q : ℚ) : ℕ :=
  Nat.log 2 (q.num.natAbs + 1) + Nat.log 2 (q.den + 1) + 2

/-- Bit-cost size measure of a `Val`, always at least `1`. -/
def valSize : Val → ℕ
  | .nil => 1
  | .word w => w.length + 1
  | .rat q => ratSize q
  | .pair a b => valSize a + valSize b + 1

/-- Every `Val` has positive bit-cost size (`≥ 1`). -/
theorem one_le_valSize : ∀ v : Val, 1 ≤ valSize v
  | .nil => le_refl 1
  | .word _ => by simp [valSize]
  | .rat _ => by simp [valSize, ratSize]
  | .pair a _ => by have h := one_le_valSize a; simp only [valSize]; omega

/-- Canonical encoding of a Boolean as a `Val` (`true ↦ .word [true]`, `false ↦ .nil`). -/
def boolVal (b : Bool) : Val := if b then .word [true] else .nil

/-- Canonical Boolean interpretation of a `Val` (`.nil ↦ false`, all other values `↦ true`). -/
def valIsTrue : Val → Bool
  | .nil => false
  | _ => true

/-- `valIsTrue (boolVal b) = b`. -/
@[simp] theorem valIsTrue_boolVal (b : Bool) : valIsTrue (boolVal b) = b := by
  cases b <;> rfl

/-- Every `boolVal` has bit-size at most `2`. -/
theorem valSize_boolVal_le (b : Bool) : valSize (boolVal b) ≤ 2 := by
  cases b <;> simp [boolVal, valSize]

/-- Extract the underlying `Word` of a `Val` (`[]` for non-words). -/
def valToWord : Val → Word
  | .word w => w
  | _ => []

/-- Extract the underlying `ℚ` of a `Val` (`0` for non-rationals). -/
def valToRat : Val → ℚ
  | .rat q => q
  | _ => 0

/-- Right-nested pair encoding of a `List Word` as a `Val`. -/
def encodeWordList : List Word → Val
  | [] => .nil
  | w :: ws => .pair (.word w) (encodeWordList ws)

/-- Inverse decoding of a right-nested `Val` pair list into `List Word`. -/
def decodeWordList : Val → List Word
  | .pair (.word w) rest => w :: decodeWordList rest
  | _ => []

/-- `decodeWordList` inverts `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList : ∀ ws : List Word,
    decodeWordList (encodeWordList ws) = ws
  | [] => rfl
  | w :: ws => by simp [encodeWordList, decodeWordList, decodeWordList_encodeWordList ws]

/-- Length of a right-nested `Val.pair` spine. -/
def pairListLen : Val → ℕ
  | .pair _ rest => pairListLen rest + 1
  | _ => 0

/-- Right-nested pair encoding of a finite lookup table `List (Word × Bool)`. -/
def encodeTable : List (Word × Bool) → Val
  | [] => .nil
  | (w, b) :: rest => .pair (.pair (.word w) (boolVal b)) (encodeTable rest)

/-- Inverse decoding of a right-nested `Val` lookup table into `List (Word × Bool)`. -/
def decodeTable : Val → List (Word × Bool)
  | .pair (.pair (.word w) bv) rest => (w, valIsTrue bv) :: decodeTable rest
  | _ => []

/-- `decodeTable` inverts `encodeTable`. -/
@[simp] theorem decodeTable_encodeTable : ∀ tbl : List (Word × Bool),
    decodeTable (encodeTable tbl) = tbl
  | [] => rfl
  | (w, b) :: rest => by simp [encodeTable, decodeTable, decodeTable_encodeTable rest]

/-- Reference lookup on a finite `Word × Bool` table (returning `false` when absent). -/
def lookupTable (tbl : List (Word × Bool)) (q : Word) : Bool :=
  match tbl.find? (fun p => p.1 == q) with
  | some (_, b) => b
  | none => false

/-- Linear-time merge of two `wordToNat`-sorted word lists with deduplication. -/
def mergeSortedWords : List Word → List Word → List Word
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if wordToNat x < wordToNat y then x :: mergeSortedWords xs (y :: ys)
      else if wordToNat y < wordToNat x then y :: mergeSortedWords (x :: xs) ys
      else x :: mergeSortedWords xs ys

/-- Bit-doubling map used for linear-length self-delimiting word encodings. -/
def doubleWordBits : Word → Word
  | [] => []
  | b :: rest => b :: b :: doubleWordBits rest

/-- Total primitive operations in the bit-cost-clocked `WordProg` AST.
Every operation has linear/polynomial bit-complexity and charges `primCost` fuel. -/
inductive PrimOp : Type where
  | consFalse | consTrue | tailWord | headWord
  | fst | snd | nextW | prevW | toWord | wordLenUnary | listLenUnary
  | eqVal | ltWord | leWord | concatWord
  | ratAdd | ratSub | ratMul | ratDiv | ratLe
  | tableLookup | mergeWordLists | unpairLeft | unpairRight | doubleBits
  deriving DecidableEq

/-- Total evaluation of a primitive operation on a single `Val` argument. -/
def evalPrim (op : PrimOp) (v : Val) : Val :=
  match op with
  | .consFalse => .word (false :: valToWord v)
  | .consTrue => .word (true :: valToWord v)
  | .tailWord => .word (valToWord v).tail
  | .headWord => match valToWord v with | [] => .nil | b :: _ => .word [b]
  | .fst => match v with | .pair a _ => a | _ => .nil
  | .snd => match v with | .pair _ b => b | _ => .nil
  | .nextW => .word (nextWord (valToWord v))
  | .prevW => .word (prevWord (valToWord v))
  | .toWord => .word (valToWord v)
  | .wordLenUnary => .word (zerosWord (valToWord v).length)
  | .listLenUnary => .word (zerosWord (pairListLen v))
  | .eqVal => match v with | .pair a b => boolVal (decide (a = b)) | _ => .nil
  | .ltWord => match v with
      | .pair a b => boolVal (decide (wordToNat (valToWord a) < wordToNat (valToWord b)))
      | _ => .nil
  | .leWord => match v with
      | .pair a b => boolVal (decide (wordToNat (valToWord a) ≤ wordToNat (valToWord b)))
      | _ => .nil
  | .concatWord => match v with | .pair a b => .word (valToWord a ++ valToWord b) | _ => .nil
  | .ratAdd => match v with | .pair a b => .rat (valToRat a + valToRat b) | _ => .rat 0
  | .ratSub => match v with | .pair a b => .rat (valToRat a - valToRat b) | _ => .rat 0
  | .ratMul => match v with | .pair a b => .rat (valToRat a * valToRat b) | _ => .rat 0
  | .ratDiv => match v with | .pair a b => .rat (valToRat a / valToRat b) | _ => .rat 0
  | .ratLe => match v with
      | .pair a b => boolVal (decide (valToRat a ≤ valToRat b))
      | _ => .nil
  | .tableLookup => match v with
      | .pair tbl q => boolVal (lookupTable (decodeTable tbl) (valToWord q))
      | _ => .nil
  | .mergeWordLists => match v with
      | .pair l₁ l₂ => encodeWordList (mergeSortedWords (decodeWordList l₁) (decodeWordList l₂))
      | _ => .nil
  | .unpairLeft => .word (natToWord (Nat.unpair (wordToNat (valToWord v))).1)
  | .unpairRight => .word (natToWord (Nat.unpair (wordToNat (valToWord v))).2)
  | .doubleBits => .word (doubleWordBits (valToWord v))

/-- Bit-cost fuel charged by `evalPrim op v`: always `≥ valSize (evalPrim op v)` and,
for whole-structure scans (`listLenUnary`, `tableLookup`, `mergeWordLists`), also `≥ valSize v`. -/
def primCost (op : PrimOp) (v : Val) : ℕ :=
  match op with
  | .listLenUnary | .tableLookup | .mergeWordLists => valSize v + valSize (evalPrim op v)
  | _ => valSize (evalPrim op v)

/-- `primCost op v` is always at least `valSize (evalPrim op v)`. -/
theorem valSize_evalPrim_le_primCost (op : PrimOp) (v : Val) :
    valSize (evalPrim op v) ≤ primCost op v := by
  cases op <;> simp [primCost]

/-- `primCost op v` is always at least `1`. -/
theorem one_le_primCost (op : PrimOp) (v : Val) : 1 ≤ primCost op v :=
  le_trans (one_le_valSize _) (valSize_evalPrim_le_primCost op v)

/-- Boolean-producing primitives (`.ltWord`, `.leWord`, `.eqVal`, `.ratLe`) always have `primCost ≤ 2`. -/
theorem primCost_bool_le (v : Val) :
    primCost .ltWord v ≤ 2 ∧ primCost .leWord v ≤ 2 ∧
    primCost .eqVal v ≤ 2 ∧ primCost .ratLe v ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases v <;> simp [primCost, evalPrim, valSize_boolVal_le, valSize]

/-- Concrete 10-constructor AST for deterministic and oracle-equipped bit-cost-clocked programs.
Every value construction charges bit-cost fuel, `.query` charges `|q| + 1`, `.repeatW` iterates
`|cnt|` times on `(cnt, init)`, and `.simProg` simulates a Gödel-encoded oracle-free program
for unary budget `|budget|`, returning `.nil` on timeout or `.pair (.word [true]) res` on halt. -/
inductive WordProg : Type where
  | var (i : ℕ)
  | constVal (v : Val)
  | mkPair (e₁ e₂ : WordProg)
  | prim (op : PrimOp) (e : WordProg)
  | ite (c t e : WordProg)
  | letIn (e₁ e₂ : WordProg)
  | query (e : WordProg)
  | call (arg sub : WordProg)
  | repeatW (cntInit step : WordProg)
  | simProg (e : WordProg)
  deriving DecidableEq

/-- Zig-zag bijection `ℤ → ℕ` for Gödel numbering of rational numerators. -/
def intToNat : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Inverse zig-zag bijection `ℕ → ℤ`. -/
def natToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)

/-- `natToInt` inverts `intToNat`. -/
theorem natToInt_intToNat : ∀ z : ℤ, natToInt (intToNat z) = z
  | .ofNat n => by simp [intToNat, natToInt]
  | .negSucc n => by
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [intToNat, natToInt, hd]

/-- Encoding `ℚ → ℕ` via Cantor pairing of `(intToNat q.num, q.den)`. -/
def ratToNat (q : ℚ) : ℕ :=
  Nat.pair (intToNat q.num) q.den

/-- Inverse decoding `ℕ → ℚ`. -/
def natToRat (n : ℕ) : ℚ :=
  let p := Nat.unpair n
  (natToInt p.1 : ℚ) / (p.2 : ℚ)

/-- `natToRat` inverts `ratToNat`. -/
theorem natToRat_ratToNat (q : ℚ) : natToRat (ratToNat q) = q := by
  simp only [natToRat, ratToNat, Nat.unpair_pair, natToInt_intToNat]
  exact Rat.num_div_den q

/-- Encoding `Val → ℕ` for concrete Gödel numbering. -/
def encodeVal : Val → ℕ
  | .nil => 0
  | .word w => 4 * wordToNat w + 1
  | .rat q => 4 * ratToNat q + 2
  | .pair a b => 4 * Nat.pair (encodeVal a) (encodeVal b) + 3

/-- Inverse decoding `ℕ → Val`. -/
def decodeVal (n : ℕ) : Val :=
  if _h0 : n = 0 then .nil
  else
    match n % 4 with
    | 0 => .nil
    | 1 => .word (natToWord (n / 4))
    | 2 => .rat (natToRat (n / 4))
    | _ =>
        have _h1 := Nat.unpair_left_le (n / 4)
        have _h2 := Nat.unpair_right_le (n / 4)
        .pair (decodeVal (Nat.unpair (n / 4)).1) (decodeVal (Nat.unpair (n / 4)).2)
termination_by n
decreasing_by all_goals omega

/-- `decodeVal (encodeVal v) = v` for every runtime value `v`. -/
theorem decodeVal_encodeVal : ∀ v : Val, decodeVal (encodeVal v) = v
  | .nil => by unfold encodeVal decodeVal; simp
  | .word w => by
      unfold encodeVal; conv_lhs => unfold decodeVal
      have hm : (4 * wordToNat w + 1) % 4 = 1 := by omega
      have hd : (4 * wordToNat w + 1) / 4 = wordToNat w := by omega
      simp [hm, hd, natToWord_wordToNat]
  | .rat q => by
      unfold encodeVal; conv_lhs => unfold decodeVal
      have hm : (4 * ratToNat q + 2) % 4 = 2 := by omega
      have hd : (4 * ratToNat q + 2) / 4 = ratToNat q := by omega
      simp [hm, hd, natToRat_ratToNat]
  | .pair a b => by
      unfold encodeVal; conv_lhs => unfold decodeVal
      have hm : (4 * Nat.pair (encodeVal a) (encodeVal b) + 3) % 4 = 3 := by omega
      have hd : (4 * Nat.pair (encodeVal a) (encodeVal b) + 3) / 4 =
          Nat.pair (encodeVal a) (encodeVal b) := by omega
      simp [hm, hd, Nat.unpair_pair, decodeVal_encodeVal a, decodeVal_encodeVal b]

/-- Encoding `PrimOp → ℕ`. -/
def encodePrimOp : PrimOp → ℕ
  | .consFalse => 0 | .consTrue => 1 | .tailWord => 2 | .headWord => 3
  | .fst => 4 | .snd => 5 | .nextW => 6 | .prevW => 7 | .toWord => 8
  | .wordLenUnary => 9 | .listLenUnary => 10 | .eqVal => 11 | .ltWord => 12
  | .leWord => 13 | .concatWord => 14 | .ratAdd => 15 | .ratSub => 16
  | .ratMul => 17 | .ratDiv => 18 | .ratLe => 19 | .tableLookup => 20
  | .mergeWordLists => 21 | .unpairLeft => 22 | .unpairRight => 23 | .doubleBits => 24

/-- Decoding `ℕ → PrimOp`. -/
def decodePrimOp : ℕ → PrimOp
  | 0 => .consFalse | 1 => .consTrue | 2 => .tailWord | 3 => .headWord
  | 4 => .fst | 5 => .snd | 6 => .nextW | 7 => .prevW | 8 => .toWord
  | 9 => .wordLenUnary | 10 => .listLenUnary | 11 => .eqVal | 12 => .ltWord
  | 13 => .leWord | 14 => .concatWord | 15 => .ratAdd | 16 => .ratSub
  | 17 => .ratMul | 18 => .ratDiv | 19 => .ratLe | 20 => .tableLookup
  | 21 => .mergeWordLists | 22 => .unpairLeft | 23 => .unpairRight | _ => .doubleBits

/-- `decodePrimOp` inverts `encodePrimOp`. -/
@[simp] theorem decodePrimOp_encodePrimOp (op : PrimOp) :
    decodePrimOp (encodePrimOp op) = op := by
  cases op <;> rfl

/-- Concrete Gödel encoding `WordProg → ℕ`. -/
def encodeWordProg : WordProg → ℕ
  | .var i => 10 * i
  | .constVal v => 10 * encodeVal v + 1
  | .mkPair e₁ e₂ => 10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 2
  | .prim op e => 10 * Nat.pair (encodePrimOp op) (encodeWordProg e) + 3
  | .ite c t e =>
      10 * Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e)) + 4
  | .letIn e₁ e₂ => 10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 5
  | .query e => 10 * encodeWordProg e + 6
  | .call arg sub => 10 * Nat.pair (encodeWordProg arg) (encodeWordProg sub) + 7
  | .repeatW ci s => 10 * Nat.pair (encodeWordProg ci) (encodeWordProg s) + 8
  | .simProg e => 10 * encodeWordProg e + 9

/-- Concrete Gödel decoding `ℕ → WordProg` inverting `encodeWordProg`. -/
def decodeWordProg (n : ℕ) : WordProg :=
  if _h0 : n = 0 then .var 0
  else
    have _hq : n / 10 < n := by omega
    have _h1 := Nat.unpair_left_le (n / 10)
    have _h2 := Nat.unpair_right_le (n / 10)
    have _h21 := Nat.unpair_left_le (Nat.unpair (n / 10)).2
    have _h22 := Nat.unpair_right_le (Nat.unpair (n / 10)).2
    match n % 10 with
    | 0 => .var (n / 10)
    | 1 => .constVal (decodeVal (n / 10))
    | 2 => .mkPair (decodeWordProg (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (n / 10)).2)
    | 3 => .prim (decodePrimOp (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (n / 10)).2)
    | 4 => .ite (decodeWordProg (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (Nat.unpair (n / 10)).2).1)
        (decodeWordProg (Nat.unpair (Nat.unpair (n / 10)).2).2)
    | 5 => .letIn (decodeWordProg (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (n / 10)).2)
    | 6 => .query (decodeWordProg (n / 10))
    | 7 => .call (decodeWordProg (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (n / 10)).2)
    | 8 => .repeatW (decodeWordProg (Nat.unpair (n / 10)).1)
        (decodeWordProg (Nat.unpair (n / 10)).2)
    | _ => .simProg (decodeWordProg (n / 10))
termination_by n
decreasing_by all_goals omega

/-- `decodeWordProg (encodeWordProg p) = p` for every concrete `WordProg`. -/
theorem decodeWordProg_encodeWordProg : ∀ p : WordProg, decodeWordProg (encodeWordProg p) = p
  | .var 0 => by unfold encodeWordProg decodeWordProg; simp
  | .var (i + 1) => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show 10 * (i + 1) ≠ 0 by omega, show (10 * (i + 1)) % 10 = 0 by omega,
        show (10 * (i + 1)) / 10 = i + 1 by omega]
  | .constVal v => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * encodeVal v + 1) % 10 = 1 by omega,
        show (10 * encodeVal v + 1) / 10 = encodeVal v by omega, decodeVal_encodeVal]
  | .mkPair e₁ e₂ => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 2) % 10 = 2 by omega,
        show (10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 2) / 10 =
          Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) by omega, Nat.unpair_pair,
        decodeWordProg_encodeWordProg e₁, decodeWordProg_encodeWordProg e₂]
  | .prim op e => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodePrimOp op) (encodeWordProg e) + 3) % 10 = 3 by omega,
        show (10 * Nat.pair (encodePrimOp op) (encodeWordProg e) + 3) / 10 =
          Nat.pair (encodePrimOp op) (encodeWordProg e) by omega, Nat.unpair_pair,
        decodeWordProg_encodeWordProg e]
  | .ite c t e => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodeWordProg c)
          (Nat.pair (encodeWordProg t) (encodeWordProg e)) + 4) % 10 = 4 by omega,
        show (10 * Nat.pair (encodeWordProg c)
          (Nat.pair (encodeWordProg t) (encodeWordProg e)) + 4) / 10 =
          Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e)) by omega,
        Nat.unpair_pair, decodeWordProg_encodeWordProg c, decodeWordProg_encodeWordProg t,
        decodeWordProg_encodeWordProg e]
  | .letIn e₁ e₂ => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 5) % 10 = 5 by omega,
        show (10 * Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) + 5) / 10 =
          Nat.pair (encodeWordProg e₁) (encodeWordProg e₂) by omega, Nat.unpair_pair,
        decodeWordProg_encodeWordProg e₁, decodeWordProg_encodeWordProg e₂]
  | .query e => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * encodeWordProg e + 6) % 10 = 6 by omega,
        show (10 * encodeWordProg e + 6) / 10 = encodeWordProg e by omega,
        decodeWordProg_encodeWordProg e]
  | .call arg sub => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodeWordProg arg) (encodeWordProg sub) + 7) % 10 = 7 by omega,
        show (10 * Nat.pair (encodeWordProg arg) (encodeWordProg sub) + 7) / 10 =
          Nat.pair (encodeWordProg arg) (encodeWordProg sub) by omega, Nat.unpair_pair,
        decodeWordProg_encodeWordProg arg, decodeWordProg_encodeWordProg sub]
  | .repeatW ci s => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * Nat.pair (encodeWordProg ci) (encodeWordProg s) + 8) % 10 = 8 by omega,
        show (10 * Nat.pair (encodeWordProg ci) (encodeWordProg s) + 8) / 10 =
          Nat.pair (encodeWordProg ci) (encodeWordProg s) by omega, Nat.unpair_pair,
        decodeWordProg_encodeWordProg ci, decodeWordProg_encodeWordProg s]
  | .simProg e => by
      unfold encodeWordProg; conv_lhs => unfold decodeWordProg
      simp [show (10 * encodeWordProg e + 9) % 10 = 9 by omega,
        show (10 * encodeWordProg e + 9) / 10 = encodeWordProg e by omega,
        decodeWordProg_encodeWordProg e]

/-- Syntactic predicate verifying that a `WordProg` contains zero `.query` nodes. -/
def WordProg.isOracleFree : WordProg → Bool
  | .var _ => true
  | .constVal _ => true
  | .mkPair e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .prim _ e => e.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .letIn e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .query _ => false
  | .call arg sub => arg.isOracleFree && sub.isOracleFree
  | .repeatW ci s => ci.isOracleFree && s.isOracleFree
  | .simProg e => e.isOracleFree

/-- Helper charging `cost` fuel; fails with `none` if remaining fuel is insufficient. -/
def chargeCost (v : Val) (cost : ℕ) (tr : List Word) (rem : ℕ) :
    Option (Val × List Word × ℕ) :=
  if cost ≤ rem then some (v, tr, rem - cost) else none

/-- Constant-`false` empty oracle used to evaluate oracle-free programs. -/
def emptyOracle : Oracle := fun _ => false

/-- Maximum `valSize` of any entry in an environment list. -/
def maxEnvSize : List Val → ℕ
  | [] => 1
  | v :: vs => max (valSize v) (maxEnvSize vs)

/-- Reading from `env` yields a value of size at most `maxEnvSize env`. -/
theorem valSize_getD_le : ∀ (env : List Val) (i : ℕ),
    valSize (env.getD i .nil) ≤ maxEnvSize env
  | [], _ => by simp [maxEnvSize, valSize]
  | _ :: _, 0 => by simp [maxEnvSize]
  | _ :: vs, i + 1 => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, maxEnvSize]
      exact le_trans (valSize_getD_le vs i) (le_max_right _ _)

/-- Monadic bind on clocked `evalProg` results: threads remaining fuel capped at `cap`
and concatenates oracle query traces. -/
def evalBind (cap : ℕ) (m : Option (Val × List Word × ℕ))
    (k : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)) :
    Option (Val × List Word × ℕ) :=
  match m with
  | none => none
  | some (v₁, tr₁, f₁) =>
      match k v₁ (min f₁ cap) (min_le_right f₁ cap) with
      | none => none
      | some (v₂, tr₂, f₂) => some (v₂, tr₁ ++ tr₂, min f₂ (min f₁ cap))

/-- Destructuring lemma for `evalBind cap m k = some (v, tr, r)`. -/
theorem evalBind_eq_some {cap : ℕ} {m : Option (Val × List Word × ℕ)}
    {k : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {v : Val} {tr : List Word} {r : ℕ}
    (h : evalBind cap m k = some (v, tr, r)) :
    ∃ v₁ tr₁ f₁ tr₂ f₂, m = some (v₁, tr₁, f₁) ∧
      k v₁ (min f₁ cap) (min_le_right f₁ cap) = some (v, tr₂, f₂) ∧
      tr = tr₁ ++ tr₂ ∧ r = min f₂ (min f₁ cap) := by
  unfold evalBind at h
  cases hm : m with
  | none => rw [hm] at h; cases h
  | some res1 =>
      rcases res1 with ⟨v₁, tr₁, f₁⟩; rw [hm] at h; dsimp only at h
      cases hk : k v₁ (min f₁ cap) (min_le_right f₁ cap) with
      | none => rw [hk] at h; cases h
      | some res2 =>
          rcases res2 with ⟨v₂, tr₂, f₂⟩; rw [hk] at h; dsimp only at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨v₁, tr₁, f₁, tr₂, f₂, rfl, hk, rfl, rfl⟩

/-- Introduction lemma for `evalBind cap m k` when both stages succeed within their caps. -/
theorem evalBind_some_intro {cap : ℕ} {m : Option (Val × List Word × ℕ)}
    {k : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {v₁ v₂ : Val} {tr₁ tr₂ : List Word} {f₁ f₂ : ℕ}
    (hm : m = some (v₁, tr₁, f₁)) (hf₁ : f₁ ≤ cap)
    (hk : k v₁ f₁ hf₁ = some (v₂, tr₂, f₂)) (hf₂ : f₂ ≤ f₁) :
    evalBind cap m k = some (v₂, tr₁ ++ tr₂, f₂) := by
  unfold evalBind
  rw [hm]; dsimp only
  have hmin : min f₁ cap = f₁ := min_eq_left hf₁
  have hk' : k v₁ (min f₁ cap) (min_le_right f₁ cap) = some (v₂, tr₂, f₂) := by
    have : ∀ (a : ℕ) (ha : a ≤ cap) (heq : a = f₁), k v₁ a ha = some (v₂, tr₂, f₂) := by
      rintro _ _ rfl; exact hk
    exact this (min f₁ cap) (min_le_right f₁ cap) hmin
  rw [hk']; dsimp only; rw [hmin, min_eq_left hf₂]

/-- `evalBind cap m k` never returns remaining fuel exceeding `cap`. -/
theorem evalBind_rem_le {cap : ℕ} {m : Option (Val × List Word × ℕ)}
    {k : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {v : Val} {tr : List Word} {r : ℕ}
    (h : evalBind cap m k = some (v, tr, r)) : r ≤ cap := by
  rcases evalBind_eq_some h with ⟨_, _, _, _, _, _, _, _, rfl⟩
  exact le_trans (min_le_right _ _) (min_le_right _ _)

mutual
/-- Concrete bit-cost-clocked operational evaluator for `WordProg`.
Returns `(value, oracle_query_trace, remaining_fuel)` or `none` on timeout. -/
def evalProg (A : Oracle) : ℕ → List Val → WordProg → Option (Val × List Word × ℕ)
  | 0, _, _ => none
  | fuel + 1, env, .var i => some (env.getD i .nil, [], fuel)
  | fuel + 1, _, .constVal v => chargeCost v (valSize v) [] fuel
  | fuel + 1, env, .mkPair e₁ e₂ =>
      evalBind fuel (evalProg A fuel env e₁) fun v₁ rem₁ _ =>
        evalBind rem₁ (evalProg A rem₁ env e₂) fun v₂ rem₂ _ =>
          chargeCost (.pair v₁ v₂) (valSize (.pair v₁ v₂)) [] rem₂
  | fuel + 1, env, .prim op e =>
      evalBind fuel (evalProg A fuel env e) fun v rem _ =>
        chargeCost (evalPrim op v) (primCost op v) [] rem
  | fuel + 1, env, .ite c t e =>
      evalBind fuel (evalProg A fuel env c) fun vc rem _ =>
        evalProg A rem env (if valIsTrue vc then t else e)
  | fuel + 1, env, .letIn e₁ e₂ =>
      evalBind fuel (evalProg A fuel env e₁) fun v₁ rem _ =>
        evalProg A rem (v₁ :: env) e₂
  | fuel + 1, env, .query e =>
      evalBind fuel (evalProg A fuel env e) fun v rem _ =>
        let q := valToWord v
        chargeCost (boolVal (A q)) (q.length + 1) [q] rem
  | fuel + 1, env, .call arg sub =>
      evalBind fuel (evalProg A fuel env arg) fun va rem _ =>
        evalProg A rem [va] sub
  | fuel + 1, env, .repeatW cntInit step =>
      evalBind fuel (evalProg A fuel env cntInit) fun vci rem _ =>
        let (cnt, init) := match vci with | .pair c i => ((valToWord c).length, i) | _ => (0, .nil)
        evalRepeat A rem env step cnt init
  | fuel + 1, env, .simProg e =>
      evalBind fuel (evalProg A fuel env e) fun v rem _ =>
        match v with
        | .pair (.word code) (.pair arg (.pair tbl (.word budget))) =>
            if _hle : budget.length * (valSize tbl + 1) + 1 ≤ rem then
              let res := match evalProg (lookupTable (decodeTable tbl)) budget.length [arg]
                  (decodeWordProg (wordToNat code)) with
                | none => .nil
                | some (rval, _, _) => .pair (.word [true]) rval
              some (res, [], rem - (budget.length * (valSize tbl + 1) + 1))
            else none
        | _ => some (.nil, [], rem)
termination_by fuel => (fuel, 0)
decreasing_by
  all_goals
    try simp_wf
    try (have _ := one_le_valSize tbl
         have _ := Nat.le_mul_of_pos_right budget.length (show 0 < valSize tbl + 1 by omega))
    omega

/-- Helper evaluating `.repeatW` for a fixed iteration count `m`. -/
def evalRepeat (A : Oracle) : ℕ → List Val → WordProg → ℕ → Val → Option (Val × List Word × ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, _, _, 0, acc => some (acc, [], fuel)
  | fuel + 1, env, step, m + 1, acc =>
      evalBind fuel (evalProg A fuel (acc :: env) step) fun acc' rem _ =>
        evalRepeat A rem env step m acc'
termination_by fuel => (fuel, 1)
decreasing_by all_goals (try simp_wf; omega)
end

/-- `chargeCost` never increases remaining fuel. -/
theorem chargeCost_rem_le {v : Val} {cost : ℕ} {tr : List Word} {rem : ℕ}
    {v' : Val} {tr' : List Word} {r : ℕ}
    (h : chargeCost v cost tr rem = some (v', tr', r)) : r ≤ rem := by
  unfold chargeCost at h; split at h <;> simp_all; omega

/-- Adding `Δ` fuel to `chargeCost` preserves output and shifts remaining fuel by `Δ`. -/
theorem chargeCost_shift {v : Val} {cost : ℕ} {tr : List Word} {rem Δ : ℕ}
    {v' : Val} {tr' : List Word} {r : ℕ}
    (h : chargeCost v cost tr rem = some (v', tr', r)) :
    chargeCost v cost tr (rem + Δ) = some (v', tr', r + Δ) := by
  unfold chargeCost at h ⊢
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have hle' : cost ≤ rem + Δ := by omega
    simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · cases h

/-- Evaluation never returns more fuel than was initially supplied. -/
theorem evalProg_rem_le_mutual (A : Oracle) :
    ∀ fuel,
      (∀ env p v tr r, evalProg A fuel env p = some (v, tr, r) → r ≤ fuel) ∧
      (∀ env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) → r ≤ fuel) := by
  intro fuel
  cases fuel with
  | zero =>
      exact ⟨fun _ _ _ _ _ h => by simp [evalProg] at h,
             fun _ _ _ _ _ _ _ h => by simp [evalRepeat] at h⟩
  | succ f =>
      constructor
      · intro env p v tr r h
        cases p with
        | var _ => simp [evalProg] at h; omega
        | constVal _ => exact le_trans (chargeCost_rem_le (by simpa [evalProg] using h)) (Nat.le_succ f)
        | mkPair _ _ | prim _ _ | ite _ _ _ | letIn _ _ | query _ | call _ _ | repeatW _ _ | simProg _ =>
            exact le_trans (evalBind_rem_le (by simpa [evalProg] using h)) (Nat.le_succ f)
      · intro env step cnt acc v tr r h
        cases cnt with
        | zero => simp [evalRepeat] at h; omega
        | succ _ => exact le_trans (evalBind_rem_le (by simpa [evalRepeat] using h)) (Nat.le_succ f)

/-- Corollary: `evalProg` returns remaining fuel `≤ fuel`. -/
theorem evalProg_rem_le {A : Oracle} {fuel : ℕ} {env : List Val} {p : WordProg}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A fuel env p = some (v, tr, r)) :
    r ≤ fuel := (evalProg_rem_le_mutual A fuel).1 env p v tr r h

/-- Corollary: `evalRepeat` returns remaining fuel `≤ fuel`. -/
theorem evalRepeat_rem_le {A : Oracle} {fuel : ℕ} {env : List Val} {step : WordProg}
    {cnt : ℕ} {acc v : Val} {tr : List Word} {r : ℕ}
    (h : evalRepeat A fuel env step cnt acc = some (v, tr, r)) :
    r ≤ fuel := (evalProg_rem_le_mutual A fuel).2 env step cnt acc v tr r h

/-- Shift helper for `evalBind`. -/
private theorem evalBind_shift {cap Δ : ℕ}
    {m₁ m₂ : Option (Val × List Word × ℕ)}
    {k₁ : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {k₂ : Val → (rem : ℕ) → rem ≤ cap + Δ → Option (Val × List Word × ℕ)}
    {v : Val} {tr : List Word} {r : ℕ}
    (h : evalBind cap m₁ k₁ = some (v, tr, r))
    (hm : ∀ v₁ tr₁ f₁, m₁ = some (v₁, tr₁, f₁) → f₁ ≤ cap ∧ m₂ = some (v₁, tr₁, f₁ + Δ))
    (hk : ∀ v₁ f₁ (hf₁ : f₁ ≤ cap) tr₂ f₂, k₁ v₁ f₁ hf₁ = some (v, tr₂, f₂) →
      f₂ ≤ f₁ ∧ k₂ v₁ (f₁ + Δ) (Nat.add_le_add_right hf₁ Δ) = some (v, tr₂, f₂ + Δ)) :
    evalBind (cap + Δ) m₂ k₂ = some (v, tr, r + Δ) := by
  rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, hm₁, hk₁, rfl, rfl⟩
  rcases hm v₁ tr₁ f₁ hm₁ with ⟨hf₁, hm₂⟩
  have hmin : min f₁ cap = f₁ := min_eq_left hf₁
  have hk₁' : k₁ v₁ f₁ hf₁ = some (v, tr₂, f₂) := by
    have : ∀ (a : ℕ) (ha : a ≤ cap) (heq : a = f₁), k₁ v₁ a ha = some (v, tr₂, f₂) →
        k₁ v₁ f₁ hf₁ = some (v, tr₂, f₂) := by rintro _ _ rfl; exact id
    exact this (min f₁ cap) (min_le_right f₁ cap) hmin hk₁
  rcases hk v₁ f₁ hf₁ tr₂ f₂ hk₁' with ⟨hf₂, hk₂⟩
  rw [hmin, min_eq_left hf₂]
  exact evalBind_some_intro hm₂ (Nat.add_le_add_right hf₁ Δ) hk₂ (Nat.add_le_add_right hf₂ Δ)

/-- Fuel-shift invariance: adding `Δ` fuel preserves output and trace, shifting remaining fuel by `Δ`. -/
theorem evalProg_shift_mutual (A : Oracle) (Δ : ℕ) :
    ∀ fuel,
      (∀ env p v tr r, evalProg A fuel env p = some (v, tr, r) →
        evalProg A (fuel + Δ) env p = some (v, tr, r + Δ)) ∧
      (∀ env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) →
        evalRepeat A (fuel + Δ) env step cnt acc = some (v, tr, r + Δ)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ h => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ h => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro env p v tr r h
        rw [Nat.succ_add]
        cases p with
        | var _ =>
            simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | constVal _ => simp only [evalProg] at h ⊢; exact chargeCost_shift h
        | prim _ e =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env e _ _ _ hm⟩)
              (fun _ _ _ _ _ hk => ⟨chargeCost_rem_le hk, chargeCost_shift hk⟩)
        | query e =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env e _ _ _ hm⟩)
              (fun _ _ _ _ _ hk => ⟨chargeCost_rem_le hk, chargeCost_shift hk⟩)
        | mkPair e₁ e₂ =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env e₁ _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalBind_rem_le hk, evalBind_shift hk
                (fun _ _ _ hm2 => ⟨evalProg_rem_le hm2, ihP f₁ hf₁ env e₂ _ _ _ hm2⟩)
                (fun _ _ _ _ _ hk2 => ⟨chargeCost_rem_le hk2, chargeCost_shift hk2⟩)⟩)
        | ite c t e =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env c _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalProg_rem_le hk, ihP f₁ hf₁ env _ _ _ _ hk⟩)
        | letIn e₁ e₂ =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env e₁ _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalProg_rem_le hk, ihP f₁ hf₁ _ e₂ _ _ _ hk⟩)
        | call arg sub =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env arg _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalProg_rem_le hk, ihP f₁ hf₁ _ sub _ _ _ hk⟩)
        | repeatW ci step =>
            simp only [evalProg] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env ci _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalRepeat_rem_le hk, ihR f₁ hf₁ env step _ _ _ _ _ hk⟩)
        | simProg e =>
            simp only [evalProg] at h ⊢
            refine evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) env e _ _ _ hm⟩) ?_
            intro v₁ f₁ _ tr₂ f₂ hk
            split at hk
            · rename_i code arg tbl budget
              split at hk
              · rename_i hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hk
                rcases hk with ⟨rfl, rfl, rfl⟩
                have hle' : budget.length * (valSize tbl + 1) + 1 ≤ f₁ + Δ := by omega
                refine ⟨by omega, ?_⟩
                simp only [hle', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega
              · cases hk
            · simp only [Option.some.injEq, Prod.mk.injEq] at hk ⊢
              rcases hk with ⟨rfl, rfl, rfl⟩; exact ⟨le_refl _, rfl, rfl, rfl⟩
      · intro env step cnt acc v tr r h
        rw [Nat.succ_add]
        cases cnt with
        | zero =>
            simp only [evalRepeat, Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | succ m =>
            simp only [evalRepeat] at h ⊢
            exact evalBind_shift h
              (fun _ _ _ hm => ⟨evalProg_rem_le hm, ihP f (le_refl f) (acc :: env) step _ _ _ hm⟩)
              (fun _ f₁ hf₁ _ _ hk => ⟨evalRepeat_rem_le hk, ihR f₁ hf₁ env step m _ _ _ _ hk⟩)

/-- Monotonicity of `evalProg` in the fuel bound. -/
theorem evalProg_mono {A : Oracle} {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) {env : List Val} {p : WordProg}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A f₁ env p = some (v, tr, r)) :
    ∃ r', evalProg A f₂ env p = some (v, tr, r') ∧ r + (f₂ - f₁) = r' := by
  have hsh := (evalProg_shift_mutual A (f₂ - f₁) f₁).1 env p v tr r h
  rw [Nat.add_sub_of_le hle] at hsh
  exact ⟨r + (f₂ - f₁), hsh, rfl⟩

/-- Congruence helper for `evalBind`. -/
private theorem evalBind_congr {cap : ℕ}
    {m₁ m₂ : Option (Val × List Word × ℕ)}
    {k₁ k₂ : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {v : Val} {tr : List Word} {r : ℕ}
    (h : evalBind cap m₁ k₁ = some (v, tr, r))
    (hm : ∀ v₁ tr₁ f₁, m₁ = some (v₁, tr₁, f₁) → (∀ q ∈ tr₁, q ∈ tr) → m₂ = some (v₁, tr₁, f₁))
    (hk : ∀ v₁ f₁ (hf₁ : f₁ ≤ cap) tr₂ f₂, k₁ v₁ f₁ hf₁ = some (v, tr₂, f₂) →
      (∀ q ∈ tr₂, q ∈ tr) → k₂ v₁ f₁ hf₁ = some (v, tr₂, f₂)) :
    evalBind cap m₂ k₂ = some (v, tr, r) := by
  rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, hm₁, hk₁, rfl, rfl⟩
  unfold evalBind
  rw [hm v₁ tr₁ f₁ hm₁ (fun q hq => List.mem_append_left _ hq)]; dsimp only
  rw [hk v₁ (min f₁ cap) (min_le_right f₁ cap) tr₂ f₂ hk₁ (fun q hq => List.mem_append_right _ hq)]

/-- Oracle congruence: if `A` and `B` agree on every query in `tr`,
evaluating under `B` returns the exact same value, trace, and remaining fuel. -/
theorem evalProg_oracle_congr_mutual (A B : Oracle) :
    ∀ fuel,
      (∀ env p v tr r, evalProg A fuel env p = some (v, tr, r) →
        (∀ q ∈ tr, A q = B q) → evalProg B fuel env p = some (v, tr, r)) ∧
      (∀ env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) →
        (∀ q ∈ tr, A q = B q) → evalRepeat B fuel env step cnt acc = some (v, tr, r)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ h _ => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ h _ => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro env p v tr r h hEq
        cases p with
        | var _ | constVal _ => simpa [evalProg] using h
        | prim _ e =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env e _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ _ _ _ _ hk _ => hk)
        | query e =>
            simp only [evalProg] at h ⊢
            refine evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env e _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              ?_
            intro v₁ _ _ tr₂ _ hk hsub
            have hqtr : valToWord v₁ ∈ tr₂ := by
              unfold chargeCost at hk; split at hk
              · simp only [Option.some.injEq, Prod.mk.injEq] at hk
                rcases hk with ⟨_, rfl, _⟩; exact List.mem_singleton_self _
              · cases hk
            rw [← hEq (valToWord v₁) (hsub _ hqtr)]; exact hk
        | mkPair e₁ e₂ =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env e₁ _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => evalBind_congr hk
                (fun _ _ _ hm2 hsub2 => ihP f₁ hf₁ env e₂ _ _ _ hm2
                  (fun q hq => hEq q (hsub q (hsub2 q hq))))
                (fun _ _ _ _ _ hk2 _ => hk2))
        | ite c t e =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env c _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => ihP f₁ hf₁ env _ _ _ _ hk (fun q hq => hEq q (hsub q hq)))
        | letIn e₁ e₂ =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env e₁ _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => ihP f₁ hf₁ _ e₂ _ _ _ hk (fun q hq => hEq q (hsub q hq)))
        | call arg sub =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env arg _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => ihP f₁ hf₁ _ sub _ _ _ hk (fun q hq => hEq q (hsub q hq)))
        | repeatW ci step =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env ci _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => ihR f₁ hf₁ env step _ _ _ _ _ hk
                (fun q hq => hEq q (hsub q hq)))
        | simProg e =>
            simp only [evalProg] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) env e _ _ _ hm (fun q hq => hEq q (hsub q hq)))
              (fun _ _ _ _ _ hk _ => hk)
      · intro env step cnt acc v tr r h hEq
        cases cnt with
        | zero => simpa [evalRepeat] using h
        | succ m =>
            simp only [evalRepeat] at h ⊢
            exact evalBind_congr h
              (fun _ _ _ hm hsub => ihP f (le_refl f) (acc :: env) step _ _ _ hm
                (fun q hq => hEq q (hsub q hq)))
              (fun _ f₁ hf₁ _ _ hk hsub => ihR f₁ hf₁ env step m _ _ _ _ hk
                (fun q hq => hEq q (hsub q hq)))

/-- Oracle congruence corollary for `evalProg`. -/
theorem evalProg_oracle_congr {A B : Oracle} {fuel : ℕ} {env : List Val} {p : WordProg}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A fuel env p = some (v, tr, r))
    (hEq : ∀ q ∈ tr, A q = B q) : evalProg B fuel env p = some (v, tr, r) :=
  (evalProg_oracle_congr_mutual A B fuel).1 env p v tr r h hEq

/-- Empty-trace helper for `evalBind`. -/
private theorem evalBind_trace_empty {cap : ℕ} {m : Option (Val × List Word × ℕ)}
    {k : Val → (rem : ℕ) → rem ≤ cap → Option (Val × List Word × ℕ)}
    {v : Val} {tr : List Word} {r : ℕ}
    (h : evalBind cap m k = some (v, tr, r))
    (hm : ∀ v₁ tr₁ f₁, m = some (v₁, tr₁, f₁) → tr₁ = [])
    (hk : ∀ v₁ f₁ (hf₁ : f₁ ≤ cap) tr₂ f₂, k v₁ f₁ hf₁ = some (v, tr₂, f₂) → tr₂ = []) :
    tr = [] := by
  rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, hm₁, hk₁, rfl, _⟩
  rw [hm v₁ tr₁ f₁ hm₁, hk v₁ (min f₁ cap) (min_le_right f₁ cap) tr₂ f₂ hk₁]; rfl

/-- Oracle-free programs always emit an empty query trace `[]`. -/
theorem evalProg_oracleFree_trace_empty_mutual (A : Oracle) :
    ∀ fuel,
      (∀ env p v tr r, p.isOracleFree = true → evalProg A fuel env p = some (v, tr, r) → tr = []) ∧
      (∀ env step cnt acc v tr r, step.isOracleFree = true →
        evalRepeat A fuel env step cnt acc = some (v, tr, r) → tr = []) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ _ h => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ _ h => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro env p v tr r hof h
        cases p with
        | var _ => simp [evalProg] at h; exact h.2.1
        | constVal _ => simp only [evalProg, chargeCost] at h; split at h <;> simp_all
        | query _ => simp [WordProg.isOracleFree] at hof
        | prim _ e =>
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env e _ _ _ hof hm)
              (fun _ _ _ _ _ hk => by unfold chargeCost at hk; split at hk <;> simp_all)
        | mkPair e₁ e₂ =>
            simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env e₁ _ _ _ hof.1 hm)
              (fun _ f₁ hf₁ _ _ hk => evalBind_trace_empty hk
                (fun _ _ _ hm2 => ihP f₁ hf₁ env e₂ _ _ _ hof.2 hm2)
                (fun _ _ _ _ _ hk2 => by unfold chargeCost at hk2; split at hk2 <;> simp_all))
        | ite c t e =>
            simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env c _ _ _ hof.1.1 hm)
              (fun vc f₁ hf₁ _ _ hk => ihP f₁ hf₁ env _ _ _ _
                (by split <;> [exact hof.1.2; exact hof.2]) hk)
        | letIn e₁ e₂ =>
            simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env e₁ _ _ _ hof.1 hm)
              (fun _ f₁ hf₁ _ _ hk => ihP f₁ hf₁ _ e₂ _ _ _ hof.2 hk)
        | call arg sub =>
            simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env arg _ _ _ hof.1 hm)
              (fun _ f₁ hf₁ _ _ hk => ihP f₁ hf₁ _ sub _ _ _ hof.2 hk)
        | repeatW ci step =>
            simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env ci _ _ _ hof.1 hm)
              (fun _ f₁ hf₁ _ _ hk => ihR f₁ hf₁ env step _ _ _ _ _ hof.2 hk)
        | simProg e =>
            exact evalBind_trace_empty (by simpa [evalProg] using h)
              (fun _ _ _ hm => ihP f (le_refl f) env e _ _ _ hof hm)
              (fun _ _ _ _ _ hk => by
                split at hk
                · split at hk <;> simp_all
                · simp_all)
      · intro env step cnt acc v tr r hof h
        cases cnt with
        | zero => simp [evalRepeat] at h; exact h.2.1
        | succ m =>
            exact evalBind_trace_empty (by simpa [evalRepeat] using h)
              (fun _ _ _ hm => ihP f (le_refl f) (acc :: env) step _ _ _ hof hm)
              (fun _ f₁ hf₁ _ _ hk => ihR f₁ hf₁ env step m _ _ _ _ hof hk)

/-- Oracle independence: oracle-free programs yield identical results under any oracle. -/
theorem evalProg_oracleFree_indep {p : WordProg} (hof : p.isOracleFree = true)
    (A B : Oracle) (fuel : ℕ) (env : List Val) {v : Val} {tr : List Word} {r : ℕ}
    (h : evalProg A fuel env p = some (v, tr, r)) :
    evalProg B fuel env p = some (v, [], r) := by
  have htr : tr = [] := (evalProg_oracleFree_trace_empty_mutual A fuel).1 env p v tr r hof h
  subst htr
  exact evalProg_oracle_congr h (fun _ hq => nomatch hq)

/-- **Deterministic Polynomial Time (`InP`):**
A language `L` is in `P` iff there exists an oracle-free `WordProg` `p` and constants `c, k : ℕ`
deciding every `x` within bit-cost fuel `c * (x.length + 1) ^ k`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ), p.isOracleFree = true ∧
    ∀ x : Word, ∃ r, evalProg emptyOracle (c * (x.length + 1) ^ k) [.word x] p =
      some (boolVal (L x), [], r)

/-- **Relativized Polynomial Time (`InPA`):**
A language `L` is in `P^A` iff there exists a `WordProg` `p` (with oracle access to `A`)
and constants `c, k : ℕ` deciding every `x` within bit-cost fuel `c * (x.length + 1) ^ k`. -/
def InPA (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ),
    ∀ x : Word, ∃ tr r, evalProg A (c * (x.length + 1) ^ k) [.word x] p =
      some (boolVal (L x), tr, r)

/-- Every `P` language belongs to `P^A` for every oracle `A`. -/
theorem inP_subset_inPA {L : Lang} (hL : InP L) (A : Oracle) : InPA A L := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  refine ⟨p, c, k, fun x => ?_⟩
  rcases hp x with ⟨r, hr⟩
  exact ⟨[], r, evalProg_oracleFree_indep hof emptyOracle A _ _ hr⟩


/-! ## Section 4: Allender–Strauss Dependency Sets, `P`-Measure, and `E`-Measure -/

/-- A dependency-set generator maps each string `x` to a finite list of earlier strings. -/
abbrev DepSet := Word → List Word

/-- A `DepSet` is valid for Allender–Strauss `P`-measure when every element strictly precedes `x`,
`D` is prefix-monotone (hence downward closed), strictly `wordToNat`-sorted, polynomially sized,
and computable by an oracle-free polynomial-time `WordProg`. -/
structure ValidDepSet (D : DepSet) : Prop where
  strict_earlier : ∀ x y, y ∈ D x → wordToNat y < wordToNat x
  prefix_mono : ∀ x y, wordToNat y ≤ wordToNat x → ∀ z ∈ D y, z ∈ D x
  sorted : ∀ x, (D x).Pairwise (fun u v => wordToNat u < wordToNat v)
  poly_card : ∃ c k : ℕ, ∀ x : Word, (D x).length ≤ c * (x.length + 1) ^ k
  poly_comp : ∃ (pD : WordProg) (cD kD : ℕ), pD.isOracleFree = true ∧
    ∀ x : Word, ∃ r, evalProg emptyOracle (cD * (x.length + 1) ^ kD) [.word x] pD =
      some (encodeWordList (D x), [], r)

/-- Empty dependency set `D(x) = []`, trivially valid for constant martingales. -/
def emptyDepSet : DepSet := fun _ => []

/-- `emptyDepSet` is a `ValidDepSet`. -/
theorem validDepSet_empty : ValidDepSet emptyDepSet where
  strict_earlier := fun _ _ h => by cases h
  prefix_mono := fun _ _ _ _ h => by cases h
  sorted := fun _ => List.Pairwise.nil
  poly_card := ⟨0, 0, fun _ => by simp [emptyDepSet]⟩
  poly_comp := ⟨.constVal .nil, 4, 0, rfl, fun x => by
    refine ⟨2, ?_⟩
    simp [emptyDepSet, encodeWordList, evalProg, chargeCost, valSize]⟩

/-- **Allender–Strauss `P`-Time Order-Respecting Martingale (`PTimeMartingale`):**
A rational martingale `d` together with a valid polynomial-time dependency set `dep` and a
polynomial-time oracle `WordProg` computing `d (charPrefix L (wordToNat x))` while querying
only strings inside `dep x`. -/
structure PTimeMartingale where
  d : RatMartingale
  isMart : IsMartingale d
  dep : DepSet
  validDep : ValidDepSet dep
  prog : WordProg
  c : ℕ
  k : ℕ
  spec : ∀ (L : Lang) (x : Word),
    ∃ tr r, evalProg L (c * (x.length + 1) ^ k) [.word x] prog =
      some (.rat (d (charPrefix L (wordToNat x))), tr, r) ∧
      (∀ q ∈ tr, q ∈ dep x)

/-- A class of languages `X` has `P`-measure zero (`HasPMeasureZero X`) iff there exists a
`PTimeMartingale` succeeding on every `L ∈ X`. -/
def HasPMeasureZero (X : Set Lang) : Prop :=
  ∃ M : PTimeMartingale, ∀ L ∈ X, Succeeds M.d L

/-- **`E`-Time Martingale (`EMeasureMartingale`, Lutz 1992):**
A rational martingale `d` computable in time `2^{c * (|x| + 1)}` with unrestricted oracle
queries to strings strictly preceding `x` (`wordToNat q < wordToNat x`). -/
structure EMeasureMartingale where
  d : RatMartingale
  isMart : IsMartingale d
  prog : WordProg
  c : ℕ
  spec : ∀ (L : Lang) (x : Word),
    ∃ tr r, evalProg L (2 ^ (c * (x.length + 1))) [.word x] prog =
      some (.rat (d (charPrefix L (wordToNat x))), tr, r) ∧
      (∀ q ∈ tr, wordToNat q < wordToNat x)

/-- A class of languages `X` has `E`-measure zero (`HasEMeasureZero X`) iff there exists an
`EMeasureMartingale` succeeding on every `L ∈ X`. -/
def HasEMeasureZero (X : Set Lang) : Prop :=
  ∃ M : EMeasureMartingale, ∀ L ∈ X, Succeeds M.d L

/-- Elementary bound `n ≤ 2 ^ n` for every natural number `n`. -/
theorem nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; omega

/-- Elementary polynomial-vs-exponential bound: `c * (n + 1) ^ k ≤ 2 ^ ((c + k + 1) * (n + 1))`. -/
theorem poly_le_two_pow (c k n : ℕ) : c * (n + 1) ^ k ≤ 2 ^ ((c + k + 1) * (n + 1)) := by
  have hc : c ≤ 2 ^ c := nat_le_two_pow c
  have hn : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow (n + 1)
  have hpow : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left hn k
      _ = 2 ^ ((n + 1) * k) := (pow_mul 2 (n + 1) k).symm
      _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
  have hcle : c ≤ 2 ^ (c * (n + 1)) :=
    le_trans hc (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega)))
  calc c * (n + 1) ^ k ≤ 2 ^ (c * (n + 1)) * 2 ^ (k * (n + 1)) := Nat.mul_le_mul hcle hpow
    _ = 2 ^ (c * (n + 1) + k * (n + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((c + k + 1) * (n + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          nlinarith

/-- Every `P`-measure-zero class has `E`-measure zero (`HasPMeasureZero X → HasEMeasureZero X`). -/
theorem hasPMeasureZero_imp_hasEMeasureZero {X : Set Lang} (hX : HasPMeasureZero X) :
    HasEMeasureZero X := by
  rcases hX with ⟨M, hM⟩
  refine ⟨⟨M.d, M.isMart, M.prog, M.c + M.k + 1, fun L x => ?_⟩, hM⟩
  rcases M.spec L x with ⟨tr, r, hev, htr⟩
  rcases evalProg_mono (poly_le_two_pow M.c M.k x.length) hev with ⟨r', hr', _⟩
  exact ⟨tr, r', hr', fun q hq => M.validDep.strict_earlier x q (htr q hq)⟩

/-! ## Section 5: Rational Bit-Size Algebra and Compositional Fuel Calculus -/

/-- Maximum base-2 log bit-length of numerator and denominator of `q : ℚ`. -/
def ratMaxLog (q : ℚ) : ℕ :=
  max (Nat.log 2 (q.num.natAbs + 1)) (Nat.log 2 (q.den + 1))

/-- `ratMaxLog q ≤ ratSize q`. -/
theorem ratMaxLog_le_ratSize (q : ℚ) : ratMaxLog q ≤ ratSize q := by
  unfold ratMaxLog ratSize; omega

/-- `ratSize q ≤ 2 * ratMaxLog q + 2`. -/
theorem ratSize_le_ratMaxLog (q : ℚ) : ratSize q ≤ 2 * ratMaxLog q + 2 := by
  unfold ratMaxLog ratSize; omega

/-- Helper: if `x < 2 ^ m`, then `Nat.log 2 x ≤ m`. -/
private theorem log2_le_of_lt_pow {x m : ℕ} (h : x < 2 ^ m) : Nat.log 2 x ≤ m := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by omega) h)

/-- Helper: `q.num.natAbs + 1 < 2 ^ (ratMaxLog q + 1)` and `q.den + 1 < 2 ^ (ratMaxLog q + 1)`. -/
private theorem rat_components_lt_pow (q : ℚ) :
    q.num.natAbs + 1 < 2 ^ (ratMaxLog q + 1) ∧ q.den + 1 < 2 ^ (ratMaxLog q + 1) := by
  have h1 : q.num.natAbs + 1 < 2 ^ (Nat.log 2 (q.num.natAbs + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have h2 : q.den + 1 < 2 ^ (Nat.log 2 (q.den + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hm1 : Nat.log 2 (q.num.natAbs + 1) + 1 ≤ ratMaxLog q + 1 :=
    Nat.add_le_add_right (le_max_left _ _) 1
  have hm2 : Nat.log 2 (q.den + 1) + 1 ≤ ratMaxLog q + 1 :=
    Nat.add_le_add_right (le_max_right _ _) 1
  exact ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hm1),
         lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hm2)⟩

/-- Subadditivity of `ratMaxLog` under rational addition (`≤ ratMaxLog a + ratMaxLog b + 3`). -/
theorem ratMaxLog_add_le (a b : ℚ) : ratMaxLog (a + b) ≤ ratMaxLog a + ratMaxLog b + 3 := by
  have hden_dvd : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
  have hden_pos : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have hden_le : (a + b).den ≤ a.den * b.den := Nat.le_of_dvd hden_pos hden_dvd
  rcases hden_dvd with ⟨g, hg⟩
  have hg_pos : 1 ≤ g := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; simp at hg
  have hnum_eq : (a + b).num * (g : ℤ) = a.num * (b.den : ℤ) + b.num * (a.den : ℤ) := by
    have hq : ((a + b).num : ℚ) / ((a + b).den : ℚ) =
        ((a.num : ℚ) / (a.den : ℚ)) + ((b.num : ℚ) / (b.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hd1 : ((a + b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).den_nz
    have hd2 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hd3 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hmul : ((a + b).num : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
      field_simp at hq; linarith
    have hmul' : ((a + b).num : ℚ) * ((g : ℚ) * ((a + b).den : ℚ)) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
      have hgq : (a.den : ℚ) * (b.den : ℚ) = (g : ℚ) * ((a + b).den : ℚ) := by
        have := congrArg (fun t : ℕ => (t : ℚ)) hg; push_cast at this; linarith
      rw [← hgq]; exact hmul
    have hqeq : ((a + b).num : ℚ) * (g : ℚ) =
        (a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ) := by
      have := mul_right_cancel₀ hd1 (by linarith :
        ((a + b).num * (g : ℚ)) * ((a + b).den : ℚ) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ))
      exact this
    exact_mod_cast hqeq
  have hnum_le : (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have h1 : (a + b).num.natAbs ≤ ((a + b).num * (g : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right _ hg_pos
    rw [hnum_eq] at h1
    calc (a + b).num.natAbs
        ≤ (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs := h1
      _ ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
            simp [Int.natAbs_mul]
  have ⟨han, had⟩ := rat_components_lt_pow a
  have ⟨hbn, hbd⟩ := rat_components_lt_pow b
  set M := ratMaxLog a + ratMaxLog b
  have hpow2 : 2 ^ (ratMaxLog a + 1) * 2 ^ (ratMaxLog b + 1) = 2 ^ (M + 2) := by
    rw [← pow_add]; congr 1; omega
  have hden_lt : (a + b).den + 1 < 2 ^ (M + 3) := by
    have hmul : (a.den + 1) * (b.den + 1) < 2 ^ (M + 2) := by
      rw [← hpow2]; exact Nat.mul_lt_mul'' had hbd
    have hstep : 2 ^ (M + 2) ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hnum_lt : (a + b).num.natAbs + 1 < 2 ^ (M + 3) := by
    have hm1 : (a.num.natAbs + 1) * (b.den + 1) < 2 ^ (M + 2) := by
      rw [← hpow2]; exact Nat.mul_lt_mul'' han hbd
    have hm2 : (b.num.natAbs + 1) * (a.den + 1) < 2 ^ (M + 2) := by
      rw [← hpow2, Nat.mul_comm (b.num.natAbs + 1)]; exact Nat.mul_lt_mul'' had hbn
    have hpow3 : 2 ^ (M + 3) = 2 ^ (M + 2) + 2 ^ (M + 2) := by rw [pow_succ]; ring
    nlinarith
  exact max_le (log2_le_of_lt_pow hnum_lt) (log2_le_of_lt_pow hden_lt)

/-- Subadditivity of `ratMaxLog` under rational multiplication (`≤ ratMaxLog a + ratMaxLog b + 2`). -/
theorem ratMaxLog_mul_le (a b : ℚ) : ratMaxLog (a * b) ≤ ratMaxLog a + ratMaxLog b + 2 := by
  have hden_le : (a * b).den ≤ a.den * b.den :=
    Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  have hnum_le : (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
    rw [Rat.mul_num]
    set g := Nat.gcd (a.num * b.num).natAbs (a.den * b.den)
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos a.den_pos b.den_pos)
    have hdvd : (g : ℤ) ∣ a.num * b.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    rcases hdvd with ⟨k, hk⟩
    have hdiv : a.num * b.num / (g : ℤ) = k := by
      rw [hk, Int.mul_ediv_cancel_left k (by omega)]
    rw [hdiv]
    have habs : (a.num * b.num).natAbs = g * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    have hkle : k.natAbs ≤ g * k.natAbs := Nat.le_mul_of_pos_left _ hg
    rw [← habs, Int.natAbs_mul] at hkle; exact hkle
  have ⟨han, had⟩ := rat_components_lt_pow a
  have ⟨hbn, hbd⟩ := rat_components_lt_pow b
  set M := ratMaxLog a + ratMaxLog b
  have hpow2 : 2 ^ (ratMaxLog a + 1) * 2 ^ (ratMaxLog b + 1) = 2 ^ (M + 2) := by
    rw [← pow_add]; congr 1; omega
  have hden_lt : (a * b).den + 1 < 2 ^ (M + 2) := by
    have hmul : (a.den + 1) * (b.den + 1) < 2 ^ (M + 2) := by
      rw [← hpow2]; exact Nat.mul_lt_mul'' had hbd
    nlinarith
  have hnum_lt : (a * b).num.natAbs + 1 < 2 ^ (M + 2) := by
    have hmul : (a.num.natAbs + 1) * (b.num.natAbs + 1) < 2 ^ (M + 2) := by
      rw [← hpow2]; exact Nat.mul_lt_mul'' han hbn
    have hle1 : a.num.natAbs * b.num.natAbs + 1 ≤ (a.num.natAbs + 1) * (b.num.natAbs + 1) := by
      have : (a.num.natAbs + 1) * (b.num.natAbs + 1) =
          a.num.natAbs * b.num.natAbs + a.num.natAbs + b.num.natAbs + 1 := by ring
      omega
    omega
  exact max_le (log2_le_of_lt_pow hnum_lt) (log2_le_of_lt_pow hden_lt)

/-- Rational inversion preserves `ratMaxLog` identically. -/
theorem ratMaxLog_inv (a : ℚ) : ratMaxLog a⁻¹ = ratMaxLog a := by
  by_cases ha : a = 0
  · subst ha; simp [ratMaxLog]
  · have hden : a⁻¹.den = a.num.natAbs := Rat.den_inv_of_ne_zero ha
    have hnum : a⁻¹.num.natAbs = a.den := by
      have hmul : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      have h1 : (a⁻¹.num : ℚ) * (a.num : ℚ) = (a⁻¹.den : ℚ) * (a.den : ℚ) := by
        have hq : ((a⁻¹.num : ℚ) / (a⁻¹.den : ℚ)) * ((a.num : ℚ) / (a.den : ℚ)) = 1 := by
          rw [Rat.num_div_den, Rat.num_div_den, hmul]
        have hd1 : (a⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a⁻¹.den_nz
        have hd2 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
        have hq' := congrArg (fun t => t * ((a⁻¹.den : ℚ) * (a.den : ℚ))) hq
        have hcancel : ((a⁻¹.num : ℚ) / (a⁻¹.den : ℚ)) * ((a.num : ℚ) / (a.den : ℚ)) *
            ((a⁻¹.den : ℚ) * (a.den : ℚ)) = (a⁻¹.num : ℚ) * (a.num : ℚ) := by
          calc ((a⁻¹.num : ℚ) / (a⁻¹.den : ℚ)) * ((a.num : ℚ) / (a.den : ℚ)) *
                ((a⁻¹.den : ℚ) * (a.den : ℚ))
              = (((a⁻¹.num : ℚ) / (a⁻¹.den : ℚ)) * (a⁻¹.den : ℚ)) *
                (((a.num : ℚ) / (a.den : ℚ)) * (a.den : ℚ)) := by ring
            _ = (a⁻¹.num : ℚ) * (a.num : ℚ) := by rw [div_mul_cancel₀ _ hd1, div_mul_cancel₀ _ hd2]
        linarith
      have hint : a⁻¹.num * a.num = (a⁻¹.den : ℤ) * (a.den : ℤ) := by exact_mod_cast h1
      have habs : a⁻¹.num.natAbs * a.num.natAbs = a.num.natAbs * a.den := by
        have h2 := congrArg Int.natAbs hint
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hden] at h2
        exact h2
      have hne : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (by linarith)
    unfold ratMaxLog; rw [hden, hnum, max_comm]

/-- Subadditivity of `ratMaxLog` under rational division (`≤ ratMaxLog a + ratMaxLog b + 2`). -/
theorem ratMaxLog_div_le (a b : ℚ) : ratMaxLog (a / b) ≤ ratMaxLog a + ratMaxLog b + 2 := by
  rw [div_eq_mul_inv]
  simpa [ratMaxLog_inv] using ratMaxLog_mul_le a b⁻¹

/-- Bit-size bound for dyadic powers `(1 / 2 : ℚ) ^ k`: `ratMaxLog ((1 / 2) ^ k) ≤ k + 1`. -/
theorem ratMaxLog_half_pow (k : ℕ) : ratMaxLog ((1 / 2 : ℚ) ^ k) ≤ k + 1 := by
  cases k with
  | zero =>
      simp only [pow_zero, ratMaxLog, Rat.num_one, Int.natAbs_one, Rat.den_one]
      decide
  | succ m =>
      have hpow : (1 / 2 : ℚ) ^ (m + 1) = (((2 ^ (m + 1) : ℕ) : ℚ))⁻¹ := by
        push_cast; rw [one_div, inv_pow]
      rw [hpow]
      have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      have hnum : (((2 ^ (m + 1) : ℕ) : ℚ)⁻¹).num = 1 := Rat.inv_natCast_num_of_pos hpos
      have hden : (((2 ^ (m + 1) : ℕ) : ℚ)⁻¹).den = 2 ^ (m + 1) := Rat.inv_natCast_den_of_pos hpos
      unfold ratMaxLog; rw [hnum, hden]
      have hge2 : 2 ≤ 2 ^ (m + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ m + 1)
      have hlt1 : (1 : ℤ).natAbs + 1 < 2 ^ (m + 2) := by
        have : 4 ≤ 2 ^ (m + 2) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 2)
        simp; omega
      have hlt2 : 2 ^ (m + 1) + 1 < 2 ^ (m + 2) := by
        have : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
        omega
      exact max_le (log2_le_of_lt_pow hlt1) (log2_le_of_lt_pow hlt2)

/-- Bit-cost output size bound: any halting `evalProg` or `evalRepeat` returns a value of size
at most `maxEnvSize env + (fuel - r)`. -/
theorem evalProg_valSize_le_mutual :
    ∀ fuel,
      (∀ A env p v tr r, evalProg A fuel env p = some (v, tr, r) →
        valSize v ≤ maxEnvSize env + (fuel - r)) ∧
      (∀ A env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) →
        valSize v ≤ max (valSize acc) (maxEnvSize env) + (fuel - r)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ _ h => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ _ h => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro A env p v tr r h
        cases p with
        | var i =>
            simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; exact le_trans (valSize_getD_le env i) (by omega)
        | constVal _ =>
            simp only [evalProg, chargeCost] at h; split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; omega
            · cases h
        | prim op e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            unfold chargeCost at h2; split at h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, rfl⟩
              have := valSize_evalPrim_le_primCost op v₁; omega
            · cases h2
        | query e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            dsimp only at h2; unfold chargeCost at h2; split at h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, rfl⟩
              have hbv : valSize (boolVal (A (valToWord v₁))) ≤ 2 := by
                cases A (valToWord v₁) <;> simp [boolVal, valSize]
              omega
            · cases h2
        | mkPair e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            rcases evalBind_eq_some h2 with ⟨v₂, tr₂a, f₂a, tr₂b, f₂b, h2a, h2b, _, rfl⟩
            have hf₂a := evalProg_rem_le h2a; rw [min_eq_left hf₂a] at h2b ⊢
            have hf₂b := chargeCost_rem_le h2b
            rw [min_eq_left hf₂b, min_eq_left (le_trans hf₂b hf₂a)]
            unfold chargeCost at h2b; split at h2b
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2b; rcases h2b with ⟨rfl, _, rfl⟩; omega
            · cases h2b
        | ite c t e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vc, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have hsz := ihP f₁ hf₁ A env _ v tr₂ f₂ h2; omega
        | letIn e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have hsz1 := ihP f (le_refl f) A env e₁ v₁ tr₁ f₁ h1
            have hsz2 := ihP f₁ hf₁ A (v₁ :: env) e₂ v tr₂ f₂ h2
            simp only [maxEnvSize] at hsz2; omega
        | call arg sub =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨va, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have hsz1 := ihP f (le_refl f) A env arg va tr₁ f₁ h1
            have hsz2 := ihP f₁ hf₁ A [va] sub v tr₂ f₂ h2
            have hva := one_le_valSize va
            simp only [maxEnvSize] at hsz2; omega
        | repeatW ci step =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vci, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            have hsz1 := ihP f (le_refl f) A env ci vci tr₁ f₁ h1
            have hsz2 := ihR f₁ hf₁ A env step _ _ v tr₂ f₂ h2
            have hvci := one_le_valSize vci
            cases vci with
            | pair c i => simp only [valSize] at hsz1; dsimp only at hsz2; omega
            | _ => dsimp only at hsz2; simp only [valSize] at hsz2; omega
        | simProg e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1
            have hsz1 := ihP f (le_refl f) A env e v₁ tr₁ f₁ h1
            have hme : 1 ≤ maxEnvSize env := by
              cases env with
              | nil => simp [maxEnvSize]
              | cons u _ => exact le_trans (one_le_valSize u) (le_max_left _ _)
            split at h2
            · rename_i code arg tbl budget
              by_cases hle : budget.length * (valSize tbl + 1) + 1 ≤ min f₁ f
              · simp only [hle, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, _, rfl⟩
                have hvt := one_le_valSize tbl
                have hbl : budget.length ≤ budget.length * (valSize tbl + 1) :=
                  Nat.le_mul_of_pos_right _ (by omega)
                cases hs : evalProg (lookupTable (decodeTable tbl)) budget.length [arg]
                    (decodeWordProg (wordToNat code)) with
                | none => simp [valSize]; omega
                | some rres =>
                    rcases rres with ⟨rval, trs, rs⟩
                    have hszr := ihP budget.length (by omega) (lookupTable (decodeTable tbl))
                      [arg] _ rval trs rs hs
                    have harg := one_le_valSize arg
                    simp only [maxEnvSize] at hszr
                    simp only [valSize, List.length_singleton] at hsz1 ⊢
                    omega
              · simp only [hle, ↓reduceDIte] at h2; cases h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, _, rfl⟩; simp [valSize]; omega
      · intro A env step cnt acc v tr r h
        cases cnt with
        | zero =>
            simp only [evalRepeat, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; omega
        | succ m =>
            rw [evalRepeat] at h
            rcases evalBind_eq_some h with ⟨acc', tr₁, f₁, tr₂, f₂, h1, h2, _, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            have hsz1 := ihP f (le_refl f) A (acc :: env) step acc' tr₁ f₁ h1
            have hsz2 := ihR f₁ hf₁ A env step m acc' v tr₂ f₂ h2
            simp only [maxEnvSize] at hsz1; omega

/-- Corollary: `evalProg` output size is bounded by `maxEnvSize env + (fuel - r)`. -/
theorem evalProg_valSize_le {A : Oracle} {fuel : ℕ} {env : List Val} {p : WordProg}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A fuel env p = some (v, tr, r)) :
    valSize v ≤ maxEnvSize env + (fuel - r) :=
  (evalProg_valSize_le_mutual fuel).1 A env p v tr r h


/-- Compositional fuel-bound predicate: `p` evaluates on `env` under oracle `A` to `(v, tr)` for
every fuel `F ≥ B`, leaving at least `F - B` fuel remaining. -/
def RunsIn (A : Oracle) (env : List Val) (p : WordProg) (B : ℕ) (v : Val) (tr : List Word) : Prop :=
  ∀ F, B ≤ F → ∃ r, evalProg A F env p = some (v, tr, r) ∧ F - B ≤ r

/-- Convert a single halting `evalProg` witness into `RunsIn`. -/
theorem runsIn_of_eval {A : Oracle} {env : List Val} {p : WordProg} {B : ℕ}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A B env p = some (v, tr, r)) :
    RunsIn A env p B v tr := fun F hF => by
  rcases evalProg_mono hF h with ⟨r', hr', hEq⟩
  exact ⟨r', hr', by omega⟩

/-- Relax the fuel bound in `RunsIn`. -/
theorem runsIn_mono {A : Oracle} {env : List Val} {p : WordProg} {B B' : ℕ}
    {v : Val} {tr : List Word} (h : RunsIn A env p B v tr) (hle : B ≤ B') :
    RunsIn A env p B' v tr := fun F hF => by
  rcases h F (le_trans hle hF) with ⟨r, hr, hge⟩
  exact ⟨r, hr, by omega⟩

/-- Extract a halting `evalProg` witness from `RunsIn`. -/
theorem RunsIn.eval {A : Oracle} {env : List Val} {p : WordProg} {B : ℕ}
    {v : Val} {tr : List Word} (h : RunsIn A env p B v tr) :
    ∃ r, evalProg A B env p = some (v, tr, r) := by
  rcases h B (le_refl B) with ⟨r, hr, _⟩; exact ⟨r, hr⟩

/-- `RunsIn` rule for `.var i`. -/
theorem runsIn_var (A : Oracle) (env : List Val) (i : ℕ) :
    RunsIn A env (.var i) 1 (env.getD i .nil) [] := fun F hF => by
  rw [show F = (F - 1) + 1 by omega]; exact ⟨F - 1, by simp [evalProg], le_refl _⟩

/-- `RunsIn` rule for `.var i` with an explicit value equality (avoids unfolding `env`). -/
theorem runsIn_var_eq {A : Oracle} {env : List Val} {i : ℕ} {v : Val}
    (hv : env.getD i .nil = v) : RunsIn A env (.var i) 1 v [] :=
  hv ▸ runsIn_var A env i

/-- `RunsIn` rule for `.constVal v`. -/
theorem runsIn_const (A : Oracle) (env : List Val) (v : Val) :
    RunsIn A env (.constVal v) (valSize v + 1) v [] := fun F hF => by
  rw [show F = (F - 1) + 1 by omega, evalProg]
  simp only [chargeCost, show valSize v ≤ F - 1 by omega, ↓reduceIte]
  exact ⟨_, rfl, by omega⟩

/-- `RunsIn` rule for `.prim op e`. -/
theorem runsIn_prim {A : Oracle} {env : List Val} {op : PrimOp} {e : WordProg}
    {B : ℕ} {v : Val} {tr : List Word} (h : RunsIn A env e B v tr) :
    RunsIn A env (.prim op e) (B + primCost op v + 1) (evalPrim op v) tr := fun F hF => by
  rcases h (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  have hch : chargeCost (evalPrim op v) (primCost op v) [] r₁ =
      some (evalPrim op v, [], r₁ - primCost op v) := by
    simp only [chargeCost, show primCost op v ≤ r₁ by omega, ↓reduceIte]
  refine ⟨r₁ - primCost op v, ?_, by omega⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  simpa using evalBind_some_intro (k := fun v' rem _ => chargeCost (evalPrim op v') (primCost op v') [] rem)
    hr₁ (evalProg_rem_le hr₁) hch (by omega)

/-- `RunsIn` rule for `.mkPair e₁ e₂`. -/
theorem runsIn_mkPair {A : Oracle} {env : List Val} {e₁ e₂ : WordProg}
    {B₁ B₂ : ℕ} {v₁ v₂ : Val} {tr₁ tr₂ : List Word}
    (h₁ : RunsIn A env e₁ B₁ v₁ tr₁) (h₂ : RunsIn A env e₂ B₂ v₂ tr₂) :
    RunsIn A env (.mkPair e₁ e₂) (B₁ + B₂ + valSize (.pair v₁ v₂) + 1)
      (.pair v₁ v₂) (tr₁ ++ tr₂) := fun F hF => by
  rcases h₁ (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  rcases h₂ r₁ (by omega) with ⟨r₂, hr₂, hge₂⟩
  have hch : chargeCost (.pair v₁ v₂) (valSize (.pair v₁ v₂)) [] r₂ =
      some (.pair v₁ v₂, [], r₂ - valSize (.pair v₁ v₂)) := by
    simp only [chargeCost, show valSize (.pair v₁ v₂) ≤ r₂ by omega, ↓reduceIte]
  have hinner := evalBind_some_intro
    (k := fun v₂' rem₂ _ => chargeCost (.pair v₁ v₂') (valSize (.pair v₁ v₂')) [] rem₂)
    hr₂ (evalProg_rem_le hr₂) hch (by omega)
  refine ⟨r₂ - valSize (.pair v₁ v₂), ?_, by omega⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  simpa using evalBind_some_intro
    (k := fun v₁' rem₁ _ => evalBind rem₁ (evalProg A rem₁ env e₂)
      fun v₂' rem₂ _ => chargeCost (.pair v₁' v₂') (valSize (.pair v₁' v₂')) [] rem₂)
    hr₁ (evalProg_rem_le hr₁) hinner (le_trans (by omega) (evalProg_rem_le hr₂))

/-- `RunsIn` rule for `.ite c t e`. -/
theorem runsIn_ite {A : Oracle} {env : List Val} {c t e : WordProg}
    {B₁ B₂ : ℕ} {vc v : Val} {tr₁ tr₂ : List Word}
    (h₁ : RunsIn A env c B₁ vc tr₁)
    (h₂ : RunsIn A env (if valIsTrue vc then t else e) B₂ v tr₂) :
    RunsIn A env (.ite c t e) (B₁ + B₂ + 1) v (tr₁ ++ tr₂) := fun F hF => by
  rcases h₁ (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  rcases h₂ r₁ (by omega) with ⟨r₂, hr₂, hge₂⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  exact ⟨r₂, evalBind_some_intro hr₁ (evalProg_rem_le hr₁) hr₂ (evalProg_rem_le hr₂), by omega⟩

/-- `RunsIn` rule for `.letIn e₁ e₂`. -/
theorem runsIn_letIn {A : Oracle} {env : List Val} {e₁ e₂ : WordProg}
    {B₁ B₂ : ℕ} {v₁ v₂ : Val} {tr₁ tr₂ : List Word}
    (h₁ : RunsIn A env e₁ B₁ v₁ tr₁) (h₂ : RunsIn A (v₁ :: env) e₂ B₂ v₂ tr₂) :
    RunsIn A env (.letIn e₁ e₂) (B₁ + B₂ + 1) v₂ (tr₁ ++ tr₂) := fun F hF => by
  rcases h₁ (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  rcases h₂ r₁ (by omega) with ⟨r₂, hr₂, hge₂⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  exact ⟨r₂, evalBind_some_intro hr₁ (evalProg_rem_le hr₁) hr₂ (evalProg_rem_le hr₂), by omega⟩

/-- `RunsIn` rule for `.query e`. -/
theorem runsIn_query {A : Oracle} {env : List Val} {e : WordProg}
    {B : ℕ} {v : Val} {tr : List Word} (h : RunsIn A env e B v tr) :
    RunsIn A env (.query e) (B + (valToWord v).length + 2)
      (boolVal (A (valToWord v))) (tr ++ [valToWord v]) := fun F hF => by
  rcases h (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  have hch : chargeCost (boolVal (A (valToWord v))) ((valToWord v).length + 1) [valToWord v] r₁ =
      some (boolVal (A (valToWord v)), [valToWord v], r₁ - ((valToWord v).length + 1)) := by
    simp only [chargeCost, show (valToWord v).length + 1 ≤ r₁ by omega, ↓reduceIte]
  rw [show F = (F - 1) + 1 by omega, evalProg]
  exact ⟨_, evalBind_some_intro hr₁ (evalProg_rem_le hr₁) hch (by omega), by omega⟩

/-- `RunsIn` rule for `.call arg sub`. -/
theorem runsIn_call {A : Oracle} {env : List Val} {arg sub : WordProg}
    {B₁ B₂ : ℕ} {va v : Val} {tr₁ tr₂ : List Word}
    (h₁ : RunsIn A env arg B₁ va tr₁) (h₂ : RunsIn A [va] sub B₂ v tr₂) :
    RunsIn A env (.call arg sub) (B₁ + B₂ + 1) v (tr₁ ++ tr₂) := fun F hF => by
  rcases h₁ (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  rcases h₂ r₁ (by omega) with ⟨r₂, hr₂, hge₂⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  exact ⟨r₂, evalBind_some_intro hr₁ (evalProg_rem_le hr₁) hr₂ (evalProg_rem_le hr₂), by omega⟩

/-- `RunsIn` rule for `.simProg e` on a well-typed quadruple `(code, (arg, (tbl, budget)))`. -/
theorem runsIn_simProg {A : Oracle} {env : List Val} {e : WordProg} {B : ℕ}
    {code budget : Word} {arg tbl : Val} {tr : List Word}
    (h : RunsIn A env e B (.pair (.word code) (.pair arg (.pair tbl (.word budget)))) tr) :
    RunsIn A env (.simProg e) (B + budget.length * (valSize tbl + 1) + 2)
      (match evalProg (lookupTable (decodeTable tbl)) budget.length [arg]
          (decodeWordProg (wordToNat code)) with
        | none => .nil
        | some (rv, _, _) => .pair (.word [true]) rv) tr := fun F hF => by
  rcases h (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  set cost := budget.length * (valSize tbl + 1) + 1
  have hle : cost ≤ r₁ := by omega
  have hr₁le := evalProg_rem_le hr₁
  refine ⟨r₁ - cost, ?_, by omega⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  unfold evalBind; rw [hr₁]; dsimp only
  rw [min_eq_left hr₁le]; simp only [cost, hle, ↓reduceDIte, List.append_nil,
    min_eq_left (by omega : r₁ - cost ≤ r₁)]

/-- `RunsIn` rule for `.repeatW cntInit step` with a step invariant `inv` and trace predicate `P`. -/
theorem runsIn_repeatW {A : Oracle} {env : List Val} {cntInit step : WordProg}
    {B₀ Bstep : ℕ} {cnt : Word} {init : Val} {tr₀ : List Word}
    (inv : ℕ → Val → Prop) (P : Word → Prop)
    (h₀ : RunsIn A env cntInit B₀ (.pair (.word cnt) init) tr₀)
    (hinv₀ : inv 0 init)
    (hstep : ∀ j acc, j < cnt.length → inv j acc →
      ∃ acc' tr', RunsIn A (acc :: env) step Bstep acc' tr' ∧ inv (j + 1) acc' ∧ ∀ q ∈ tr', P q) :
    ∃ acc tr', RunsIn A env (.repeatW cntInit step)
      (B₀ + cnt.length * (Bstep + 1) + 2) acc (tr₀ ++ tr') ∧
      inv cnt.length acc ∧ ∀ q ∈ tr', P q := by
  have hloop : ∀ (rem j : ℕ) (acc : Val), j + rem ≤ cnt.length → inv j acc →
      ∃ acc' tr', (∀ F, rem * (Bstep + 1) + 1 ≤ F →
        ∃ r, evalRepeat A F env step rem acc = some (acc', tr', r) ∧
          F - (rem * (Bstep + 1) + 1) ≤ r) ∧
        inv (j + rem) acc' ∧ ∀ q ∈ tr', P q := by
    intro rem; induction rem with
    | zero =>
        intro j acc _ hinv
        refine ⟨acc, [], fun F hF => ?_, hinv, fun _ h => by cases h⟩
        rw [show F = (F - 1) + 1 by omega, evalRepeat]
        exact ⟨F - 1, rfl, by omega⟩
    | succ t ih =>
        intro j acc hj hinv
        rcases hstep j acc (by omega) hinv with ⟨acc1, tr1, hr1, hinv1, hP1⟩
        rcases ih (j + 1) acc1 (by omega) hinv1 with ⟨acc2, tr2, hr2, hinv2, hP2⟩
        refine ⟨acc2, tr1 ++ tr2, fun F hF => ?_,
          by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hinv2,
          fun q hq => by rcases List.mem_append.mp hq with hq | hq; exact hP1 q hq; exact hP2 q hq⟩
        have hmul : (t + 1) * (Bstep + 1) = t * (Bstep + 1) + Bstep + 1 := by ring
        rcases hr1 (F - 1) (by omega) with ⟨r1, hev1, hge1⟩
        rcases hr2 r1 (by omega) with ⟨r2, hev2, hge2⟩
        rw [show F = (F - 1) + 1 by omega, evalRepeat]
        exact ⟨r2, evalBind_some_intro hev1 (evalProg_rem_le hev1) hev2 (evalRepeat_rem_le hev2),
          by omega⟩
  rcases hloop cnt.length 0 init (by omega) hinv₀ with ⟨acc, tr', hrep, hinvEnd, hP⟩
  refine ⟨acc, tr', fun F hF => ?_, by simpa using hinvEnd, hP⟩
  rcases h₀ (F - 1) (by omega) with ⟨r₁, hr₁, hge₁⟩
  rcases hrep r₁ (by omega) with ⟨r₂, hr₂, hge₂⟩
  rw [show F = (F - 1) + 1 by omega, evalProg]
  exact ⟨r₂, evalBind_some_intro hr₁ (evalProg_rem_le hr₁) hr₂ (evalRepeat_rem_le hr₂), by omega⟩


/-! ## Section 6: Finite-Support Weighted Martingales and Unary/Rational `WordProg` Combinators -/

/-- Helper: bit-size upper bound for a natural-number cast `(n : ℚ)`. -/
theorem ratMaxLog_nat_cast_le (n : ℕ) : ratMaxLog (n : ℚ) ≤ Nat.log 2 (n + 1) + 2 := by
  unfold ratMaxLog
  have hnum : ((n : ℚ).num.natAbs) = n := by simp
  have hden : (n : ℚ).den = 1 := by simp
  rw [hnum, hden]
  have hlog2 : Nat.log 2 (1 + 1) = 1 := by decide
  omega

/-- Helper: bit-size upper bound for `(2 : ℚ) ^ m`. -/
theorem ratMaxLog_two_pow_le (m : ℕ) : ratMaxLog ((2 : ℚ) ^ m) ≤ m + 3 := by
  have hcast : ((2 : ℚ) ^ m) = ((2 ^ m : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast]
  have h1 := ratMaxLog_nat_cast_le (2 ^ m)
  have h2 : Nat.log 2 (2 ^ m + 1) ≤ m + 1 := by
    have hlt : 2 ^ m + 1 < 2 ^ (m + 2) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ, pow_succ]; omega
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr hlt)
  omega

/-- **Finite-Support Weighted-Sum Martingale (`sparseSumMart`):**
Combines a countable family of exact unit martingales `G i` (each remaining `1` for `w.length ≤ i`)
with non-negative weights `wt i` summing to `≤ 1` into a single exact martingale. -/
def sparseSumMart (wt : ℕ → ℚ) (G : ℕ → RatMartingale) (w : List Bool) : ℚ :=
  1 + ∑ i ∈ Finset.range w.length, wt i * (G i w - 1)

/-- `sparseSumMart wt G` is an exact rational martingale whenever each `G i` is a martingale that
remains `1` up to length `i` and `∑ i < M, wt i ≤ 1`. -/
theorem isMartingale_sparseSumMart {wt : ℕ → ℚ} {G : ℕ → RatMartingale}
    (hwt_nn : ∀ i, 0 ≤ wt i) (hwt_sum : ∀ M, (∑ i ∈ Finset.range M, wt i) ≤ 1)
    (hG : ∀ i, IsMartingale (G i))
    (hdelay : ∀ i w, w.length ≤ i → G i w = 1) :
    IsMartingale (sparseSumMart wt G) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold sparseSumMart
    have hrew : 1 + ∑ i ∈ Finset.range w.length, wt i * (G i w - 1) =
        (1 - ∑ i ∈ Finset.range w.length, wt i) + ∑ i ∈ Finset.range w.length, wt i * G i w := by
      have h1 : ∑ i ∈ Finset.range w.length, wt i * (G i w - 1) =
          (∑ i ∈ Finset.range w.length, wt i * G i w) - ∑ i ∈ Finset.range w.length, wt i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [hrew]
    have h1 : 0 ≤ 1 - ∑ i ∈ Finset.range w.length, wt i := sub_nonneg.mpr (hwt_sum w.length)
    have h2 : 0 ≤ ∑ i ∈ Finset.range w.length, wt i * G i w :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hwt_nn i) ((hG i).1 w)
    linarith
  · unfold sparseSumMart
    simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have htop : wt w.length * (G w.length (w ++ [false]) - 1) +
        wt w.length * (G w.length (w ++ [true]) - 1) = 0 := by
      have hm := (hG w.length).2 w
      rw [hdelay w.length w (le_refl _)] at hm
      calc wt w.length * (G w.length (w ++ [false]) - 1) +
            wt w.length * (G w.length (w ++ [true]) - 1)
          = wt w.length * (G w.length (w ++ [false]) + G w.length (w ++ [true]) - 2) := by ring
        _ = wt w.length * (2 * 1 - 2) := by rw [← hm]
        _ = 0 := by ring
    have hsum : (∑ i ∈ Finset.range w.length, wt i * (G i (w ++ [false]) - 1)) +
        (∑ i ∈ Finset.range w.length, wt i * (G i (w ++ [true]) - 1)) =
        2 * ∑ i ∈ Finset.range w.length, wt i * (G i w - 1) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm := (hG i).2 w
      calc wt i * (G i (w ++ [false]) - 1) + wt i * (G i (w ++ [true]) - 1)
          = wt i * (G i (w ++ [false]) + G i (w ++ [true]) - 2) := by ring
        _ = wt i * (2 * G i w - 2) := by rw [← hm]
        _ = 2 * (wt i * (G i w - 1)) := by ring
    linarith

/-- Lower bound: `sparseSumMart wt G w ≥ wt i₀ * G i₀ w` for every `i₀ < w.length`. -/
theorem sparseSumMart_ge_term {wt : ℕ → ℚ} {G : ℕ → RatMartingale}
    (hwt_nn : ∀ i, 0 ≤ wt i) (hwt_sum : ∀ M, (∑ i ∈ Finset.range M, wt i) ≤ 1)
    (hG_nn : ∀ i w, 0 ≤ G i w) {w : List Bool} {i₀ : ℕ} (hi₀ : i₀ < w.length) :
    wt i₀ * G i₀ w ≤ sparseSumMart wt G w := by
  unfold sparseSumMart
  have hrew : 1 + ∑ i ∈ Finset.range w.length, wt i * (G i w - 1) =
      (1 - ∑ i ∈ Finset.range w.length, wt i) + ∑ i ∈ Finset.range w.length, wt i * G i w := by
    have h1 : ∑ i ∈ Finset.range w.length, wt i * (G i w - 1) =
        (∑ i ∈ Finset.range w.length, wt i * G i w) - ∑ i ∈ Finset.range w.length, wt i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hrew]
  have h1 : 0 ≤ 1 - ∑ i ∈ Finset.range w.length, wt i := sub_nonneg.mpr (hwt_sum w.length)
  have h2 : wt i₀ * G i₀ w ≤ ∑ i ∈ Finset.range w.length, wt i * G i w :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hwt_nn i) (hG_nn i w)) (Finset.mem_range.mpr hi₀)
  linarith

/-- Oracle-free `WordProg` mapping `[.word (zerosWord m)]` to `.rat ((2 : ℚ) ^ m)`. -/
def pow2RatProg : WordProg :=
  .repeatW (.mkPair (.var 0) (.constVal (.rat 1)))
    (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))

/-- `pow2RatProg` is oracle-free. -/
theorem pow2RatProg_isOracleFree : pow2RatProg.isOracleFree = true := rfl

/-- `pow2RatProg` computes `.rat ((2 : ℚ) ^ m)` in quadratic fuel in `m`. -/
theorem runsIn_pow2RatProg (A : Oracle) (m : ℕ) :
    RunsIn A [.word (zerosWord m)] pow2RatProg ((m + 1) * (6 * m + 40) + 20)
      (.rat ((2 : ℚ) ^ m)) [] := by
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  have hsz2 : ratSize 2 ≤ 4 := le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
  have hcnt := runsIn_mkPair
    (runsIn_var_eq (A := A) (env := [.word (zerosWord m)]) (i := 0) (v := .word (zerosWord m)) rfl)
    (runsIn_const A [.word (zerosWord m)] (.rat 1))
  simp only [List.append_nil] at hcnt
  set Bstep := 6 * m + 36
  have hstep : ∀ j acc, j < (zerosWord m).length → acc = .rat ((2 : ℚ) ^ j) →
      ∃ acc' tr', RunsIn A (acc :: [.word (zerosWord m)])
          (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2)))) Bstep acc' tr' ∧
        acc' = .rat ((2 : ℚ) ^ (j + 1)) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hjm : j < m := by simpa [zerosWord] using hj
    have hmul := runsIn_prim (op := .ratMul)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := [.rat ((2 : ℚ) ^ j), .word (zerosWord m)])
          (i := 0) (v := .rat ((2 : ℚ) ^ j)) rfl)
        (runsIn_const A [.rat ((2 : ℚ) ^ j), .word (zerosWord m)] (.rat 2)))
    have hp : (2 : ℚ) ^ j * 2 = (2 : ℚ) ^ (j + 1) := (pow_succ (2 : ℚ) j).symm
    simp only [evalPrim, valToRat, List.append_nil, hp] at hmul
    refine ⟨_, [], runsIn_mono hmul ?_, rfl, fun _ h => by cases h⟩
    have hszJ : ratSize ((2 : ℚ) ^ j) ≤ 2 * j + 8 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_two_pow_le j; omega)
    have hszJ1 : ratSize ((2 : ℚ) ^ (j + 1)) ≤ 2 * (j + 1) + 8 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_two_pow_le (j + 1); omega)
    simp only [primCost, evalPrim, valToRat, valSize, hp, Bstep]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .rat ((2 : ℚ) ^ j)) (fun _ => False)
    hcnt (by simp) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  refine runsIn_mono hrep ?_
  have hexp : (m + 1) * (6 * m + 40) = m * (6 * m + 40) + (6 * m + 40) := by ring
  have hm1 : m * (Bstep + 1) ≤ m * (6 * m + 40) := Nat.mul_le_mul_left m (by dsimp only [Bstep]; omega)
  simp only [valSize, List.length_replicate]
  omega

/-- Oracle-free `WordProg` mapping `[.word (zerosWord m)]` to `.rat ((1 / 2 : ℚ) ^ m)`. -/
def halfPowRatProg : WordProg :=
  .repeatW (.mkPair (.var 0) (.constVal (.rat 1)))
    (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat (1 / 2)))))

/-- `halfPowRatProg` is oracle-free. -/
theorem halfPowRatProg_isOracleFree : halfPowRatProg.isOracleFree = true := rfl

/-- `halfPowRatProg` computes `.rat ((1 / 2 : ℚ) ^ m)` in quadratic fuel in `m`. -/
theorem runsIn_halfPowRatProg (A : Oracle) (m : ℕ) :
    RunsIn A [.word (zerosWord m)] halfPowRatProg ((m + 1) * (6 * m + 40) + 20)
      (.rat ((1 / 2 : ℚ) ^ m)) [] := by
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  have hszH : ratSize (1 / 2 : ℚ) ≤ 6 :=
    le_trans (ratSize_le_ratMaxLog _) (by have h := ratMaxLog_half_pow 1; simp only [pow_one] at h; omega)
  have hcnt := runsIn_mkPair
    (runsIn_var_eq (A := A) (env := [.word (zerosWord m)]) (i := 0) (v := .word (zerosWord m)) rfl)
    (runsIn_const A [.word (zerosWord m)] (.rat 1))
  simp only [List.append_nil] at hcnt
  set Bstep := 6 * m + 36
  have hstep : ∀ j acc, j < (zerosWord m).length → acc = .rat ((1 / 2 : ℚ) ^ j) →
      ∃ acc' tr', RunsIn A (acc :: [.word (zerosWord m)])
          (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat (1 / 2))))) Bstep acc' tr' ∧
        acc' = .rat ((1 / 2 : ℚ) ^ (j + 1)) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hjm : j < m := by simpa [zerosWord] using hj
    have hmul := runsIn_prim (op := .ratMul)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := [.rat ((1 / 2 : ℚ) ^ j), .word (zerosWord m)])
          (i := 0) (v := .rat ((1 / 2 : ℚ) ^ j)) rfl)
        (runsIn_const A [.rat ((1 / 2 : ℚ) ^ j), .word (zerosWord m)] (.rat (1 / 2))))
    have hp : (1 / 2 : ℚ) ^ j * (1 / 2 : ℚ) = (1 / 2 : ℚ) ^ (j + 1) := (pow_succ (1 / 2 : ℚ) j).symm
    simp only [evalPrim, valToRat, List.append_nil, hp] at hmul
    refine ⟨_, [], runsIn_mono hmul ?_, rfl, fun _ h => by cases h⟩
    have hszJ : ratSize ((1 / 2 : ℚ) ^ j) ≤ 2 * j + 4 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow j; omega)
    have hszJ1 : ratSize ((1 / 2 : ℚ) ^ (j + 1)) ≤ 2 * (j + 1) + 4 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow (j + 1); omega)
    simp only [primCost, evalPrim, valToRat, valSize, hp, Bstep]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .rat ((1 / 2 : ℚ) ^ j)) (fun _ => False)
    hcnt (by simp) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  refine runsIn_mono hrep ?_
  have hexp : (m + 1) * (6 * m + 40) = m * (6 * m + 40) + (6 * m + 40) := by ring
  have hm1 : m * (Bstep + 1) ≤ m * (6 * m + 40) := Nat.mul_le_mul_left m (by dsimp only [Bstep]; omega)
  simp only [valSize, List.length_replicate]
  omega

/-- Exact length of `natToWord n` equals `Nat.log 2 (n + 1)`. -/
theorem natToWord_length_eq_log2 (n : ℕ) : (natToWord n).length = Nat.log 2 (n + 1) := by
  have hb := wordToNat_bounds (natToWord n)
  rw [wordToNat_natToWord] at hb
  have hpow1 : 1 ≤ 2 ^ (natToWord n).length := Nat.one_le_pow _ _ (by omega)
  have hpow2 : 1 ≤ 2 ^ ((natToWord n).length + 1) := Nat.one_le_pow _ _ (by omega)
  have hle : (natToWord n).length ≤ Nat.log 2 (n + 1) :=
    Nat.le_log_of_pow_le (by omega) (by omega)
  have hlt : Nat.log 2 (n + 1) < (natToWord n).length + 1 :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by omega)
  omega

/-- Oracle-free `WordProg` mapping `[.word x]` to `.word (zerosWord (Nat.log 2 (|x| + 1) + 1))`. -/
def log2UnaryProg : WordProg :=
  .prim .consFalse (.prim .wordLenUnary
    (.repeatW (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal (.word [])))
      (.prim .nextW (.var 0))))

/-- `log2UnaryProg` is oracle-free. -/
theorem log2UnaryProg_isOracleFree : log2UnaryProg.isOracleFree = true := rfl

/-- `log2UnaryProg` computes `zerosWord (Nat.log 2 (|x| + 1) + 1)` in quadratic fuel. -/
theorem runsIn_log2UnaryProg (A : Oracle) (x : Word) :
    RunsIn A [.word x] log2UnaryProg ((x.length + 1) * (4 * x.length + 30) + 40)
      (.word (zerosWord (Nat.log 2 (x.length + 1) + 1))) [] := by
  have hcnt := runsIn_mkPair
    (runsIn_prim (op := .wordLenUnary)
      (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl))
    (runsIn_const A [.word x] (.word []))
  simp only [evalPrim, valToWord, List.append_nil] at hcnt
  set Bstep := 4 * x.length + 20
  have hstep : ∀ j acc, j < (zerosWord x.length).length → acc = .word (natToWord j) →
      ∃ acc' tr', RunsIn A (acc :: [.word x]) (.prim .nextW (.var 0)) Bstep acc' tr' ∧
        acc' = .word (natToWord (j + 1)) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hjx : j < x.length := by simpa [zerosWord] using hj
    have hnx := runsIn_prim (op := .nextW)
      (runsIn_var_eq (A := A) (env := [.word (natToWord j), .word x]) (i := 0)
        (v := .word (natToWord j)) rfl)
    have hnext : nextWord (natToWord j) = natToWord (j + 1) := by simp [nextWord, wordToNat_natToWord]
    simp only [evalPrim, valToWord, hnext] at hnx
    refine ⟨_, [], runsIn_mono hnx ?_, rfl, fun _ h => by cases h⟩
    have hlen : (natToWord (j + 1)).length ≤ j + 1 := by
      rw [natToWord_length_eq_log2]
      have hlt : j + 2 < 2 ^ (j + 2) := by
        have h1 := nat_le_two_pow (j + 1)
        have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
    simp only [primCost, evalPrim, valToWord, valSize, hnext, Bstep]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .word (natToWord j)) (fun _ => False)
    hcnt (by simp) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hwl := runsIn_prim (op := .wordLenUnary) hrep
  simp only [evalPrim, valToWord, natToWord_length_eq_log2] at hwl
  have hcf := runsIn_prim (op := .consFalse) hwl
  have hzw : false :: zerosWord (Nat.log 2 (x.length + 1)) =
      zerosWord (Nat.log 2 (x.length + 1) + 1) := rfl
  simp only [evalPrim, valToWord, hzw] at hcf
  refine runsIn_mono hcf ?_
  have hlog : Nat.log 2 (x.length + 1) ≤ x.length :=
    Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr Nat.lt_two_pow_self)
  have hexp : (x.length + 1) * (4 * x.length + 30) =
      x.length * (4 * x.length + 30) + (4 * x.length + 30) := by ring
  have hm : x.length * (Bstep + 1) ≤ x.length * (4 * x.length + 30) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
    List.length_nil, List.length_cons, natToWord_length_eq_log2]
  omega

/-- Oracle-free `WordProg` mapping `[.word (zerosWord m)]` to `.word (zerosWord (c * m))`. -/
def mulConstUnaryProg (c : ℕ) : WordProg :=
  .repeatW (.mkPair (.constVal (.word (zerosWord c))) (.constVal (.word [])))
    (.prim .concatWord (.mkPair (.var 0) (.var 1)))

/-- `mulConstUnaryProg c` is oracle-free. -/
theorem mulConstUnaryProg_isOracleFree (c : ℕ) : (mulConstUnaryProg c).isOracleFree = true := rfl

/-- `mulConstUnaryProg c` computes `zerosWord (c * m)` in fuel `O(c^2 * m)`. -/
theorem runsIn_mulConstUnaryProg (A : Oracle) (c m : ℕ) :
    RunsIn A [.word (zerosWord m)] (mulConstUnaryProg c) ((c + 1) * (4 * c * m + 4 * m + 30) + 40)
      (.word (zerosWord (c * m))) [] := by
  have hcnt := runsIn_mkPair (runsIn_const A [.word (zerosWord m)] (.word (zerosWord c)))
    (runsIn_const A [.word (zerosWord m)] (.word []))
  simp only [List.append_nil] at hcnt
  set Bstep := 4 * c * m + 4 * m + 20
  have hstep : ∀ j acc, j < (zerosWord c).length → acc = .word (zerosWord (j * m)) →
      ∃ acc' tr', RunsIn A (acc :: [.word (zerosWord m)])
          (.prim .concatWord (.mkPair (.var 0) (.var 1))) Bstep acc' tr' ∧
        acc' = .word (zerosWord ((j + 1) * m)) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hjc : j < c := by simpa [zerosWord] using hj
    have hcat := runsIn_prim (op := .concatWord)
      (runsIn_mkPair
        (runsIn_var_eq (A := A) (env := [.word (zerosWord (j * m)), .word (zerosWord m)])
          (i := 0) (v := .word (zerosWord (j * m))) rfl)
        (runsIn_var_eq (A := A) (env := [.word (zerosWord (j * m)), .word (zerosWord m)])
          (i := 1) (v := .word (zerosWord m)) rfl))
    have hzw : zerosWord (j * m) ++ zerosWord m = zerosWord ((j + 1) * m) := by
      simp only [zerosWord, ← List.replicate_add]; congr 1; ring
    simp only [evalPrim, valToWord, List.append_nil, hzw] at hcat
    refine ⟨_, [], runsIn_mono hcat ?_, rfl, fun _ h => by cases h⟩
    have h1 : j * m ≤ c * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (j + 1) * m ≤ c * m := Nat.mul_le_mul_right m (by omega)
    have h4cm : 4 * c * m = 4 * (c * m) := by ring
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
      List.length_append, Bstep]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (j * m))) (fun _ => False)
    hcnt (by simp [zerosWord]) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  refine runsIn_mono hrep ?_
  have hexp : (c + 1) * (4 * c * m + 4 * m + 30) =
      c * (4 * c * m + 4 * m + 30) + (4 * c * m + 4 * m + 30) := by ring
  have hm1 : c * (Bstep + 1) ≤ c * (4 * c * m + 4 * m + 30) :=
    Nat.mul_le_mul_left c (by dsimp only [Bstep]; omega)
  have hcm : 3 * c ≤ c * (4 * c * m + 4 * m + 30) - c * (Bstep + 1) := by
    have h1 : c * (4 * c * m + 4 * m + 30) = c * (Bstep + 1) + 9 * c := by dsimp only [Bstep]; ring
    omega
  simp only [valSize, List.length_replicate, List.length_nil]
  omega

/-- Helper: `doubleWordBits (zerosWord n) = zerosWord (2 * n)`. -/
theorem doubleWordBits_zerosWord : ∀ n : ℕ, doubleWordBits (zerosWord n) = zerosWord (2 * n)
  | 0 => rfl
  | n + 1 => by
      have h1 : zerosWord (n + 1) = false :: zerosWord n := rfl
      have h2 : zerosWord (2 * (n + 1)) = false :: false :: zerosWord (2 * n) := by
        simp [zerosWord, show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ]
      rw [h1, doubleWordBits, doubleWordBits_zerosWord n, h2]

/-- Ceiling `r`-th root `⌈n^{1/r}⌉` computed by bounded search over `0..n`. -/
def natRootCeil (r n : ℕ) : ℕ :=
  ((List.range (n + 1)).find? (fun m => decide (n ≤ m ^ r))).getD n

/-- `natRootCeil r n ≤ n`. -/
theorem natRootCeil_le (r n : ℕ) : natRootCeil r n ≤ n := by
  unfold natRootCeil
  cases hf : (List.range (n + 1)).find? (fun m => decide (n ≤ m ^ r)) with
  | none => exact le_refl n
  | some m =>
      simp only [Option.getD_some]
      have hm := List.mem_of_find?_eq_some hf
      have := List.mem_range.mp hm; omega

/-- For `r ≥ 1`, `n ≤ (natRootCeil r n) ^ r`. -/
theorem le_pow_natRootCeil {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : n ≤ (natRootCeil r n) ^ r := by
  unfold natRootCeil
  cases hf : (List.range (n + 1)).find? (fun m => decide (n ≤ m ^ r)) with
  | none =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.le_self_pow (by omega) n
  | some m =>
      have hp := List.find?_some hf
      exact of_decide_eq_true hp

/-- Minimality: if `n ≤ m ^ r`, then `natRootCeil r n ≤ m`. -/
theorem natRootCeil_le_of_le_pow {r n m : ℕ} (h : n ≤ m ^ r) : natRootCeil r n ≤ m := by
  by_cases hmn : n ≤ m
  · exact le_trans (natRootCeil_le r n) hmn
  · unfold natRootCeil
    have hex : ∃ k ∈ List.range (n + 1), decide (n ≤ k ^ r) = true :=
      ⟨m, List.mem_range.mpr (by omega), decide_eq_true h⟩
    cases hf : (List.range (n + 1)).find? (fun k => decide (n ≤ k ^ r)) with
    | none =>
        rcases hex with ⟨k, hk, hpk⟩
        exact absurd hpk (by simpa using List.find?_eq_none.mp hf k hk)
    | some k =>
        simp only [Option.getD_some]
        by_contra hgt; push Not at hgt
        have hlt_k : m < k := hgt
        have hfind := List.find?_eq_some_iff_append.mp hf
        rcases hfind with ⟨_, xs, ys, hsplit, hnone⟩
        have hmem_m : m ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
        rw [hsplit, List.mem_append, List.mem_cons] at hmem_m
        have hidxY : ∀ u ∈ ys, k < u := by
          intro u hu
          have hpair : (List.range (n + 1)).Pairwise (· < ·) := List.pairwise_lt_range
          rw [hsplit] at hpair
          have := List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1
          exact this.1 u hu
        rcases hmem_m with hxs | rfl | hys
        · exact absurd (decide_eq_true h) (by simpa using hnone m hxs)
        · exact lt_irrefl _ hlt_k
        · exact lt_asymm hlt_k (hidxY m hys)

/-- Counting over `wordsOfLen r` matches counting over the length-lex range `[2^r - 1, 2^(r+1) - 1)`. -/
theorem count_wordsOfLen_eq_range (r : ℕ) (P : Word → Bool) :
    ((wordsOfLen r).filter P).length =
      (((List.range (2 ^ r)).map (fun j => natToWord (2 ^ r - 1 + j))).filter P).length := by
  set ws := (List.range (2 ^ r)).map (fun j => natToWord (2 ^ r - 1 + j))
  have hp : ws.Pairwise (fun u v => wordToNat u < wordToNat v) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {u v} huv => by
      simp [wordToNat_natToWord, huv])
  have hnd : ws.Nodup := hp.imp (fun {u v} h => fun (heq : u = v) => lt_irrefl _ (heq ▸ h))
  have hperm : (wordsOfLen r).Perm ws := by
    rw [List.perm_ext_iff_of_nodup (wordsOfLen_nodup r) hnd]
    intro w
    rw [mem_wordsOfLen_iff, List.mem_map]
    constructor
    · intro hw
      have hb := wordToNat_bounds w; rw [hw] at hb
      refine ⟨wordToNat w - (2 ^ r - 1), List.mem_range.mpr (by rw [pow_succ] at hb; omega), ?_⟩
      have hge : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
      have heq : 2 ^ r - 1 + (wordToNat w - (2 ^ r - 1)) = wordToNat w := by omega
      rw [heq, natToWord_wordToNat]
    · rintro ⟨j, hj, rfl⟩
      have hjm : j < 2 ^ r := List.mem_range.mp hj
      have hge : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
      have h1 := (natToWord_length_ge_iff (2 ^ r - 1 + j) r).mpr (by omega)
      have h2 := (natToWord_length_le_iff (2 ^ r - 1 + j) r).mpr (by rw [pow_succ]; omega)
      omega
  exact (hperm.filter P).length_eq

/-- Helper: `c * (n + 2) ^ k ≤ c * 2 ^ k * (n + 1) ^ k` for bounding `BPP` polynomial lengths. -/
theorem mul_add_two_pow_le (c k n : ℕ) : c * (n + 2) ^ k ≤ (c * 2 ^ k) * (n + 1) ^ k := by
  rw [Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

/-- Helper: `a + b ≤ 2 ^ (max e₁ e₂ + 1)` whenever `a ≤ 2 ^ e₁` and `b ≤ 2 ^ e₂`. -/
theorem add_le_pow_two_max_succ {a b e₁ e₂ : ℕ} (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) :
    a + b ≤ 2 ^ (max e₁ e₂ + 1) := by
  have h1 : a ≤ 2 ^ max e₁ e₂ := le_trans ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : b ≤ 2 ^ max e₁ e₂ := le_trans hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]; omega

/-- Helper: `a * b ≤ 2 ^ (e₁ + e₂)` whenever `a ≤ 2 ^ e₁` and `b ≤ 2 ^ e₂`. -/
theorem mul_le_pow_two_add {a b e₁ e₂ : ℕ} (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) :
    a * b ≤ 2 ^ (e₁ + e₂) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

/-- Length-lex ordering on unary zero words matches natural-number ordering. -/
theorem wordToNat_zerosWord_le_iff (a b : ℕ) :
    wordToNat (zerosWord a) ≤ wordToNat (zerosWord b) ↔ a ≤ b := by
  rw [wordToNat_zerosWord, wordToNat_zerosWord]
  constructor
  · intro h; by_contra hgt; push Not at hgt
    have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ] at h1; omega
  · intro h
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h; omega

/-- Oracle-free `WordProg` dropping `k` leading bits from `[.word w]`. -/
def dropNProg : ℕ → WordProg
  | 0 => .var 0
  | k + 1 => .prim .tailWord (dropNProg k)

/-- `dropNProg k` is oracle-free for every `k`. -/
theorem dropNProg_isOracleFree : ∀ k : ℕ, (dropNProg k).isOracleFree = true
  | 0 => rfl
  | k + 1 => by simp [dropNProg, WordProg.isOracleFree, dropNProg_isOracleFree k]

/-- `dropNProg k` drops `k` leading bits of `w` in linear fuel `k * (|w| + 2) + 2`. -/
theorem runsIn_dropNProg (A : Oracle) (w : Word) : ∀ k : ℕ,
    RunsIn A [.word w] (dropNProg k) (k * (w.length + 2) + 2) (.word (w.drop k)) []
  | 0 => by
      simp only [dropNProg, List.drop_zero, zero_mul, zero_add]
      exact runsIn_mono (runsIn_var_eq (A := A) (env := [.word w]) (i := 0) (v := .word w) rfl) (by omega)
  | k + 1 => by
      have htail : (w.drop k).tail = w.drop (k + 1) := by
        clear A; induction w generalizing k with
        | nil => simp
        | cons _ t ih => cases k with | zero => simp | succ k => simp [ih]
      have h1 := runsIn_prim (op := .tailWord) (runsIn_dropNProg A w k)
      simp only [evalPrim, valToWord, htail] at h1
      refine runsIn_mono h1 ?_
      have hpc : primCost .tailWord (.word (w.drop k)) = (w.drop (k + 1)).length + 1 := by
        simp [primCost, evalPrim, valToWord, valSize, htail]
      have hlen : (w.drop (k + 1)).length ≤ w.length := by simp
      have hmul : (k + 1) * (w.length + 2) = k * (w.length + 2) + w.length + 2 := by ring
      rw [hpc]; omega

/-- Prepending a constant word prefix `pref` preserves `InPA A`. -/
theorem inPA_comp_prefix {A : Oracle} {L : Lang} (pref : Word) (hL : InPA A L) :
    InPA A (fun x => L (pref ++ x)) := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨.call (.prim .concatWord (.mkPair (.constVal (.word pref)) (.var 0))) p,
    c * (pref.length + 1) ^ k + 4 * pref.length + 20, k + 1, fun x => ?_⟩
  rcases hp (pref ++ x) with ⟨tr, r, hr⟩
  have hcat := runsIn_prim (op := .concatWord)
    (runsIn_mkPair (runsIn_const A [.word x] (.word pref))
      (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl))
  simp only [evalPrim, valToWord, List.append_nil] at hcat
  have hcall := runsIn_call hcat (runsIn_of_eval hr)
  simp only [List.nil_append] at hcall
  have hrun : RunsIn A [.word x]
      (.call (.prim .concatWord (.mkPair (.constVal (.word pref)) (.var 0))) p)
      ((c * (pref.length + 1) ^ k + 4 * pref.length + 20) * (x.length + 1) ^ (k + 1))
      (boolVal (L (pref ++ x))) tr := by
    refine runsIn_mono hcall ?_
    set n := x.length + 1
    have hlen : (pref ++ x).length + 1 ≤ (pref.length + 1) * n := by
      simp only [List.length_append, n]; nlinarith
    have hpow1 : ((pref ++ x).length + 1) ^ k ≤ (pref.length + 1) ^ k * n ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hlen k
    have hpow2 : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn1 : n ≤ n ^ (k + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ k + 1)
    have h1 : c * ((pref ++ x).length + 1) ^ k ≤ c * (pref.length + 1) ^ k * n ^ (k + 1) := by
      calc c * ((pref ++ x).length + 1) ^ k ≤ c * ((pref.length + 1) ^ k * n ^ k) :=
            Nat.mul_le_mul_left c hpow1
        _ = c * (pref.length + 1) ^ k * n ^ k := by ring
        _ ≤ c * (pref.length + 1) ^ k * n ^ (k + 1) := Nat.mul_le_mul_left _ hpow2
    have h2 : (4 * pref.length + 20) * n ≤ (4 * pref.length + 20) * n ^ (k + 1) :=
      Nat.mul_le_mul_left _ hn1
    have hexp : (c * (pref.length + 1) ^ k + 4 * pref.length + 20) * n ^ (k + 1) =
        c * (pref.length + 1) ^ k * n ^ (k + 1) + (4 * pref.length + 20) * n ^ (k + 1) := by ring
    simp only [primCost, evalPrim, valToWord, valSize, List.length_append] at h1 ⊢
    have hpl : pref.length ≤ pref.length * n := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : (4 * pref.length + 20) * n = 4 * (pref.length * n) + 20 * n := by ring
    dsimp only [n] at *; omega
  rcases hrun.eval with ⟨rem, hrem⟩
  exact ⟨tr, rem, hrem⟩

/-- Split a word at its first `true` bit into `(leadingFalseCount, suffix)`, or `none` if none. -/
def splitFirstTrue : Word → Option (ℕ × Word)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest => (splitFirstTrue rest).map fun p => (p.1 + 1, p.2)

/-- `splitFirstTrue` inverts prepending `zerosWord k ++ [true]`. -/
theorem splitFirstTrue_zerosWord_true : ∀ (k : ℕ) (rest : Word),
    splitFirstTrue (zerosWord k ++ true :: rest) = some (k, rest)
  | 0, rest => rfl
  | k + 1, rest => by
      have h : zerosWord (k + 1) ++ true :: rest = false :: (zerosWord k ++ true :: rest) := rfl
      rw [h, splitFirstTrue, splitFirstTrue_zerosWord_true k rest]; rfl

/-- If `splitFirstTrue w = some (k, rest)`, then `w = zerosWord k ++ true :: rest`. -/
theorem eq_zerosWord_true_of_splitFirstTrue : ∀ {w rest : Word} {k : ℕ},
    splitFirstTrue w = some (k, rest) → w = zerosWord k ++ true :: rest
  | [], _, _, h => by simp [splitFirstTrue] at h
  | true :: t, rest, k, h => by
      simp [splitFirstTrue] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | false :: t, rest, k, h => by
      simp only [splitFirstTrue, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨k', r'⟩, h', heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have ih := eq_zerosWord_true_of_splitFirstTrue h'
      change false :: t = false :: (zerosWord k' ++ true :: r')
      rw [ih]

/-- If `splitFirstTrue w = none`, then every bit of `w` is `false` (`w = zerosWord w.length`). -/
theorem eq_zerosWord_of_splitFirstTrue_none : ∀ {w : Word},
    splitFirstTrue w = none → w = zerosWord w.length
  | [], _ => rfl
  | true :: _, h => by simp [splitFirstTrue] at h
  | false :: t, h => by
      simp only [splitFirstTrue, Option.map_eq_none_iff] at h
      have ih := eq_zerosWord_of_splitFirstTrue_none h
      change false :: t = false :: zerosWord t.length
      exact congrArg (false :: ·) ih

/-- Loop step of `splitFirstTrueProg` tracking `(found, (zerosWord k, (natToWord k, rem)))`. -/
def splitFirstTrueStep : WordProg :=
  .ite (.prim .fst (.var 0))
    (.var 0)
    (.letIn (.prim .snd (.var 0))
      (.letIn (.prim .fst (.var 0))
        (.letIn (.prim .snd (.var 1))
          (.letIn (.prim .fst (.var 0))
            (.letIn (.prim .snd (.var 1))
              (.ite (.prim .eqVal (.mkPair (.prim .headWord (.var 0)) (.constVal (.word [true]))))
                (.mkPair (.constVal (boolVal true))
                  (.mkPair (.var 3) (.mkPair (.var 1) (.prim .tailWord (.var 0)))))
                (.mkPair (.constVal .nil)
                  (.mkPair (.prim .consFalse (.var 3))
                    (.mkPair (.prim .nextW (.var 1)) (.prim .tailWord (.var 0)))))))))))

/-- Oracle-free `WordProg` splitting `[.word w]` at its first `true` bit. -/
def splitFirstTrueProg : WordProg :=
  .repeatW
    (.mkPair (.prim .wordLenUnary (.var 0))
      (.mkPair (.constVal .nil)
        (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.word [])) (.var 0)))))
    splitFirstTrueStep

/-- `splitFirstTrueProg` splits `w` at its first `true` bit in quadratic fuel. -/
theorem runsIn_splitFirstTrueProg (A : Oracle) (w : Word) :
    RunsIn A [.word w] splitFirstTrueProg
      ((w.length + 1) * (30 * w.length + 200) + 60)
      (match splitFirstTrue w with
        | some (k, rest) =>
            .pair (boolVal true) (.pair (.word (zerosWord k)) (.pair (.word (natToWord k)) (.word rest)))
        | none =>
            .pair .nil (.pair (.word (zerosWord w.length))
              (.pair (.word (natToWord w.length)) (.word [])))) [] := by
  have hnwLen : ∀ j : ℕ, (natToWord j).length ≤ j := fun j =>
    (natToWord_length_le_iff j j).mpr (by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · decide
      · have h1 := nat_le_two_pow j
        have h2 : 2 ≤ 2 ^ j := by simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj
        rw [pow_succ]; omega)
  have hcnt := runsIn_mkPair
    (runsIn_prim (op := .wordLenUnary) (runsIn_var_eq (A := A) (env := [.word w]) (i := 0) (v := .word w) rfl))
    (runsIn_mkPair (runsIn_const A [.word w] .nil)
      (runsIn_mkPair (runsIn_const A [.word w] (.word []))
        (runsIn_mkPair (runsIn_const A [.word w] (.word []))
          (runsIn_var_eq (A := A) (env := [.word w]) (i := 0) (v := .word w) rfl))))
  simp only [evalPrim, valToWord, List.append_nil] at hcnt
  let target : ℕ → Val := fun j =>
    match splitFirstTrue w with
    | some (k, rest) =>
        if j ≤ k then .pair .nil (.pair (.word (zerosWord j)) (.pair (.word (natToWord j)) (.word (w.drop j))))
        else .pair (boolVal true) (.pair (.word (zerosWord k)) (.pair (.word (natToWord k)) (.word rest)))
    | none => .pair .nil (.pair (.word (zerosWord j)) (.pair (.word (natToWord j)) (.word (w.drop j))))
  set Bstep := 30 * w.length + 180
  have hstep : ∀ j acc, j < (zerosWord w.length).length → acc = target j →
      ∃ acc' tr', RunsIn A (acc :: [.word w]) splitFirstTrueStep Bstep acc' tr' ∧
        acc' = target (j + 1) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hjw : j < w.length := by simpa [zerosWord] using hj
    have hnotFound : ∀ (u b rem : Word), u.length ≤ w.length → b.length ≤ w.length → rem.length ≤ w.length →
        RunsIn A [.pair .nil (.pair (.word u) (.pair (.word b) (.word rem))), .word w]
          splitFirstTrueStep Bstep
          (if evalPrim .headWord (.word rem) = .word [true] then
            .pair (boolVal true) (.pair (.word u) (.pair (.word b) (.word rem.tail)))
          else .pair .nil (.pair (.word (false :: u)) (.pair (.word (nextWord b)) (.word rem.tail)))) [] := by
      intro u b rem hu hb hrem
      set acc0 := Val.pair .nil (.pair (.word u) (.pair (.word b) (.word rem)))
      set s0 : List Val := [acc0, .word w]
      have hf0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0) (v := acc0) rfl)
      simp only [evalPrim, acc0] at hf0
      have hs1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s0) (i := 0) (v := acc0) rfl)
      simp only [evalPrim, acc0] at hs1
      set s1 : List Val := .pair (.word u) (.pair (.word b) (.word rem)) :: s0
      have huR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s1) (i := 0)
        (v := .pair (.word u) (.pair (.word b) (.word rem))) rfl)
      simp only [evalPrim] at huR
      set s2 : List Val := .word u :: s1
      have hbrR := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s2) (i := 1)
        (v := .pair (.word u) (.pair (.word b) (.word rem))) rfl)
      simp only [evalPrim] at hbrR
      set s3 : List Val := .pair (.word b) (.word rem) :: s2
      have hbR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s3) (i := 0)
        (v := .pair (.word b) (.word rem)) rfl)
      simp only [evalPrim] at hbR
      set s4 : List Val := .word b :: s3
      have hremR := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s4) (i := 1)
        (v := .pair (.word b) (.word rem)) rfl)
      simp only [evalPrim] at hremR
      set s5 : List Val := .word rem :: s4
      set hdV : Val := evalPrim .headWord (.word rem)
      have hhd := runsIn_prim (op := .headWord) (runsIn_var_eq (A := A) (env := s5) (i := 0) (v := .word rem) rfl)
      have heq := runsIn_prim (op := .eqVal) (runsIn_mkPair hhd (runsIn_const A s5 (.word [true])))
      simp only [List.append_nil] at heq
      have htl := runsIn_prim (op := .tailWord) (runsIn_var_eq (A := A) (env := s5) (i := 0) (v := .word rem) rfl)
      simp only [evalPrim, valToWord] at htl
      have hpcEq := (primCost_bool_le (.pair hdV (.word [true]))).2.2.1
      have hpcHd : primCost .headWord (.word rem) ≤ 2 := by
        cases rem <;> simp [primCost, evalPrim, valToWord, valSize]
      have hpcTl : primCost .tailWord (.word rem) ≤ rem.length + 1 := by
        simp [primCost, evalPrim, valToWord, valSize]
      have hnbLen : (nextWord b).length ≤ b.length + 1 := nextWord_length_le b
      have hcondEq : evalPrim .eqVal (.pair hdV (.word [true])) = boolVal (decide (hdV = .word [true])) := rfl
      rw [hcondEq] at heq
      have hbr : RunsIn A s5
          (.ite (.prim .eqVal (.mkPair (.prim .headWord (.var 0)) (.constVal (.word [true]))))
            (.mkPair (.constVal (boolVal true)) (.mkPair (.var 3) (.mkPair (.var 1) (.prim .tailWord (.var 0)))))
            (.mkPair (.constVal .nil) (.mkPair (.prim .consFalse (.var 3))
              (.mkPair (.prim .nextW (.var 1)) (.prim .tailWord (.var 0))))))
          (14 * w.length + 60)
          (if hdV = .word [true] then
            .pair (boolVal true) (.pair (.word u) (.pair (.word b) (.word rem.tail)))
          else .pair .nil (.pair (.word (false :: u)) (.pair (.word (nextWord b)) (.word rem.tail)))) [] := by
        have htlLen : rem.tail.length ≤ rem.length := by simp
        by_cases hc : hdV = .word [true]
        · have ht := runsIn_mkPair (runsIn_const A s5 (boolVal true))
            (runsIn_mkPair (runsIn_var_eq (A := A) (env := s5) (i := 3) (v := .word u) rfl)
              (runsIn_mkPair (runsIn_var_eq (A := A) (env := s5) (i := 1) (v := .word b) rfl) htl))
          simp only [List.append_nil] at ht
          have hite := runsIn_ite (e := .mkPair (.constVal .nil) (.mkPair (.prim .consFalse (.var 3))
            (.mkPair (.prim .nextW (.var 1)) (.prim .tailWord (.var 0))))) heq (by
            rw [valIsTrue_boolVal, decide_eq_true hc]; exact ht)
          simp only [List.nil_append, hc, ↓reduceIte] at hite ⊢
          refine runsIn_mono hite ?_
          have hszHd : valSize (evalPrim .headWord (.word rem)) ≤ 2 := by
            show valSize hdV ≤ 2; rw [hc]; simp [valSize]
          have hpcEq' : primCost .eqVal (.pair (evalPrim .headWord (.word rem)) (.word [true])) ≤ 2 := hpcEq
          simp only [valSize, boolVal, ↓reduceIte, List.length_singleton]; omega
        · have hcf := runsIn_prim (op := .consFalse) (runsIn_var_eq (A := A) (env := s5) (i := 3) (v := .word u) rfl)
          simp only [evalPrim, valToWord] at hcf
          have hnx := runsIn_prim (op := .nextW) (runsIn_var_eq (A := A) (env := s5) (i := 1) (v := .word b) rfl)
          simp only [evalPrim, valToWord] at hnx
          have he := runsIn_mkPair (runsIn_const A s5 .nil) (runsIn_mkPair hcf (runsIn_mkPair hnx htl))
          simp only [List.append_nil] at he
          have hite := runsIn_ite (t := .mkPair (.constVal (boolVal true))
            (.mkPair (.var 3) (.mkPair (.var 1) (.prim .tailWord (.var 0))))) heq (by
            rw [valIsTrue_boolVal, decide_eq_false hc]; exact he)
          simp only [List.nil_append, hc, ↓reduceIte] at hite ⊢
          refine runsIn_mono hite ?_
          have hszHd : valSize (evalPrim .headWord (.word rem)) ≤ 2 := by
            simp only [evalPrim, valToWord]; cases rem <;> simp [valSize]
          have hpcEq' : primCost .eqVal (.pair (evalPrim .headWord (.word rem)) (.word [true])) ≤ 2 := hpcEq
          have hpcCF : primCost .consFalse (.word u) = u.length + 2 := by
            simp [primCost, evalPrim, valToWord, valSize]
          have hpcNx : primCost .nextW (.word b) = (nextWord b).length + 1 := by
            simp [primCost, evalPrim, valToWord, valSize]
          rw [hpcCF, hpcNx]; simp only [valSize, List.length_cons, List.length_nil]; omega
      have hlet := runsIn_letIn hs1 (runsIn_letIn huR (runsIn_letIn hbrR (runsIn_letIn hbR (runsIn_letIn hremR hbr))))
      have hite0 := runsIn_ite (t := .var 0) hf0 (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact hlet)
      simp only [List.append_nil] at hite0
      dsimp only [hdV] at hite0
      refine runsIn_mono (p := splitFirstTrueStep) hite0 ?_
      have hpcF0 : primCost .fst acc0 = 1 := rfl
      have hpcS1 : primCost .snd acc0 = u.length + b.length + rem.length + 5 := by
        simp [primCost, evalPrim, valSize, acc0]; omega
      have hpcU : primCost .fst (.pair (.word u) (.pair (.word b) (.word rem))) = u.length + 1 := rfl
      have hpcBR : primCost .snd (.pair (.word u) (.pair (.word b) (.word rem))) = b.length + rem.length + 3 := by
        simp [primCost, evalPrim, valSize]; omega
      have hpcB : primCost .fst (.pair (.word b) (.word rem)) = b.length + 1 := rfl
      have hpcRem : primCost .snd (.pair (.word b) (.word rem)) = rem.length + 1 := rfl
      rw [hpcF0, hpcS1, hpcU, hpcBR, hpcB, hpcRem]; dsimp only [Bstep]; omega
    have hdropStep : ∀ (t : Word) (m : ℕ), (t.drop m).tail = t.drop (m + 1) := fun t m => by
      induction t generalizing m with | nil => simp | cons _ _ ih => cases m <;> simp [ih]
    cases hsft : splitFirstTrue w with
    | none =>
        have hwz := eq_zerosWord_of_splitFirstTrue_none hsft
        have hdrop : w.drop j = false :: zerosWord (w.length - j - 1) := by
          conv_lhs => rw [hwz]
          simp only [zerosWord, List.drop_replicate]
          rw [show w.length - j = (w.length - j - 1) + 1 by omega]; rfl
        have hhdF : evalPrim .headWord (.word (w.drop j)) ≠ .word [true] := by
          rw [hdrop]; simp [evalPrim, valToWord]
        have hrun := hnotFound (zerosWord j) (natToWord j) (w.drop j)
          (by simp [zerosWord]; omega) (le_trans (hnwLen j) (by omega)) (by simp)
        simp only [hhdF, ↓reduceIte, hdropStep] at hrun
        refine ⟨target (j + 1), [], ?_, rfl, fun _ h => by cases h⟩
        simp only [target, hsft, show false :: zerosWord j = zerosWord (j + 1) from rfl,
          show nextWord (natToWord j) = natToWord (j + 1) by simp [nextWord, wordToNat_natToWord]] at hrun ⊢
        exact hrun
    | some p =>
        rcases p with ⟨k, rest⟩
        have hwEq := eq_zerosWord_true_of_splitFirstTrue hsft
        have hklt : k < w.length := by
          have := congrArg List.length hwEq; simp [zerosWord] at this; omega
        by_cases hjk : j ≤ k
        · have hrun := hnotFound (zerosWord j) (natToWord j) (w.drop j)
            (by simp [zerosWord]; omega) (le_trans (hnwLen j) (by omega)) (by simp)
          by_cases hjeq : j = k
          · subst hjeq
            have hdrop : w.drop j = true :: rest := by
              conv_lhs => rw [hwEq]; simp [zerosWord]
            have hhdT : evalPrim .headWord (.word (w.drop j)) = .word [true] := by
              rw [hdrop]; rfl
            simp only [hhdT, ↓reduceIte] at hrun
            have htlEq : (w.drop j).tail = rest := by rw [hdrop]; rfl
            rw [htlEq] at hrun
            refine ⟨target (j + 1), [], ?_, rfl, fun _ h => by cases h⟩
            simp only [target, hsft, hjk, show ¬ j + 1 ≤ j by omega, ↓reduceIte]
            exact hrun
          · have hdrop : w.drop j = false :: (zerosWord (k - j - 1) ++ true :: rest) := by
              conv_lhs => rw [hwEq]
              rw [List.drop_append_of_le_length (by simp [zerosWord]; omega)]
              simp only [zerosWord, List.drop_replicate]
              rw [show k - j = (k - j - 1) + 1 by omega]; rfl
            have hhdF : evalPrim .headWord (.word (w.drop j)) ≠ .word [true] := by
              rw [hdrop]; simp [evalPrim, valToWord]
            simp only [hhdF, ↓reduceIte, hdropStep] at hrun
            refine ⟨target (j + 1), [], ?_, rfl, fun _ h => by cases h⟩
            simp only [target, hsft, hjk, show j + 1 ≤ k by omega, ↓reduceIte,
              show false :: zerosWord j = zerosWord (j + 1) from rfl,
              show nextWord (natToWord j) = natToWord (j + 1) by simp [nextWord, wordToNat_natToWord]] at hrun ⊢
            exact hrun
        · set acc1 := Val.pair (boolVal true) (.pair (.word (zerosWord k)) (.pair (.word (natToWord k)) (.word rest)))
          have hf0 := runsIn_prim (op := .fst)
            (runsIn_var_eq (A := A) (env := [acc1, .word w]) (i := 0) (v := acc1) rfl)
          simp only [evalPrim, acc1] at hf0
          have hite := runsIn_ite (e := .letIn (.prim .snd (.var 0)) (.letIn (.prim .fst (.var 0))
            (.letIn (.prim .snd (.var 1)) (.letIn (.prim .fst (.var 0)) (.letIn (.prim .snd (.var 1))
              (.ite (.prim .eqVal (.mkPair (.prim .headWord (.var 0)) (.constVal (.word [true]))))
                (.mkPair (.constVal (boolVal true)) (.mkPair (.var 3) (.mkPair (.var 1) (.prim .tailWord (.var 0)))))
                (.mkPair (.constVal .nil) (.mkPair (.prim .consFalse (.var 3))
                  (.mkPair (.prim .nextW (.var 1)) (.prim .tailWord (.var 0))))))))))) hf0 (by
            simp only [valIsTrue_boolVal, ↓reduceIte]
            exact runsIn_var_eq (A := A) (env := [acc1, .word w]) (i := 0) (v := acc1) rfl)
          simp only [List.nil_append] at hite
          refine ⟨acc1, [], ?_, ?_, fun _ h => by cases h⟩
          · have hmono : RunsIn A [acc1, .word w] splitFirstTrueStep Bstep acc1 [] :=
              runsIn_mono hite (by have : primCost .fst acc1 = 2 := rfl; rw [this]; dsimp only [Bstep]; omega)
            simpa [target, hsft, hjk, acc1] using hmono
          · simp only [target, hsft, show ¬ j + 1 ≤ k by omega, ↓reduceIte, acc1]
  have hinit : Val.pair .nil (.pair (.word []) (.pair (.word []) (.word w))) = target 0 := by
    have hn0 : natToWord 0 = [] := by
      have h0 : wordToNat ([] : Word) = 0 := rfl
      rw [← h0, natToWord_wordToNat]
    cases hsft : splitFirstTrue w with
    | none => simp only [target, hsft, zerosWord, List.replicate_zero, hn0, List.drop_zero]
    | some p => simp only [target, hsft, zerosWord, List.replicate_zero, hn0, List.drop_zero, Nat.zero_le, ↓reduceIte]
  rcases runsIn_repeatW (fun j acc => acc = target j) (fun _ => False) hcnt hinit hstep with
    ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hEnd : target w.length = match splitFirstTrue w with
      | some (k, rest) => .pair (boolVal true) (.pair (.word (zerosWord k)) (.pair (.word (natToWord k)) (.word rest)))
      | none => .pair .nil (.pair (.word (zerosWord w.length)) (.pair (.word (natToWord w.length)) (.word []))) := by
    cases hsft : splitFirstTrue w with
    | none => simp [target, hsft]
    | some p =>
        rcases p with ⟨k, rest⟩
        have hklt : k < w.length := by
          have := congrArg List.length (eq_zerosWord_true_of_splitFirstTrue hsft)
          simp [zerosWord] at this; omega
        simp [target, hsft, show ¬ w.length ≤ k by omega]
  rw [hEnd] at hrep
  refine runsIn_mono hrep ?_
  have hmul : (w.length + 1) * (30 * w.length + 200) =
      w.length * (30 * w.length + 200) + (30 * w.length + 200) := by ring
  have hstep1 : w.length * (Bstep + 1) ≤ w.length * (30 * w.length + 200) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate, List.length_nil]
  omega

/-- Loop step of `capMulProg`: adds unary `b` to `acc`, capping at unary `cap`. -/
def capMulStep : WordProg :=
  .letIn (.prim .concatWord (.mkPair (.var 0) (.var 1)))
    (.ite (.prim .leWord (.mkPair (.var 0) (.var 4))) (.var 0) (.var 4))

/-- Oracle-free `WordProg` computing `zerosWord (min (a * b) cap)` on
`[.pair (.word (zerosWord cap)) (.pair (.word (zerosWord a)) (.word (zerosWord b)))]`. -/
def capMulProg : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .snd (.prim .snd (.var 2)))
        (.repeatW (.mkPair (.var 1) (.constVal (.word []))) capMulStep)))

/-- `capMulProg` computes `zerosWord (min (a * b) cap)` in fuel `O(a * (cap + b))`. -/
theorem runsIn_capMulProg (A : Oracle) (cap a b : ℕ) :
    RunsIn A [.pair (.word (zerosWord cap)) (.pair (.word (zerosWord a)) (.word (zerosWord b)))]
      capMulProg (a * (6 * cap + 4 * b + 50) + 12 * (cap + a + b) + 60)
      (.word (zerosWord (min (a * b) cap))) [] := by
  set arg := Val.pair (.word (zerosWord cap)) (.pair (.word (zerosWord a)) (.word (zerosWord b)))
  have hcap := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)
  simp only [evalPrim, arg] at hcap
  set e1 : List Val := [.word (zerosWord cap), arg]
  have ha := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
  simp only [evalPrim, arg] at ha
  set e2 : List Val := [.word (zerosWord a), .word (zerosWord cap), arg]
  have hb := runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl))
  simp only [evalPrim, arg] at hb
  set e3 : List Val := [.word (zerosWord b), .word (zerosWord a), .word (zerosWord cap), arg]
  have hcnt := runsIn_mkPair (runsIn_var_eq (A := A) (env := e3) (i := 1) (v := .word (zerosWord a)) rfl)
    (runsIn_const A e3 (.word []))
  simp only [List.append_nil] at hcnt
  set Bstep := 6 * cap + 4 * b + 40
  have hstep : ∀ j acc, j < (zerosWord a).length → acc = .word (zerosWord (min (j * b) cap)) →
      ∃ acc' tr', RunsIn A (acc :: e3) capMulStep Bstep acc' tr' ∧
        acc' = .word (zerosWord (min ((j + 1) * b) cap)) ∧ ∀ q ∈ tr', False := by
    intro j acc _ hacc; subst hacc
    set m := min (j * b) cap
    set s0 : List Val := .word (zerosWord m) :: e3
    have hcat := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s0) (i := 0) (v := .word (zerosWord m)) rfl)
        (runsIn_var_eq (A := A) (env := s0) (i := 1) (v := .word (zerosWord b)) rfl))
    have hzw : zerosWord m ++ zerosWord b = zerosWord (m + b) :=
      (List.replicate_add (m := m) (n := b) (a := false)).symm
    simp only [evalPrim, valToWord, List.append_nil, hzw] at hcat
    set s1 : List Val := .word (zerosWord (m + b)) :: s0
    have hle := runsIn_prim (op := .leWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s1) (i := 0) (v := .word (zerosWord (m + b))) rfl)
        (runsIn_var_eq (A := A) (env := s1) (i := 4) (v := .word (zerosWord cap)) rfl))
    have hleEq : evalPrim .leWord (.pair (.word (zerosWord (m + b))) (.word (zerosWord cap))) =
        boolVal (decide (m + b ≤ cap)) := by
      simp only [evalPrim, valToWord]; congr 1; exact decide_eq_decide.mpr (wordToNat_zerosWord_le_iff _ _)
    simp only [List.append_nil] at hle; rw [hleEq] at hle
    have hminEq : min (m + b) cap = min ((j + 1) * b) cap := by
      have : (j + 1) * b = j * b + b := by ring
      dsimp only [m]; rw [this]; omega
    have hite := runsIn_ite (t := .var 0) (e := .var 4) hle (by
      show RunsIn A s1 (if valIsTrue (boolVal (decide (m + b ≤ cap))) then .var 0 else .var 4)
        2 (.word (zerosWord (min ((j + 1) * b) cap))) []
      rw [valIsTrue_boolVal, ← hminEq]
      by_cases hmb : m + b ≤ cap
      · simp only [decide_eq_true hmb, ↓reduceIte, min_eq_left hmb]
        exact runsIn_mono (runsIn_var_eq (A := A) (env := s1) (i := 0) (v := .word (zerosWord (m + b))) rfl) (by omega)
      · simp only [decide_eq_false hmb, Bool.false_eq_true, ↓reduceIte, min_eq_right (by omega : cap ≤ m + b)]
        exact runsIn_mono (runsIn_var_eq (A := A) (env := s1) (i := 4) (v := .word (zerosWord cap)) rfl) (by omega))
    simp only [List.nil_append] at hite
    have hlet := runsIn_letIn hcat hite
    simp only [List.append_nil] at hlet
    refine ⟨_, [], runsIn_mono hlet ?_, rfl, fun _ h => by cases h⟩
    have hpcLe := (primCost_bool_le (.pair (.word (zerosWord (m + b))) (.word (zerosWord cap)))).2.1
    have hpcCat : primCost .concatWord (.pair (.word (zerosWord m)) (.word (zerosWord b))) = m + b + 1 := by
      simp [primCost, evalPrim, valToWord, valSize, zerosWord]
    have hm_le : m ≤ cap := min_le_right _ _
    rw [hpcCat]; simp only [valSize, zerosWord, List.length_replicate, Bstep] at hpcLe ⊢; omega
  rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (min (j * b) cap)))
      (fun _ => False) hcnt (by simp [zerosWord]) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have htop := runsIn_letIn hcap (runsIn_letIn ha (runsIn_letIn hb hrep))
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  have hmul : a * (Bstep + 1) ≤ a * (6 * cap + 4 * b + 50) := Nat.mul_le_mul_left a (by dsimp only [Bstep]; omega)
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate, List.length_nil]
  omega

/-- Oracle-free `WordProg` computing `zerosWord (min (base ^ exp) cap)` on
`[.pair (.word (zerosWord cap)) (.pair (.word (zerosWord base)) (.word (zerosWord exp)))]`. -/
def capPowProg : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .snd (.prim .snd (.var 2)))
        (.repeatW
          (.mkPair (.var 0)
            (.ite (.prim .leWord (.mkPair (.constVal (.word (zerosWord 1))) (.var 2)))
              (.constVal (.word (zerosWord 1))) (.var 2)))
          (.call (.mkPair (.var 3) (.mkPair (.var 0) (.var 2))) capMulProg))))

/-- `capPowProg` computes `zerosWord (min (base ^ exp) cap)` in fuel `O(exp * cap * (cap + base))`. -/
theorem runsIn_capPowProg (A : Oracle) (cap base exp : ℕ) :
    RunsIn A [.pair (.word (zerosWord cap)) (.pair (.word (zerosWord base)) (.word (zerosWord exp)))]
      capPowProg (exp * (cap * (6 * cap + 4 * base + 50) + 36 * cap + 20 * base + 120) +
        16 * (cap + base + exp) + 100)
      (.word (zerosWord (min (base ^ exp) cap))) [] := by
  set arg := Val.pair (.word (zerosWord cap)) (.pair (.word (zerosWord base)) (.word (zerosWord exp)))
  have hcap := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)
  simp only [evalPrim, arg] at hcap
  set e1 : List Val := [.word (zerosWord cap), arg]
  have hbase := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
  simp only [evalPrim, arg] at hbase
  set e2 : List Val := [.word (zerosWord base), .word (zerosWord cap), arg]
  have hexp := runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl))
  simp only [evalPrim, arg] at hexp
  set e3 : List Val := [.word (zerosWord exp), .word (zerosWord base), .word (zerosWord cap), arg]
  have hle1 := runsIn_prim (op := .leWord)
    (runsIn_mkPair (runsIn_const A e3 (.word (zerosWord 1)))
      (runsIn_var_eq (A := A) (env := e3) (i := 2) (v := .word (zerosWord cap)) rfl))
  have hle1Eq : evalPrim .leWord (.pair (.word (zerosWord 1)) (.word (zerosWord cap))) =
      boolVal (decide (1 ≤ cap)) := by
    simp only [evalPrim, valToWord]; congr 1; exact decide_eq_decide.mpr (wordToNat_zerosWord_le_iff 1 cap)
  simp only [List.append_nil] at hle1; rw [hle1Eq] at hle1
  have hinitR := runsIn_ite (t := .constVal (.word (zerosWord 1))) (e := .var 2) hle1 (by
    show RunsIn A e3 (if valIsTrue (boolVal (decide (1 ≤ cap))) then .constVal (.word (zerosWord 1)) else .var 2)
      4 (.word (zerosWord (min 1 cap))) []
    rw [valIsTrue_boolVal]
    by_cases h1c : 1 ≤ cap
    · simp only [decide_eq_true h1c, ↓reduceIte, min_eq_left h1c]
      exact runsIn_mono (runsIn_const A e3 (.word (zerosWord 1))) (by simp [valSize, zerosWord])
    · simp only [decide_eq_false h1c, Bool.false_eq_true, ↓reduceIte, min_eq_right (by omega : cap ≤ 1)]
      exact runsIn_mono (runsIn_var_eq (A := A) (env := e3) (i := 2) (v := .word (zerosWord cap)) rfl) (by omega))
  simp only [List.nil_append] at hinitR
  have hcnt := runsIn_mkPair (runsIn_var_eq (A := A) (env := e3) (i := 0) (v := .word (zerosWord exp)) rfl) hinitR
  simp only [List.nil_append] at hcnt
  set Bstep := cap * (6 * cap + 4 * base + 50) + 36 * cap + 20 * base + 110
  have hstep : ∀ j acc, j < (zerosWord exp).length → acc = .word (zerosWord (min (base ^ j) cap)) →
      ∃ acc' tr', RunsIn A (acc :: e3)
          (.call (.mkPair (.var 3) (.mkPair (.var 0) (.var 2))) capMulProg) Bstep acc' tr' ∧
        acc' = .word (zerosWord (min (base ^ (j + 1)) cap)) ∧ ∀ q ∈ tr', False := by
    intro j acc _ hacc; subst hacc
    set m := min (base ^ j) cap
    set s0 : List Val := .word (zerosWord m) :: e3
    have hcall := runsIn_call
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s0) (i := 3) (v := .word (zerosWord cap)) rfl)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := s0) (i := 0) (v := .word (zerosWord m)) rfl)
          (runsIn_var_eq (A := A) (env := s0) (i := 2) (v := .word (zerosWord base)) rfl)))
      (runsIn_capMulProg A cap m base)
    simp only [List.append_nil] at hcall
    have hminEq : min (m * base) cap = min (base ^ (j + 1)) cap := by
      rw [pow_succ]
      by_cases hle : base ^ j ≤ cap
      · simp [m, min_eq_left hle]
      · have hgt : cap ≤ base ^ j := by omega
        simp only [m, min_eq_right hgt]
        rcases Nat.eq_zero_or_pos base with hb0 | hbpos
        · subst hb0; simp
        · have h1 : cap ≤ cap * base := Nat.le_mul_of_pos_right cap hbpos
          have h2 : cap ≤ base ^ j * base := le_trans h1 (Nat.mul_le_mul_right _ hgt)
          rw [min_eq_right h1, min_eq_right h2]
    rw [hminEq] at hcall
    refine ⟨_, [], runsIn_mono hcall ?_, rfl, fun _ h => by cases h⟩
    have hm_le : m ≤ cap := min_le_right _ _
    have hmul : m * (6 * cap + 4 * base + 50) ≤ cap * (6 * cap + 4 * base + 50) :=
      Nat.mul_le_mul_right _ hm_le
    simp only [valSize, zerosWord, List.length_replicate, Bstep]; omega
  rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (min (base ^ j) cap)))
      (fun _ => False) hcnt (by simp) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have htop := runsIn_letIn hcap (runsIn_letIn hbase (runsIn_letIn hexp hrep))
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  have hpcLe := (primCost_bool_le (.pair (.word (zerosWord 1)) (.word (zerosWord cap)))).2.1
  have hpcFstArg : primCost .fst arg = cap + 1 := by simp [primCost, evalPrim, valSize, arg, zerosWord]
  have hpcSndArg : primCost .snd arg = base + exp + 3 := by
    simp [primCost, evalPrim, valSize, arg, zerosWord]; omega
  have hpcFstBE : primCost .fst (.pair (.word (zerosWord base)) (.word (zerosWord exp))) = base + 1 := by
    simp [primCost, evalPrim, valSize, zerosWord]
  have hpcSndBE : primCost .snd (.pair (.word (zerosWord base)) (.word (zerosWord exp))) = exp + 1 := by
    simp [primCost, evalPrim, valSize, zerosWord]
  have hmul : exp * (Bstep + 1) ≤ exp * (cap * (6 * cap + 4 * base + 50) + 36 * cap + 20 * base + 120) :=
    Nat.mul_le_mul_left exp (by dsimp only [Bstep]; omega)
  have hszMin : min 1 cap ≤ 1 := min_le_left 1 cap
  rw [hpcFstArg, hpcSndArg, hpcFstBE, hpcSndBE]
  simp only [valSize, zerosWord, List.length_replicate] at hpcLe ⊢
  omega

/-- Every `natToWord n` has length at most `n`. -/
theorem natToWord_length_le_self (n : ℕ) : (natToWord n).length ≤ n :=
  (natToWord_length_le_iff n n).mpr (by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · have := nat_le_two_pow n
      have : 2 ≤ 2 ^ n := by simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos
      rw [pow_succ]; omega)

/-- Totalized first-`true` split returning `(w.length, [])` when `w` contains no `true` bit. -/
def splitFirstTrueOr (w : Word) : ℕ × Word :=
  match splitFirstTrue w with | some p => p | none => (w.length, [])

/-- Both components of `splitFirstTrueOr w` are bounded by `w.length`. -/
theorem splitFirstTrueOr_bounds (w : Word) :
    (splitFirstTrueOr w).1 ≤ w.length ∧ (splitFirstTrueOr w).2.length ≤ w.length := by
  unfold splitFirstTrueOr
  cases h : splitFirstTrue w with
  | none => simp
  | some p =>
      have heq := congrArg List.length (eq_zerosWord_true_of_splitFirstTrue h)
      simp only [List.length_append, zerosWord, List.length_replicate, List.length_cons] at heq
      dsimp only; omega

/-- Helper: calling `splitFirstTrueProg` and taking `.snd` uniformly returns the 3-tuple of `splitFirstTrueOr`. -/
theorem runsIn_splitFirstTrueSnd (A : Oracle) (w : Word) :
    RunsIn A [.word w] (.prim .snd (.call (.var 0) splitFirstTrueProg))
      ((w.length + 1) * (30 * w.length + 200) + 3 * w.length + 80)
      (.pair (.word (zerosWord (splitFirstTrueOr w).1))
        (.pair (.word (natToWord (splitFirstTrueOr w).1)) (.word (splitFirstTrueOr w).2))) [] := by
  have h1 := runsIn_prim (op := .snd) (runsIn_call
    (runsIn_var_eq (A := A) (env := [.word w]) (i := 0) (v := .word w) rfl)
    (runsIn_splitFirstTrueProg A w))
  simp only [List.append_nil] at h1
  have hb := splitFirstTrueOr_bounds w
  have hn := natToWord_length_le_self (splitFirstTrueOr w).1
  cases hsft : splitFirstTrue w with
  | none =>
      rw [hsft] at h1; simp only [evalPrim] at h1
      have hEq : splitFirstTrueOr w = (w.length, []) := by simp [splitFirstTrueOr, hsft]
      rw [hEq]; refine runsIn_mono h1 ?_
      simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate, List.length_nil]
      have := natToWord_length_le_self w.length; omega
  | some p =>
      rcases p with ⟨k, rest⟩
      rw [hsft] at h1; simp only [evalPrim] at h1
      have hEq : splitFirstTrueOr w = (k, rest) := by simp [splitFirstTrueOr, hsft]
      rw [hEq] at hb hn ⊢; dsimp only at hb hn; refine runsIn_mono h1 ?_
      simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate]; omega

/-- Parse a tagged word into `(e, cRand, kRand, x)` via three `splitFirstTrueOr` steps. -/
def parseTagWord (z : Word) : ℕ × ℕ × ℕ × Word :=
  let p1 := splitFirstTrueOr z
  let p2 := splitFirstTrueOr p1.2
  let p3 := splitFirstTrueOr p2.2
  (p1.1, p2.1, p3.1, p3.2)

/-- Tagged prefix encoding `(e, cRand, kRand)` in unary delimited by `true` bits. -/
def makeTagPrefix (e c k : ℕ) : Word :=
  zerosWord e ++ true :: zerosWord c ++ true :: zerosWord k ++ [true]

/-- `parseTagWord` recovers `(e, c, k, x)` from `makeTagPrefix e c k ++ x`. -/
theorem parseTagWord_makeTagPrefix (e c k : ℕ) (x : Word) :
    parseTagWord (makeTagPrefix e c k ++ x) = (e, c, k, x) := by
  have h1 : makeTagPrefix e c k ++ x =
      zerosWord e ++ true :: (zerosWord c ++ true :: (zerosWord k ++ true :: x)) := by
    simp [makeTagPrefix, List.append_assoc]
  rw [h1]; simp [parseTagWord, splitFirstTrueOr, splitFirstTrue_zerosWord_true]

/-- All four fields of `parseTagWord z` are bounded by `z.length`. -/
theorem parseTagWord_bounds (z : Word) :
    let (e, c, k, x) := parseTagWord z
    e ≤ z.length ∧ c ≤ z.length ∧ k ≤ z.length ∧ x.length ≤ z.length := by
  dsimp only [parseTagWord]
  have h1 := splitFirstTrueOr_bounds z
  have h2 := splitFirstTrueOr_bounds (splitFirstTrueOr z).2
  have h3 := splitFirstTrueOr_bounds (splitFirstTrueOr (splitFirstTrueOr z).2).2
  omega

/-- Universal tagged random-tape length `c * (|x| + 2) ^ k`. -/
def rLenUniv (z : Word) : ℕ :=
  let (_, c, k, x) := parseTagWord z; c * (x.length + 2) ^ k

/-- Oracle-free `WordProg` parsing `[.word z]` into `(natToWord e, (zerosWord c, (zerosWord k, x)))`. -/
def parseTagProg : WordProg :=
  .letIn (.prim .snd (.call (.var 0) splitFirstTrueProg))
    (.letIn (.call (.prim .snd (.prim .snd (.var 0))) (.prim .snd (.call (.var 0) splitFirstTrueProg)))
      (.letIn (.call (.prim .snd (.prim .snd (.var 0))) (.prim .snd (.call (.var 0) splitFirstTrueProg)))
        (.mkPair (.prim .fst (.prim .snd (.var 2)))
          (.mkPair (.prim .fst (.var 1))
            (.mkPair (.prim .fst (.var 0)) (.prim .snd (.prim .snd (.var 0))))))))

/-- `parseTagProg` parses `z` into its 4 tagged components in quadratic fuel. -/
theorem runsIn_parseTagProg (A : Oracle) (z : Word) :
    let (e, c, k, x) := parseTagWord z
    RunsIn A [.word z] parseTagProg
      ((z.length + 1) * (100 * z.length + 700) + 400)
      (.pair (.word (natToWord e))
        (.pair (.word (zerosWord c)) (.pair (.word (zerosWord k)) (.word x)))) [] := by
  set p1 := splitFirstTrueOr z; set p2 := splitFirstTrueOr p1.2; set p3 := splitFirstTrueOr p2.2
  have hb1 : p1.1 ≤ z.length ∧ p1.2.length ≤ z.length := splitFirstTrueOr_bounds z
  have hb2 : p2.1 ≤ p1.2.length ∧ p2.2.length ≤ p1.2.length := splitFirstTrueOr_bounds p1.2
  have hb3 : p3.1 ≤ p2.2.length ∧ p3.2.length ≤ p2.2.length := splitFirstTrueOr_bounds p2.2
  have hL1 := natToWord_length_le_self p1.1; have hL2 := natToWord_length_le_self p2.1
  have hL3 := natToWord_length_le_self p3.1
  set v0 := Val.pair (.word (zerosWord p1.1)) (.pair (.word (natToWord p1.1)) (.word p1.2))
  set v1 := Val.pair (.word (zerosWord p2.1)) (.pair (.word (natToWord p2.1)) (.word p2.2))
  set v2 := Val.pair (.word (zerosWord p3.1)) (.pair (.word (natToWord p3.1)) (.word p3.2))
  have hr0 := runsIn_splitFirstTrueSnd A z
  set e1 : List Val := [v0, .word z]
  have hr1 := runsIn_call
    (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e1) (i := 0) (v := v0) rfl)))
    (by simp only [evalPrim, v0]; exact runsIn_splitFirstTrueSnd A p1.2)
  simp only [List.append_nil] at hr1
  set e2 : List Val := [v1, v0, .word z]
  have hr2 := runsIn_call
    (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := v1) rfl)))
    (by simp only [evalPrim, v1]; exact runsIn_splitFirstTrueSnd A p2.2)
  simp only [List.append_nil] at hr2
  set e3 : List Val := [v2, v1, v0, .word z]
  have hbody := runsIn_mkPair
    (runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e3) (i := 2) (v := v0) rfl)))
    (runsIn_mkPair (runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := e3) (i := 1) (v := v1) rfl))
      (runsIn_mkPair (runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := e3) (i := 0) (v := v2) rfl))
        (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
          (runsIn_var_eq (A := A) (env := e3) (i := 0) (v := v2) rfl)))))
  simp only [evalPrim, v0, v1, v2, List.append_nil] at hbody
  have htop := runsIn_letIn hr0 (runsIn_letIn hr1 (runsIn_letIn hr2 hbody))
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  have hm1 : (p1.2.length + 1) * (30 * p1.2.length + 200) ≤ (z.length + 1) * (30 * z.length + 200) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (p2.2.length + 1) * (30 * p2.2.length + 200) ≤ (z.length + 1) * (30 * z.length + 200) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3x : 3 * ((z.length + 1) * (30 * z.length + 200)) + 100 * (z.length + 1) ≤
      (z.length + 1) * (100 * z.length + 700) := by
    have : 3 * ((z.length + 1) * (30 * z.length + 200)) + 100 * (z.length + 1) =
        (z.length + 1) * (90 * z.length + 700) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (by omega)
  have hpcV0s : primCost .snd v0 = (natToWord p1.1).length + p1.2.length + 3 := by
    simp [primCost, evalPrim, valSize, v0]; omega
  have hpcV1s : primCost .snd v1 = (natToWord p2.1).length + p2.2.length + 3 := by
    simp [primCost, evalPrim, valSize, v1]; omega
  have hpcV2s : primCost .snd v2 = (natToWord p3.1).length + p3.2.length + 3 := by
    simp [primCost, evalPrim, valSize, v2]; omega
  have hpcS1 : primCost .snd (.pair (.word (natToWord p1.1)) (.word p1.2)) = p1.2.length + 1 := rfl
  have hpcS2 : primCost .snd (.pair (.word (natToWord p2.1)) (.word p2.2)) = p2.2.length + 1 := rfl
  have hpcS3 : primCost .snd (.pair (.word (natToWord p3.1)) (.word p3.2)) = p3.2.length + 1 := rfl
  have hpcF1 : primCost .fst (.pair (.word (natToWord p1.1)) (.word p1.2)) = (natToWord p1.1).length + 1 := rfl
  have hpcV1f : primCost .fst v1 = p2.1 + 1 := by simp [primCost, evalPrim, valSize, v1, zerosWord]
  have hpcV2f : primCost .fst v2 = p3.1 + 1 := by simp [primCost, evalPrim, valSize, v2, zerosWord]
  simp only [evalPrim, v0, v1]
  rw [hpcV0s, hpcV1s, hpcV2s, hpcS1, hpcS2, hpcS3, hpcF1, hpcV1f, hpcV2f]
  simp only [valSize, zerosWord, List.length_replicate]; omega

/-- Oracle-free `WordProg` computing `zerosWord (min (rLenUniv z) (|q| + 1))` on `[.pair (.word q) (.word z)]`. -/
def univPadProg : WordProg :=
  .letIn (.prim .consFalse (.prim .wordLenUnary (.prim .fst (.var 0))))
    (.letIn (.call (.prim .snd (.var 1)) parseTagProg)
      (.letIn (.call (.mkPair (.var 1)
          (.mkPair (.prim .consFalse (.prim .consFalse
            (.prim .wordLenUnary (.prim .snd (.prim .snd (.prim .snd (.var 0)))))))
            (.prim .fst (.prim .snd (.prim .snd (.var 0)))))) capPowProg)
        (.call (.mkPair (.var 2) (.mkPair (.prim .fst (.prim .snd (.var 1))) (.var 0))) capMulProg)))

/-- `univPadProg` computes `zerosWord (min (rLenUniv z) (|q| + 1))` in polynomial fuel `O((|q| + |z| + 10)^3)`. -/
theorem runsIn_univPadProg (A : Oracle) (q z : Word) :
    RunsIn A [.pair (.word q) (.word z)] univPadProg
      (200 * (q.length + z.length + 10) ^ 3 + 2000)
      (.word (zerosWord (min (rLenUniv z) (q.length + 1)))) [] := by
  set cap := q.length + 1
  set arg := Val.pair (.word q) (.word z)
  have hcap := runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
    (runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)))
  have hzwC : false :: zerosWord q.length = zerosWord cap := rfl
  simp only [evalPrim, valToWord, arg, hzwC] at hcap
  set e1 : List Val := [.word (zerosWord cap), arg]
  have hp := runsIn_call (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
    (by simp only [evalPrim, arg]; exact runsIn_parseTagProg A z)
  simp only [List.append_nil] at hp
  set e := (parseTagWord z).1; set c := (parseTagWord z).2.1
  set k := (parseTagWord z).2.2.1; set x := (parseTagWord z).2.2.2
  have hb := parseTagWord_bounds z
  have hez : e ≤ z.length := hb.1; have hcz : c ≤ z.length := hb.2.1
  have hkz : k ≤ z.length := hb.2.2.1; have hxz : x.length ≤ z.length := hb.2.2.2
  have hne : (natToWord e).length ≤ z.length := le_trans (natToWord_length_le_self e) hez
  set pt := Val.pair (.word (natToWord e)) (.pair (.word (zerosWord c)) (.pair (.word (zerosWord k)) (.word x)))
  set e2 : List Val := [pt, .word (zerosWord cap), arg]
  have hxLen := runsIn_prim (op := .consFalse) (runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
    (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
      (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := pt) rfl))))))
  have hzwX : false :: false :: zerosWord x.length = zerosWord (x.length + 2) := rfl
  simp only [evalPrim, valToWord, pt, hzwX] at hxLen
  have hkR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := pt) rfl)))
  simp only [evalPrim, pt] at hkR
  have hpow := runsIn_call
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e2) (i := 1) (v := .word (zerosWord cap)) rfl)
      (runsIn_mkPair hxLen hkR))
    (runsIn_capPowProg A cap (x.length + 2) k)
  simp only [List.append_nil] at hpow
  set m := min ((x.length + 2) ^ k) cap
  set e3 : List Val := [.word (zerosWord m), pt, .word (zerosWord cap), arg]
  have hcR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e3) (i := 1) (v := pt) rfl))
  simp only [evalPrim, pt] at hcR
  have hmul := runsIn_call
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e3) (i := 2) (v := .word (zerosWord cap)) rfl)
      (runsIn_mkPair hcR (runsIn_var_eq (A := A) (env := e3) (i := 0) (v := .word (zerosWord m)) rfl)))
    (runsIn_capMulProg A cap c m)
  simp only [List.append_nil] at hmul
  have hminEq : min (c * m) cap = min (rLenUniv z) cap := by
    have hr : rLenUniv z = c * (x.length + 2) ^ k := rfl
    rw [hr]; dsimp only [m]
    by_cases hle : (x.length + 2) ^ k ≤ cap
    · rw [min_eq_left hle]
    · have hgt : cap ≤ (x.length + 2) ^ k := by omega
      rw [min_eq_right hgt]
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · rw [hc0]; simp
      · have h1 : cap ≤ c * cap := Nat.le_mul_of_pos_left cap hcpos
        have h2 : cap ≤ c * (x.length + 2) ^ k := le_trans h1 (Nat.mul_le_mul_left c hgt)
        rw [min_eq_right h1, min_eq_right h2]
  rw [hminEq] at hmul
  have htop := runsIn_letIn hcap (runsIn_letIn hp (runsIn_letIn hpow hmul))
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  set S := q.length + z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS3 : S ^ 3 = S * (S * S) := by ring
  have hSS : 10 * S ≤ S * S := Nat.mul_le_mul_right S hS10
  have hSSS : 10 * (S * S) ≤ S ^ 3 := by rw [hS3]; exact Nat.mul_le_mul_right (S * S) hS10
  have hcp : cap ≤ S := by dsimp only [cap, S]; omega
  have hml : m ≤ S := le_trans (min_le_right _ _) hcp
  have h1 : (z.length + 1) * (100 * z.length + 700) ≤ 20 * S ^ 3 := by
    have ha : z.length + 1 ≤ S := by dsimp only [S]; omega
    have hb' : 100 * z.length + 700 ≤ 170 * S := by dsimp only [S]; omega
    have hmul' : (z.length + 1) * (100 * z.length + 700) ≤ S * (170 * S) := Nat.mul_le_mul ha hb'
    have h170 : S * (170 * S) = 17 * (10 * (S * S)) := by ring
    omega
  have h2 : k * (cap * (6 * cap + 4 * (x.length + 2) + 50) + 36 * cap + 20 * (x.length + 2) + 120) ≤ 100 * S ^ 3 := by
    have ha : 6 * cap + 4 * (x.length + 2) + 50 ≤ 20 * S := by dsimp only [cap, S]; omega
    have hb' : cap * (6 * cap + 4 * (x.length + 2) + 50) ≤ S * (20 * S) := Nat.mul_le_mul hcp ha
    have hc' : 36 * cap + 20 * (x.length + 2) + 120 ≤ 70 * S := by dsimp only [cap, S]; omega
    have hd' : 70 * S ≤ 7 * (S * S) := by omega
    have hsum : cap * (6 * cap + 4 * (x.length + 2) + 50) + 36 * cap + 20 * (x.length + 2) + 120 ≤ 100 * (S * S) := by
      have : S * (20 * S) = 20 * (S * S) := by ring
      omega
    have hkS : k ≤ S := by dsimp only [S]; omega
    calc k * _ ≤ S * (100 * (S * S)) := Nat.mul_le_mul hkS hsum
      _ = 100 * S ^ 3 := by ring
  have h3 : c * (6 * cap + 4 * m + 50) ≤ 20 * S ^ 3 := by
    have ha : 6 * cap + 4 * m + 50 ≤ 20 * S := by dsimp only [cap, S]; omega
    have hcS : c ≤ S := by dsimp only [S]; omega
    have hmul' : c * (6 * cap + 4 * m + 50) ≤ S * (20 * S) := Nat.mul_le_mul hcS ha
    have h20 : S * (20 * S) = 2 * (10 * (S * S)) := by ring
    omega
  have hSlin : 100 * S ≤ S ^ 3 := by omega
  simp only [primCost, evalPrim, valToWord, valSize, arg, zerosWord, List.length_replicate, List.length_cons]
  omega

end PNP.AS94OrderMartingaleAndPMeasureCore
