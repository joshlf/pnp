/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log

/-!
# Generalized Time-Bounded Kolmogorov Complexity Core (Hartmanis 1983)

This module formalizes the core machine model and structural theorems of Juris Hartmanis,
*"Generalized Kolmogorov complexity and the structure of feasible computations"*,
*24th Annual Symposium on Foundations of Computer Science (FOCS '83)*, pp. 439–445 (1983),
`doi:10.1109/sfcs.1983.21`.

## Architecture & Main Contents

1. **Bijective Binary Coding, Prefix-Free Pairing, Word Lists, and Padding (Section 1):**
   - Exact bijection `wordToNat` / `natToWord` between binary strings `Word := List Bool` and `ℕ`
     satisfying `(natToWord n).length = Nat.log 2 (n + 1)` and `w.length ≤ k ↔ wordToNat w < 2^(k+1) - 1`.
   - Self-delimiting bit-doubling encoding `encodeDelim` / `decodeDelim`, word pairing `pairWords`,
     encoded word lists `encodeWordList` / `decodeWordList`, fixed-length lexicographic word tables
     `allWordsOfLen n` (`2^n` words), bounded-length tables `allWordsLeLen k` (`2^(k+1) - 1` words),
     and length-exact zero-padded words `padOne n y`.
2. **Concrete Clocked Word Machine `HProg` and Universal Machine `evalU` (Section 2):**
   - An explicit 13-constructor finite-syntax clocked programming language `HProg` with verified
     prefix-free binary encoding `encodeHProg` / `decodeHProg`, including general-purpose word/list/
     arithmetic operations, sequential composition, bounded iteration (`iter`), bounded universal
     self-simulation (`simUniv`), and partial-recursive code execution (`partrec`).
   - Mutually defined, purely structurally recursive step-counted evaluators `runHProg` and `evalU`
     that enforce exact step-budget accounting (`runHProg_shift`, `runHProg_output_length_le_steps`,
     `evalU_mono`, `evalU_det`, `evalU_output_length_lt`).
3. **Generalized Time-Bounded Kolmogorov Complexity & `K[f(n), g(n)]` (Section 3):**
   - Concrete predicates `HasTimeBoundedCondK`, `HasTimeBoundedK`, `HasLenTimeBoundedK`,
     `HasCondK`, `HasK`, classes `KClass` (`K[f, g]`), `KLenClass` (length-given `K[f, g]`),
     and `ENat`-valued complexity functions `timeBoundedCondK` and `timeBoundedK`.
4. **Fundamental Structural Theorems (Section 4):**
   - **Invariance / Optimality (`timeBounded_invariance`, `timeBounded_invariance_log`,
     `timeBounded_invariance_enat`, `timeBounded_invariance_of_sim`):** every concrete clocked
     machine `M` embeds into `evalU` with explicit additive program constant
     `simConst M = 2 * |encodeHProg M.prog| + 5` and explicit step overhead
     `simConst M * t + simConst M ≤ simConst M * t * (Nat.log 2 (t + 2) + 1) + simConst M`.
   - **Exact Counting / Incompressibility (`compressible_count_le`,
     `incompressible_count_lower_bound`, `unbounded_incompressible_count_lower_bound`):**
     for every `n`, `k ≤ n`, auxiliary input `aux`, and time bound `t`, strictly fewer than
     `2^(n - k)` (at most `2^(n - k) - 1`) strings of length `n` have `K^t(x | aux) < n - k`,
     so at least `2^n - (2^(n - k) - 1)` strings of length `n` are `(n - k)`-incompressible.
   - **Monotonicity & Constructive Upper Bounds:** `KClass_mono`, `hasTimeBoundedK_copy`
     (`K^t(x) ≤ |x| + 1`), `hasLenTimeBoundedK_le_len` (`K^t(x | 1^|x|) ≤ |x|`),
     `hasTimeBoundedK_repeatZero`, and `hasTimeBoundedK_periodic`.

## Scope Disclosure

- All operational definitions (`wordToNat`, `natToWord`, `encodeHProg`, `decodeHProg`, `runHProg`,
  `evalU`, `allWordsOfLen`, `allWordsLeLen`, `compressibleWords`) are kernel-computable and
  structurally recursive with zero `WellFounded.fix` wrappers in the evaluator core.
- The `HProg` step counter models word-level/bit-length step accounting (each primitive charges
  at least its input and output bit-lengths plus 1, and `evalU` charges `|encodeHProg M| + 1` per
  simulated step of `M`), rather than single-tape head transitions; invariance for external machine
  models simulated by `HProg` with polynomial or quasilinear overhead is provided by
  `timeBounded_invariance_of_sim`.
-/

set_option autoImplicit false

namespace PNP.Hartmanis83TimeBoundedKolmCore

/-! ## Section 1: Binary Words, Bijective Base-2 Coding, Prefix-Free Delimiting, and Enumerations -/

/-- Binary words over `{false, true}` (`0`/`1`). -/
abbrev Word := List Bool

/-- Bijective base-2 encoding from binary words to natural numbers:
`[] ↦ 0`, `false :: w ↦ 2 * wordToNat w + 1`, `true :: w ↦ 2 * wordToNat w + 2`. -/
def wordToNat : Word → ℕ
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Fuel-indexed structural decoder from natural numbers to binary words (bijective base-2). -/
def natToWordAux : ℕ → ℕ → Word
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 => (decide (n % 2 = 1)) :: natToWordAux fuel (n / 2)

/-- Exact inverse of `wordToNat`, converting any natural number to its bijective base-2 word. -/
def natToWord (n : ℕ) : Word := natToWordAux n n

/-- Once `n ≤ fuel`, `natToWordAux fuel n` is independent of `fuel`. -/
theorem natToWordAux_eq_of_le : ∀ {fuel₁ fuel₂ n : ℕ},
    n ≤ fuel₁ → n ≤ fuel₂ → natToWordAux fuel₁ n = natToWordAux fuel₂ n
  | 0, 0, 0, _, _ => rfl
  | 0, _ + 1, 0, _, _ => rfl
  | fuel₁ + 1, 0, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, n + 1, h1, h2 => by
      simp only [natToWordAux]
      congr 1
      exact natToWordAux_eq_of_le (by omega) (by omega)

/-- Base equation `natToWord 0 = []`. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := rfl

/-- Recursive step equation for `natToWord (n + 1)`. -/
theorem natToWord_succ (n : ℕ) :
    natToWord (n + 1) = (decide (n % 2 = 1)) :: natToWord (n / 2) := by
  unfold natToWord
  simp only [natToWordAux]
  congr 1
  exact natToWordAux_eq_of_le (by omega) (Nat.le_refl _)

/-- Left inverse: `wordToNat (natToWord n) = n`. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rfl
      | succ m =>
          rw [natToWord_succ]
          have hih := ih (m / 2) (by omega)
          by_cases hmod : m % 2 = 1
          · simp [hmod, wordToNat, hih]
            omega
          · simp [hmod, wordToNat, hih]
            omega

/-- Right inverse: `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      cases b with
      | false =>
          change natToWord (2 * wordToNat w + 1) = false :: w
          rw [natToWord_succ]
          have hm : (2 * wordToNat w) % 2 = 0 := by omega
          have hd : (2 * wordToNat w) / 2 = wordToNat w := by omega
          simp [hm, hd, ih]
      | true =>
          change natToWord ((2 * wordToNat w + 1) + 1) = true :: w
          rw [natToWord_succ]
          have hm : (2 * wordToNat w + 1) % 2 = 1 := by omega
          have hd : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
          simp [hm, hd, ih]

/-- Injectivity of `wordToNat`. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  have := congrArg natToWord h
  simpa using this

/-- Injectivity of `natToWord`. -/
theorem natToWord_injective : Function.Injective natToWord := fun _ _ h => by
  have := congrArg wordToNat h
  simpa using this

/-- Exact bit-length of `natToWord n`: `(natToWord n).length = Nat.log 2 (n + 1)`. -/
@[simp] theorem natToWord_length (n : ℕ) : (natToWord n).length = Nat.log 2 (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [natToWord_succ, List.length_cons, ih (m / 2) (by omega)]
          have hge : 2 ≤ m + 2 := by omega
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hge]
          have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
          rw [hdiv]

/-- Lower bound relating word length to its bijective base-2 value: `2 ^ |w| ≤ wordToNat w + 1`. -/
theorem two_pow_le_wordToNat_succ (w : Word) : 2 ^ w.length ≤ wordToNat w + 1 := by
  induction w with
  | nil => simp [wordToNat]
  | cons b w ih =>
      cases b <;> simp only [List.length_cons, Nat.pow_succ, wordToNat] <;> omega

/-- Upper bound relating word length to its bijective base-2 value:
`wordToNat w + 1 < 2 ^ (|w| + 1)`. -/
theorem wordToNat_succ_lt_two_pow (w : Word) : wordToNat w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [wordToNat]
  | cons b w ih =>
      cases b <;> simp only [List.length_cons, Nat.pow_succ, wordToNat] <;> omega

/-- Exact characterization of bounded-length words via bijective base-2 index:
`|w| ≤ k ↔ wordToNat w < 2 ^ (k + 1) - 1`. -/
theorem length_le_iff_wordToNat_lt (w : Word) (k : ℕ) :
    w.length ≤ k ↔ wordToNat w < 2 ^ (k + 1) - 1 := by
  constructor
  · intro hle
    have hlt := wordToNat_succ_lt_two_pow w
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_right hle 1)
    omega
  · intro hlt
    have hge := two_pow_le_wordToNat_succ w
    have hpow : 2 ^ w.length < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega
    have hltLen : w.length < k + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega

/-- Exact characterization of strictly-bounded-length words:
`|w| < m ↔ wordToNat w < 2 ^ m - 1`. -/
theorem length_lt_iff_wordToNat_lt (w : Word) (m : ℕ) :
    w.length < m ↔ wordToNat w < 2 ^ m - 1 := by
  cases m with
  | zero => simp
  | succ k =>
      rw [Nat.lt_succ_iff]
      exact length_le_iff_wordToNat_lt w k

/-- Prefix-free bit-doubling encoding of a binary word:
each bit `b` becomes `[b, b]`, terminated by `[false, true]`. -/
def encodeDelim : Word → Word
  | [] => [false, true]
  | b :: bs => b :: b :: encodeDelim bs

/-- Exact bit-length of `encodeDelim w`: `2 * |w| + 2`. -/
@[simp] theorem encodeDelim_length (w : Word) : (encodeDelim w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [encodeDelim, ih]; omega

/-- Decoder for `encodeDelim`, returning the decoded payload word and remaining suffix. -/
def decodeDelim : Word → Option (Word × Word)
  | false :: false :: rest => (decodeDelim rest).map fun p => (false :: p.1, p.2)
  | true :: true :: rest => (decodeDelim rest).map fun p => (true :: p.1, p.2)
  | false :: true :: rest => some ([], rest)
  | _ => none

/-- Exact prefix-free round-trip: `decodeDelim (encodeDelim w ++ rest) = some (w, rest)`. -/
@[simp] theorem decodeDelim_encodeDelim (w rest : Word) :
    decodeDelim (encodeDelim w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [encodeDelim, decodeDelim, ih]

/-- Decoded suffix is strictly shorter than the input word. -/
theorem decodeDelim_snd_length_lt : ∀ {s w rest : Word},
    decodeDelim s = some (w, rest) → rest.length < s.length
  | false :: false :: s, w, rest, h => by
      simp only [decodeDelim, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨w', r'⟩, hr, heq⟩
      cases heq
      have := decodeDelim_snd_length_lt hr
      simp; omega
  | true :: true :: s, w, rest, h => by
      simp only [decodeDelim, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨w', r'⟩, hr, heq⟩
      cases heq
      have := decodeDelim_snd_length_lt hr
      simp; omega
  | false :: true :: s, w, rest, h => by
      simp only [decodeDelim, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
  | [], _, _, h => by simp [decodeDelim] at h
  | [b], _, _, h => by cases b <;> simp [decodeDelim] at h
  | true :: false :: _, _, _, h => by simp [decodeDelim] at h

/-- Decoded payload is no longer than the input word. -/
theorem decodeDelim_fst_length_le : ∀ {s w rest : Word},
    decodeDelim s = some (w, rest) → 2 * w.length + 2 + rest.length = s.length
  | false :: false :: s, w, rest, h => by
      simp only [decodeDelim, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨w', r'⟩, hr, heq⟩
      cases heq
      have := decodeDelim_fst_length_le hr
      simp; omega
  | true :: true :: s, w, rest, h => by
      simp only [decodeDelim, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨w', r'⟩, hr, heq⟩
      cases heq
      have := decodeDelim_fst_length_le hr
      simp; omega
  | false :: true :: s, w, rest, h => by
      simp only [decodeDelim, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp; omega
  | [], _, _, h => by simp [decodeDelim] at h
  | [b], _, _, h => by cases b <;> simp [decodeDelim] at h
  | true :: false :: _, _, _, h => by simp [decodeDelim] at h

/-- Self-delimiting pairing of two binary words: `encodeDelim a ++ b`. -/
def pairWords (a b : Word) : Word := encodeDelim a ++ b

/-- Unpairing inverse of `pairWords`. -/
def unpairWords (s : Word) : Option (Word × Word) := decodeDelim s

/-- Exact pairing round-trip `unpairWords (pairWords a b) = some (a, b)`. -/
@[simp] theorem unpairWords_pairWords (a b : Word) :
    unpairWords (pairWords a b) = some (a, b) :=
  decodeDelim_encodeDelim a b

/-- Exact length of `pairWords a b`: `2 * |a| + 2 + |b|`. -/
@[simp] theorem pairWords_length (a b : Word) :
    (pairWords a b).length = 2 * a.length + 2 + b.length := by
  simp [pairWords, encodeDelim_length]

/-- Prefix-free encoding of a list of binary words:
`[] ↦ [false]`, `w :: ws ↦ true :: encodeDelim w ++ encodeWordList ws`. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: (encodeDelim w ++ encodeWordList ws)

/-- Structural fuel-bounded decoder for `encodeWordList`. -/
def decodeWordListAux : ℕ → Word → Option (List Word)
  | _, [false] => some []
  | fuel + 1, true :: rest =>
      match decodeDelim rest with
      | some (w, rem) => (decodeWordListAux fuel rem).map (w :: ·)
      | none => none
  | _, _ => none

/-- Decoder for `encodeWordList`. -/
def decodeWordList (s : Word) : Option (List Word) := decodeWordListAux s.length s

/-- Once `s.length ≤ fuel`, `decodeWordListAux fuel s` is independent of `fuel`. -/
theorem decodeWordListAux_eq_of_le : ∀ {fuel₁ fuel₂ : ℕ} {s : Word},
    s.length ≤ fuel₁ → s.length ≤ fuel₂ → decodeWordListAux fuel₁ s = decodeWordListAux fuel₂ s
  | 0, 0, [false], _, _ => rfl
  | 0, _ + 1, [false], _, _ => rfl
  | _ + 1, 0, [false], _, _ => rfl
  | _ + 1, _ + 1, [false], _, _ => rfl
  | 0, 0, [], _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, _ + 1, [], _, _ => rfl
  | _ + 1, _ + 1, false :: _ :: _, _, _ => rfl
  | _ + 1, _ + 1, true :: rest, h1, h2 => by
      simp only [decodeWordListAux]
      cases hdec : decodeDelim rest with
      | none => rfl
      | some p =>
          obtain ⟨w, rem⟩ := p
          have hlt := decodeDelim_snd_length_lt hdec
          simp only [List.length_cons] at h1 h2
          dsimp only
          congr 1
          exact decodeWordListAux_eq_of_le (by omega) (by omega)
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _ + 1, 0, _ :: _, _, h2 => by simp at h2

/-- Exact round-trip `decodeWordList (encodeWordList ws) = some ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      unfold decodeWordList at ih ⊢
      simp only [encodeWordList, List.length_cons, decodeWordListAux, decodeDelim_encodeDelim]
      have hle : (encodeWordList ws).length ≤ (encodeDelim w ++ encodeWordList ws).length := by
        simp
      rw [decodeWordListAux_eq_of_le hle (Nat.le_refl _), ih]
      rfl

/-- Number of elements in a decoded word list never exceeds the bit-length of its encoding. -/
theorem decodeWordListAux_length_le : ∀ {fuel : ℕ} {s : Word} {ws : List Word},
    decodeWordListAux fuel s = some ws → ws.length ≤ s.length
  | _, [false], ws, h => by
      simp [decodeWordListAux] at h
      subst h; simp
  | 0, [], _, h => by simp [decodeWordListAux] at h
  | 0, true :: _, _, h => by simp [decodeWordListAux] at h
  | 0, false :: _ :: _, _, h => by simp [decodeWordListAux] at h
  | _ + 1, [], _, h => by simp [decodeWordListAux] at h
  | _ + 1, false :: _ :: _, _, h => by simp [decodeWordListAux] at h
  | fuel + 1, true :: rest, ws, h => by
      simp only [decodeWordListAux] at h
      cases hdec : decodeDelim rest with
      | none => rw [hdec] at h; cases h
      | some p =>
          rw [hdec] at h
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨ws', hws', rfl⟩
          have hlt := decodeDelim_snd_length_lt hdec
          have hih := decodeWordListAux_length_le hws'
          simp; omega

/-- Cardinality of any decoded word list is bounded by its encoded bit-length. -/
theorem decodeWordList_length_le {s : Word} {ws : List Word}
    (h : decodeWordList s = some ws) : ws.length ≤ s.length :=
  decodeWordListAux_length_le h

/-- Encoding of `Option Word` as a binary word: `none ↦ []`, `some w ↦ true :: w`. -/
def encodeOptWord : Option Word → Word
  | none => []
  | some w => true :: w

/-- Decoding of `Option Word` from `encodeOptWord`. -/
def decodeOptWord : Word → Option Word
  | true :: w => some w
  | _ => none

/-- Exact round-trip `decodeOptWord (encodeOptWord o) = o`. -/
@[simp] theorem decodeOptWord_encodeOptWord (o : Option Word) :
    decodeOptWord (encodeOptWord o) = o := by
  cases o <;> rfl

/-- Fixed-length lexicographic (`false < true`) binary representation of `j mod 2^n` of width `n`. -/
def natToFixedWord : ℕ → ℕ → Word
  | 0, _ => []
  | n + 1, j => (decide ((j / 2 ^ n) % 2 = 1)) :: natToFixedWord n j

/-- Exact length of `natToFixedWord n j`. -/
@[simp] theorem natToFixedWord_length (n j : ℕ) : (natToFixedWord n j).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToFixedWord, ih]

/-- Big-endian numeric value of a binary word (`[] ↦ 0`). -/
def fixedWordToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + fixedWordToNat bs

/-- `fixedWordToNat w` is strictly below `2 ^ w.length`. -/
theorem fixedWordToNat_lt (w : Word) : fixedWordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [fixedWordToNat]
  | cons b bs ih =>
      cases b <;> simp [fixedWordToNat, Nat.pow_succ] <;> omega

/-- `natToFixedWord n j` depends only on `j % 2 ^ n`. -/
theorem natToFixedWord_mod (n j : ℕ) :
    natToFixedWord n (j % 2 ^ n) = natToFixedWord n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      simp only [natToFixedWord]
      have hbit : ((j % 2 ^ (n + 1)) / 2 ^ n) % 2 = (j / 2 ^ n) % 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self, Nat.mod_mod]
      have hrem : (j % 2 ^ (n + 1)) % 2 ^ n = j % 2 ^ n := by
        rw [Nat.pow_succ]
        exact Nat.mod_mul_right_mod j (2 ^ n) 2
      rw [hbit, ← ih (j % 2 ^ (n + 1)), hrem, ih]

/-- Left inverse modulo `2 ^ n`: `fixedWordToNat (natToFixedWord n j) = j % 2 ^ n`. -/
theorem fixedWordToNat_natToFixedWord (n j : ℕ) :
    fixedWordToNat (natToFixedWord n j) = j % 2 ^ n := by
  induction n with
  | zero => simp [natToFixedWord, fixedWordToNat, Nat.mod_one]
  | succ n ih =>
      simp only [natToFixedWord, fixedWordToNat, natToFixedWord_length, ih]
      have hdiv : j % 2 ^ (n + 1) = (j % 2 ^ (n + 1)) / 2 ^ n * 2 ^ n + j % 2 ^ n := by
        have h1 := Nat.div_add_mod (j % 2 ^ (n + 1)) (2 ^ n)
        have h2 : (j % 2 ^ (n + 1)) % 2 ^ n = j % 2 ^ n := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_right_mod j (2 ^ n) 2
        rw [Nat.mul_comm] at h1
        omega
      have hq : (j % 2 ^ (n + 1)) / 2 ^ n = (j / 2 ^ n) % 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
      have hqlt : (j / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hb : (j / 2 ^ n) % 2 = 1
      · simp [hb]; rw [hdiv, hq, hb]; omega
      · have hb0 : (j / 2 ^ n) % 2 = 0 := by omega
        simp [hb]; rw [hdiv, hq, hb0]; omega

/-- Right inverse: `natToFixedWord w.length (fixedWordToNat w) = w`. -/
@[simp] theorem natToFixedWord_fixedWordToNat (w : Word) :
    natToFixedWord w.length (fixedWordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, natToFixedWord, fixedWordToNat]
      have hlt := fixedWordToNat_lt bs
      have hpos : 0 < 2 ^ bs.length := Nat.two_pow_pos bs.length
      cases b with
      | false =>
          have hdiv : fixedWordToNat bs / 2 ^ bs.length = 0 := Nat.div_eq_of_lt hlt
          simp [hdiv, ih]
      | true =>
          have hdiv : (2 ^ bs.length + fixedWordToNat bs) / 2 ^ bs.length = 1 := by
            rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hlt]
          have hmod : (2 ^ bs.length + fixedWordToNat bs) % 2 ^ bs.length = fixedWordToNat bs := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          simp only [↓reduceIte, hdiv, Nat.one_mod, decide_true, List.cons.injEq, true_and]
          rw [← natToFixedWord_mod bs.length (2 ^ bs.length + fixedWordToNat bs), hmod, ih]

/-- All `2^n` binary words of exact length `n`, listed in lexicographic order. -/
def allWordsOfLen (n : ℕ) : List Word :=
  (List.range (2 ^ n)).map (natToFixedWord n)

/-- Exact length of `allWordsOfLen n`: `2 ^ n`. -/
@[simp] theorem allWordsOfLen_length (n : ℕ) : (allWordsOfLen n).length = 2 ^ n := by
  simp [allWordsOfLen]

/-- Exact membership in `allWordsOfLen n`: `w ∈ allWordsOfLen n ↔ w.length = n`. -/
@[simp] theorem mem_allWordsOfLen_iff (n : ℕ) (w : Word) :
    w ∈ allWordsOfLen n ↔ w.length = n := by
  unfold allWordsOfLen
  rw [List.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact natToFixedWord_length n j
  · intro hlen
    refine ⟨fixedWordToNat w, ?_, ?_⟩
    · rw [List.mem_range, ← hlen]
      exact fixedWordToNat_lt w
    · rw [← hlen]
      exact natToFixedWord_fixedWordToNat w

/-- `allWordsOfLen n` is duplicate-free. -/
theorem allWordsOfLen_nodup (n : ℕ) : (allWordsOfLen n).Nodup := by
  unfold allWordsOfLen
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have h1 := fixedWordToNat_natToFixedWord n i
  have h2 := fixedWordToNat_natToFixedWord n j
  rw [heq] at h1
  rw [h2, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1.symm

/-- All `2^(k + 1) - 1` binary words of length `≤ k`, ordered by bijective base-2 index. -/
def allWordsLeLen (k : ℕ) : List Word :=
  (List.range (2 ^ (k + 1) - 1)).map natToWord

/-- Exact length of `allWordsLeLen k`: `2 ^ (k + 1) - 1`. -/
@[simp] theorem allWordsLeLen_length (k : ℕ) : (allWordsLeLen k).length = 2 ^ (k + 1) - 1 := by
  simp [allWordsLeLen]

/-- Exact membership in `allWordsLeLen k`: `w ∈ allWordsLeLen k ↔ w.length ≤ k`. -/
@[simp] theorem mem_allWordsLeLen_iff (k : ℕ) (w : Word) :
    w ∈ allWordsLeLen k ↔ w.length ≤ k := by
  unfold allWordsLeLen
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact (length_le_iff_wordToNat_lt (natToWord i) k).mpr (by simpa using hi)
  · intro hle
    exact ⟨wordToNat w, List.mem_range.mpr ((length_le_iff_wordToNat_lt w k).mp hle),
      natToWord_wordToNat w⟩

/-- `allWordsLeLen k` is duplicate-free. -/
theorem allWordsLeLen_nodup (k : ℕ) : (allWordsLeLen k).Nodup :=
  List.Nodup.map natToWord_injective List.nodup_range

/-- All `2^m - 1` binary words of length strictly `< m`. -/
def allWordsLtLen (m : ℕ) : List Word :=
  (List.range (2 ^ m - 1)).map natToWord

/-- Exact length of `allWordsLtLen m`: `2 ^ m - 1`. -/
@[simp] theorem allWordsLtLen_length (m : ℕ) : (allWordsLtLen m).length = 2 ^ m - 1 := by
  simp [allWordsLtLen]

/-- Exact membership in `allWordsLtLen m`: `w ∈ allWordsLtLen m ↔ w.length < m`. -/
@[simp] theorem mem_allWordsLtLen_iff (m : ℕ) (w : Word) :
    w ∈ allWordsLtLen m ↔ w.length < m := by
  unfold allWordsLtLen
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact (length_lt_iff_wordToNat_lt (natToWord i) m).mpr (by simpa using hi)
  · intro hlt
    exact ⟨wordToNat w, List.mem_range.mpr ((length_lt_iff_wordToNat_lt w m).mp hlt),
      natToWord_wordToNat w⟩

/-- `allWordsLtLen m` is duplicate-free. -/
theorem allWordsLtLen_nodup (m : ℕ) : (allWordsLtLen m).Nodup :=
  List.Nodup.map natToWord_injective List.nodup_range

/-- Length-`n` zero-padded word with leading `true` delimiter: `0^(n - |y| - 1) ++ (true :: y)`. -/
def padOne (n : ℕ) (y : Word) : Word :=
  List.replicate (n - y.length - 1) false ++ (true :: y)

/-- When `|y| < n`, `padOne n y` has exact length `n`. -/
theorem padOne_length {n : ℕ} {y : Word} (h : y.length < n) : (padOne n y).length = n := by
  simp [padOne]; omega

/-- `padOne n y` always contains `true`, so it is never equal to `0^n`. -/
theorem padOne_ne_zeros (n : ℕ) (y : Word) : padOne n y ≠ List.replicate n false := by
  intro h
  have hmem : true ∈ padOne n y := by simp [padOne]
  rw [h] at hmem
  have := List.eq_of_mem_replicate hmem
  cases this

/-- Helper: stripping leading `false` bits from `0^a ++ (true :: y)` recovers `a` and `y`. -/
private theorem replicate_false_cons_true_inj : ∀ {a b : ℕ} {y₁ y₂ : Word},
    List.replicate a false ++ (true :: y₁) = List.replicate b false ++ (true :: y₂) →
    a = b ∧ y₁ = y₂
  | 0, 0, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | 0, b + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, y₁, y₂, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hab, hy⟩ := replicate_false_cons_true_inj h
      exact ⟨congrArg Nat.succ hab, hy⟩

/-- `padOne n` is injective on words of length `< n`. -/
theorem padOne_inj {n : ℕ} {y₁ y₂ : Word}
    (_h1 : y₁.length < n) (_h2 : y₂.length < n) (heq : padOne n y₁ = padOne n y₂) :
    y₁ = y₂ :=
  (replicate_false_cons_true_inj heq).2

/-- Every word `x` of length `n` is either `0^n` or `padOne n y` for some `y` with `|y| < n`. -/
theorem eq_zeros_or_padOne : ∀ (x : Word),
    x = List.replicate x.length false ∨ ∃ y : Word, y.length < x.length ∧ x = padOne x.length y
  | [] => Or.inl rfl
  | true :: xs =>
      Or.inr ⟨xs, by simp, by simp [padOne]⟩
  | false :: xs => by
      rcases eq_zeros_or_padOne xs with h0 | ⟨y, hylt, hy⟩
      · left
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) h0
      · right
        refine ⟨y, by simp; omega, ?_⟩
        simp only [List.length_cons, padOne]
        have hsub : xs.length + 1 - y.length - 1 = (xs.length - y.length - 1) + 1 := by omega
        rw [hsub, List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) hy

/-! ## Section 2: Concrete Clocked Word Machine `HProg` and Universal Machine `evalU` -/

/-- General-purpose primitive word, list, and binary-arithmetic operations of `HProg`. -/
inductive WordOp : Type
  -- Bit-length of the input word encoded in bijective base-2.
  | len
  -- Equality test on a paired word `pairWords a b` (`[true]` if equal, `[]` otherwise).
  | eqPair
  -- Addition on bijective base-2 natural numbers `pairWords a b`.
  | addNat
  -- Truncated subtraction on bijective base-2 natural numbers `pairWords a b`.
  | subNat
  -- Multiplication on bijective base-2 natural numbers `pairWords a b`.
  | mulNat
  -- Exponentiation on bijective base-2 natural numbers `pairWords a b`.
  | powNat
  -- Base-2 logarithm `Nat.log 2 (n + 1)` on bijective base-2 `n`.
  | log2Succ
  -- Unary tally word `1^n` from bijective base-2 `n`.
  | unaryOfNat
  -- Word concatenation on `pairWords a b`.
  | appendPair
  -- Prepend element `x` onto an encoded word list `l` given `pairWords x l`.
  | listCons
  -- Index element `idx` of an encoded word list `l` given `pairWords l idx`.
  | listNth
  -- Membership test `x ∈ l` on an encoded word list `l` given `pairWords x l`.
  | listMem
  -- Fixed-length lexicographic word `natToFixedWord n j` given `pairWords n j`.
  | wordOfLenIdx
  -- Test whether an `encodeOptWord` value is `some _` (`[true]` vs `[]`).
  | isSomeOpt
  -- Unwrap an `encodeOptWord` value (`true :: x ↦ some x`, else `none`).
  | unwrapOpt
  -- Wrap a word `x` as `encodeOptWord (some x) = true :: x`.
  | wrapSome
  deriving DecidableEq, Repr

/-- Semantics of elementary `WordOp` operations. -/
def evalWordOp (wop : WordOp) (inp : Word) : Option Word :=
  match wop with
  | .len => some (natToWord inp.length)
  | .eqPair =>
      match unpairWords inp with
      | some (a, b) => some (if a = b then [true] else [])
      | none => none
  | .addNat =>
      match unpairWords inp with
      | some (a, b) => some (natToWord (wordToNat a + wordToNat b))
      | none => none
  | .subNat =>
      match unpairWords inp with
      | some (a, b) => some (natToWord (wordToNat a - wordToNat b))
      | none => none
  | .mulNat =>
      match unpairWords inp with
      | some (a, b) => some (natToWord (wordToNat a * wordToNat b))
      | none => none
  | .powNat =>
      match unpairWords inp with
      | some (a, b) => some (natToWord (wordToNat a ^ wordToNat b))
      | none => none
  | .log2Succ => some (natToWord (Nat.log 2 (wordToNat inp + 1)))
  | .unaryOfNat => some (List.replicate (wordToNat inp) true)
  | .appendPair =>
      match unpairWords inp with
      | some (a, b) => some (a ++ b)
      | none => none
  | .listCons =>
      match unpairWords inp with
      | some (x, l) => some (true :: (encodeDelim x ++ l))
      | none => none
  | .listNth =>
      match unpairWords inp with
      | some (l, idxW) =>
          match decodeWordList l with
          | some ws => ws[wordToNat idxW]?
          | none => none
      | none => none
  | .listMem =>
      match unpairWords inp with
      | some (x, l) =>
          match decodeWordList l with
          | some ws => some (if x ∈ ws then [true] else [])
          | none => none
      | none => none
  | .wordOfLenIdx =>
      match unpairWords inp with
      | some (nW, jW) => some (natToFixedWord (wordToNat nW) (wordToNat jW))
      | none => none
  | .isSomeOpt =>
      match inp with
      | true :: _ => some [true]
      | _ => some []
  | .unwrapOpt =>
      match inp with
      | true :: x => some x
      | _ => none
  | .wrapSome => some (true :: inp)

/-- Fixed 4-bit encoding of a `WordOp`. -/
def encodeWordOp : WordOp → Word
  | .len          => [false, false, false, false]
  | .eqPair       => [false, false, false, true]
  | .addNat       => [false, false, true,  false]
  | .subNat       => [false, false, true,  true]
  | .mulNat       => [false, true,  false, false]
  | .powNat       => [false, true,  false, true]
  | .log2Succ     => [false, true,  true,  false]
  | .unaryOfNat   => [false, true,  true,  true]
  | .appendPair   => [true,  false, false, false]
  | .listCons     => [true,  false, false, true]
  | .listNth      => [true,  false, true,  false]
  | .listMem      => [true,  false, true,  true]
  | .wordOfLenIdx => [true,  true,  false, false]
  | .isSomeOpt    => [true,  true,  false, true]
  | .unwrapOpt    => [true,  true,  true,  false]
  | .wrapSome     => [true,  true,  true,  true]

/-- Prefix parser for 4-bit `WordOp` tags. -/
def parseWordOp : Word → Option (WordOp × Word)
  | false :: false :: false :: false :: rest => some (.len, rest)
  | false :: false :: false :: true  :: rest => some (.eqPair, rest)
  | false :: false :: true  :: false :: rest => some (.addNat, rest)
  | false :: false :: true  :: true  :: rest => some (.subNat, rest)
  | false :: true  :: false :: false :: rest => some (.mulNat, rest)
  | false :: true  :: false :: true  :: rest => some (.powNat, rest)
  | false :: true  :: true  :: false :: rest => some (.log2Succ, rest)
  | false :: true  :: true  :: true  :: rest => some (.unaryOfNat, rest)
  | true  :: false :: false :: false :: rest => some (.appendPair, rest)
  | true  :: false :: false :: true  :: rest => some (.listCons, rest)
  | true  :: false :: true  :: false :: rest => some (.listNth, rest)
  | true  :: false :: true  :: true  :: rest => some (.listMem, rest)
  | true  :: true  :: false :: false :: rest => some (.wordOfLenIdx, rest)
  | true  :: true  :: false :: true  :: rest => some (.isSomeOpt, rest)
  | true  :: true  :: true  :: false :: rest => some (.unwrapOpt, rest)
  | true  :: true  :: true  :: true  :: rest => some (.wrapSome, rest)
  | _ => none

/-- Exact round-trip for `parseWordOp (encodeWordOp wop ++ rest)`. -/
@[simp] theorem parseWordOp_encodeWordOp (wop : WordOp) (rest : Word) :
    parseWordOp (encodeWordOp wop ++ rest) = some (wop, rest) := by
  cases wop <;> rfl

/-- Concrete clocked word-machine syntax (`HProg`), finitely encodable into binary strings. -/
inductive HProg : Type
  -- Return the primary input word `inp`.
  | copy
  -- Return the auxiliary input word `aux`.
  | readAux
  -- Return a constant binary word `w`.
  | const (w : Word)
  -- Extract the first component of `unpairWords inp`.
  | fst
  -- Extract the second component of `unpairWords inp`.
  | snd
  -- Execute an elementary `WordOp` primitive.
  | op (wop : WordOp)
  -- Sequential composition: run `p` then pass its output to `q`.
  | comp (p q : HProg)
  -- Auxiliary binding: evaluate `a` to obtain a new `aux'` for `b`.
  | withAux (a b : HProg)
  -- Pair the outputs of `p` and `q` via `pairWords`.
  | pair (p q : HProg)
  -- Conditional branch: execute `t` if `c` outputs a non-empty word, else `f`.
  | cond (c t f : HProg)
  -- Bounded iteration: evaluate `count` to `N`, `init` to `acc₀`, and apply `step` `N` times.
  | iter (count init step : HProg)
  -- Universal self-simulation: given `(prog, (arg, cap))`, execute `evalU cap prog arg`.
  | simUniv
  -- Execute a partial-recursive `Nat.Partrec.Code` via step-counted `evaln`.
  | partrec (c : Nat.Partrec.Code)

/-- Prefix-free binary encoding of `HProg` programs using 4-bit constructor tags. -/
def encodeHProg : HProg → Word
  | .copy         => [false, false, false, false]
  | .readAux      => [false, false, false, true]
  | .const w      => [false, false, true,  false] ++ encodeDelim w
  | .fst          => [false, false, true,  true]
  | .snd          => [false, true,  false, false]
  | .op wop       => [false, true,  false, true] ++ encodeWordOp wop
  | .comp p q     => [false, true,  true,  false] ++ encodeHProg p ++ encodeHProg q
  | .withAux a b  => [false, true,  true,  true] ++ encodeHProg a ++ encodeHProg b
  | .pair p q     => [true,  false, false, false] ++ encodeHProg p ++ encodeHProg q
  | .cond c t f   => [true,  false, false, true] ++ encodeHProg c ++ encodeHProg t ++ encodeHProg f
  | .iter n i s   => [true,  false, true,  false] ++ encodeHProg n ++ encodeHProg i ++ encodeHProg s
  | .simUniv      => [true,  false, true,  true]
  | .partrec c    => [true,  true,  false, false] ++ encodeDelim (natToWord c.encodeCode)

/-- Every encoded `HProg` has bit-length at least `4`. -/
theorem encodeHProg_length_ge_four (P : HProg) : 4 ≤ (encodeHProg P).length := by
  cases P <;> simp [encodeHProg]

/-- Structural fuel-bounded prefix parser for `encodeHProg`. -/
def parseHProgAux : ℕ → Word → Option (HProg × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: rest => some (.copy, rest)
  | _ + 1, false :: false :: false :: true  :: rest => some (.readAux, rest)
  | _ + 1, false :: false :: true  :: false :: rest =>
      (decodeDelim rest).map fun p => (.const p.1, p.2)
  | _ + 1, false :: false :: true  :: true  :: rest => some (.fst, rest)
  | _ + 1, false :: true  :: false :: false :: rest => some (.snd, rest)
  | _ + 1, false :: true  :: false :: true  :: rest =>
      (parseWordOp rest).map fun p => (.op p.1, p.2)
  | fuel + 1, false :: true  :: true  :: false :: rest =>
      match parseHProgAux fuel rest with
      | some (p, r1) => (parseHProgAux fuel r1).map fun q => (.comp p q.1, q.2)
      | none => none
  | fuel + 1, false :: true  :: true  :: true  :: rest =>
      match parseHProgAux fuel rest with
      | some (a, r1) => (parseHProgAux fuel r1).map fun b => (.withAux a b.1, b.2)
      | none => none
  | fuel + 1, true  :: false :: false :: false :: rest =>
      match parseHProgAux fuel rest with
      | some (p, r1) => (parseHProgAux fuel r1).map fun q => (.pair p q.1, q.2)
      | none => none
  | fuel + 1, true  :: false :: false :: true  :: rest =>
      match parseHProgAux fuel rest with
      | some (c, r1) =>
          match parseHProgAux fuel r1 with
          | some (t, r2) => (parseHProgAux fuel r2).map fun f => (.cond c t f.1, f.2)
          | none => none
      | none => none
  | fuel + 1, true  :: false :: true  :: false :: rest =>
      match parseHProgAux fuel rest with
      | some (n, r1) =>
          match parseHProgAux fuel r1 with
          | some (i, r2) => (parseHProgAux fuel r2).map fun s => (.iter n i s.1, s.2)
          | none => none
      | none => none
  | _ + 1, true  :: false :: true  :: true  :: rest => some (.simUniv, rest)
  | _ + 1, true  :: true  :: false :: false :: rest =>
      (decodeDelim rest).map fun p => (.partrec (Nat.Partrec.Code.ofNatCode (wordToNat p.1)), p.2)
  | _ + 1, _ => none

/-- Full decoder for `encodeHProg`, requiring that the entire bitstring be consumed. -/
def decodeHProg (s : Word) : Option HProg :=
  match parseHProgAux s.length s with
  | some (p, []) => some p
  | _ => none

/-- Prefix-parsing correctness for `parseHProgAux` whenever `fuel ≥ (encodeHProg P).length`. -/
theorem parseHProgAux_encodeHProg (P : HProg) :
    ∀ (rest : Word) (fuel : ℕ), (encodeHProg P).length ≤ fuel →
      parseHProgAux fuel (encodeHProg P ++ rest) = some (P, rest) := by
  induction P with
  | copy =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f => rfl
  | readAux =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f => rfl
  | const w =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          simp only [encodeHProg, List.cons_append, List.nil_append,
            parseHProgAux, decodeDelim_encodeDelim, Option.map_some]
  | fst =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f => rfl
  | snd =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f => rfl
  | op wop =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          simp only [encodeHProg, List.cons_append, List.nil_append,
            parseHProgAux, parseWordOp_encodeWordOp, Option.map_some]
  | comp p q ihp ihq =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          simp only [encodeHProg, List.length_append, List.length_cons, List.length_nil] at h
          have hp : (encodeHProg p).length ≤ f := by omega
          have hq : (encodeHProg q).length ≤ f := by omega
          simp only [encodeHProg, List.append_assoc, List.cons_append, List.nil_append,
            parseHProgAux, ihp (encodeHProg q ++ rest) f hp, ihq rest f hq, Option.map_some]
  | withAux a b iha ihb =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          simp only [encodeHProg, List.length_append, List.length_cons, List.length_nil] at h
          have ha : (encodeHProg a).length ≤ f := by omega
          have hb : (encodeHProg b).length ≤ f := by omega
          simp only [encodeHProg, List.append_assoc, List.cons_append, List.nil_append,
            parseHProgAux, iha (encodeHProg b ++ rest) f ha, ihb rest f hb, Option.map_some]
  | pair p q ihp ihq =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          simp only [encodeHProg, List.length_append, List.length_cons, List.length_nil] at h
          have hp : (encodeHProg p).length ≤ f := by omega
          have hq : (encodeHProg q).length ≤ f := by omega
          simp only [encodeHProg, List.append_assoc, List.cons_append, List.nil_append,
            parseHProgAux, ihp (encodeHProg q ++ rest) f hp, ihq rest f hq, Option.map_some]
  | cond c t f ihc iht ihf =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ fl =>
          simp only [encodeHProg, List.length_append, List.length_cons, List.length_nil] at h
          have hc : (encodeHProg c).length ≤ fl := by omega
          have ht : (encodeHProg t).length ≤ fl := by omega
          have hf : (encodeHProg f).length ≤ fl := by omega
          simp only [encodeHProg, List.append_assoc, List.cons_append, List.nil_append,
            parseHProgAux, ihc (encodeHProg t ++ (encodeHProg f ++ rest)) fl hc,
            iht (encodeHProg f ++ rest) fl ht, ihf rest fl hf, Option.map_some]
  | iter n i s ihn ihi ihs =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ fl =>
          simp only [encodeHProg, List.length_append, List.length_cons, List.length_nil] at h
          have hn : (encodeHProg n).length ≤ fl := by omega
          have hi : (encodeHProg i).length ≤ fl := by omega
          have hs : (encodeHProg s).length ≤ fl := by omega
          simp only [encodeHProg, List.append_assoc, List.cons_append, List.nil_append,
            parseHProgAux, ihn (encodeHProg i ++ (encodeHProg s ++ rest)) fl hn,
            ihi (encodeHProg s ++ rest) fl hi, ihs rest fl hs, Option.map_some]
  | simUniv =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f => rfl
  | partrec c =>
      intro rest fuel h
      cases fuel with
      | zero => simp [encodeHProg] at h
      | succ f =>
          have hdec : Nat.Partrec.Code.ofNatCode c.encodeCode = c := by
            have h1 := Denumerable.ofNat_encode c
            rw [Nat.Partrec.Code.ofNatCode_eq, Nat.Partrec.Code.encodeCode_eq] at h1
            exact h1
          simp only [encodeHProg, List.cons_append, List.nil_append,
            parseHProgAux, decodeDelim_encodeDelim, Option.map_some, wordToNat_natToWord, hdec]

/-- Exact round-trip decoding for every `HProg`: `decodeHProg (encodeHProg P) = some P`. -/
@[simp] theorem decodeHProg_encodeHProg (P : HProg) :
    decodeHProg (encodeHProg P) = some P := by
  unfold decodeHProg
  have h := parseHProgAux_encodeHProg P [] (encodeHProg P).length (Nat.le_refl _)
  rw [List.append_nil] at h
  rw [h]

/-- Execute a step-budgeted loop body `remaining` times, passing `(natToWord idx, acc)`
at each iteration and threading the remaining step budget `rem`. -/
def iterLoop (stepFn : ℕ → Word → Option (Word × ℕ)) :
    ℕ → ℕ → ℕ → Word → Option (Word × ℕ)
  | 0, _, rem, acc => some (acc, rem)
  | remaining + 1, idx, rem, acc =>
      match stepFn rem (pairWords (natToWord idx) acc) with
      | none => none
      | some (acc', rem') => iterLoop stepFn remaining (idx + 1) rem' acc'

/-- Find the smallest step bound `k ≤ bound` at which `Nat.Partrec.Code.evaln k c n` halts. -/
def firstEvaln (c : Nat.Partrec.Code) (n : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | k + 1 =>
      match firstEvaln c n k with
      | some res => some res
      | none => (Nat.Partrec.Code.evaln (k + 1) c n).map (·, k + 1)

/-- Once `firstEvaln c n bound` succeeds, increasing `bound` preserves the exact result and step. -/
theorem firstEvaln_mono {c : Nat.Partrec.Code} {n b₁ b₂ y k : ℕ}
    (hle : b₁ ≤ b₂) (h : firstEvaln c n b₁ = some (y, k)) :
    firstEvaln c n b₂ = some (y, k) := by
  induction b₂ with
  | zero =>
      have : b₁ = 0 := by omega
      subst this; exact h
  | succ b ih =>
      by_cases heq : b₁ = b + 1
      · subst heq; exact h
      · have hlt : b₁ ≤ b := by omega
        simp only [firstEvaln, ih hlt]

/-- Any result `(y, k)` of `firstEvaln c n bound` satisfies `k ≤ bound` and `evaln k c n = some y`. -/
theorem firstEvaln_spec {c : Nat.Partrec.Code} {n bound y k : ℕ}
    (h : firstEvaln c n bound = some (y, k)) :
    k ≤ bound ∧ Nat.Partrec.Code.evaln k c n = some y := by
  induction bound with
  | zero => simp [firstEvaln] at h
  | succ b ih =>
      simp only [firstEvaln] at h
      cases hprev : firstEvaln c n b with
      | some res =>
          rw [hprev] at h
          cases h
          obtain ⟨hk, he⟩ := ih hprev
          exact ⟨by omega, he⟩
      | none =>
          rw [hprev] at h
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨y', hy', heq⟩
          cases heq
          exact ⟨Nat.le_refl _, hy'⟩

/-- If `Nat.Partrec.Code.evaln k c n = some y`, then `firstEvaln c n k` halts with `(y, k')`
for some `k' ≤ k`. -/
theorem firstEvaln_of_evaln {c : Nat.Partrec.Code} {n k y : ℕ}
    (h : Nat.Partrec.Code.evaln k c n = some y) :
    ∃ k' ≤ k, firstEvaln c n k = some (y, k') := by
  cases k with
  | zero => simp [Nat.Partrec.Code.evaln] at h
  | succ b =>
      simp only [firstEvaln]
      cases hprev : firstEvaln c n b with
      | some res =>
          obtain ⟨y', k'⟩ := res
          obtain ⟨hk', he'⟩ := firstEvaln_spec hprev
          have heq : y' = y := by
            have h1 := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr he')
            have h2 := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr h)
            exact Part.mem_unique h1 h2
          subst heq
          exact ⟨k', by omega, rfl⟩
      | none =>
          rw [h]
          exact ⟨b + 1, Nat.le_refl _, rfl⟩

mutual
/-- Purely structurally recursive step-counted evaluator for `HProg`, returning `(output, remBudget)`
where `remBudget < budget` whenever it halts. -/
def runAux : ℕ → ℕ → HProg → Word → Word → Option (Word × ℕ)
  | 0, _, _, _, _ => none
  | _, 0, _, _, _ => none
  | g + 1, b + 1, P, inp, aux =>
      match P with
      | .copy =>
          if inp.length ≤ b then some (inp, b - inp.length) else none
      | .readAux =>
          if aux.length ≤ b then some (aux, b - aux.length) else none
      | .const w =>
          if w.length ≤ b then some (w, b - w.length) else none
      | .fst =>
          match unpairWords inp with
          | some (a, _) => if inp.length ≤ b then some (a, b - inp.length) else none
          | none => none
      | .snd =>
          match unpairWords inp with
          | some (_, s) => if inp.length ≤ b then some (s, b - inp.length) else none
          | none => none
      | .op wop =>
          match evalWordOp wop inp with
          | some out =>
              if inp.length + out.length ≤ b then some (out, b - (inp.length + out.length)) else none
          | none => none
      | .comp p q =>
          match runAux g b p inp aux with
          | none => none
          | some (y, r1) => runAux g r1 q y aux
      | .withAux a bProg =>
          match runAux g b a inp aux with
          | none => none
          | some (aux', r1) => runAux g r1 bProg inp aux'
      | .pair p q =>
          match runAux g b p inp aux with
          | none => none
          | some (a, r1) =>
              match runAux g r1 q inp aux with
              | none => none
              | some (bW, r2) =>
                  if a.length + 2 ≤ r2 then some (pairWords a bW, r2 - (a.length + 2)) else none
      | .cond c t f =>
          match runAux g b c inp aux with
          | none => none
          | some (flag, r1) =>
              if flag.isEmpty then runAux g r1 f inp aux else runAux g r1 t inp aux
      | .iter count init step =>
          match runAux g b count inp aux with
          | none => none
          | some (nW, r1) =>
              match runAux g r1 init inp aux with
              | none => none
              | some (acc0, r2) =>
                  iterLoop (fun rem pairW => runAux g rem step pairW aux)
                    (wordToNat nW) 0 r2 acc0
      | .simUniv =>
          match unpairWords inp with
          | some (prog, rest) =>
              match unpairWords rest with
              | some (arg, capW) =>
                  let cap := wordToNat capW
                  if cap + inp.length ≤ b then
                    let res := evalUAux g cap prog arg
                    some (encodeOptWord res, b - (cap + inp.length))
                  else none
              | none => none
          | none => none
      | .partrec c =>
          match firstEvaln c (wordToNat inp) b with
          | none => none
          | some (y, k) =>
              let out := natToWord y
              if k + out.length ≤ b then some (out, b - (k + out.length)) else none

/-- Purely structurally recursive clocked universal machine `U` over binary seeds `seed`,
auxiliary input `aux`, and step budget `budget`.

Modes dispatched by prefix of `seed`:
- `[]`: outputs `0^|aux|` in `|aux| + 1` steps (`[]` when `aux = []`).
- `false :: y`: when `aux ≠ []` and `|y| < |aux|`, outputs `padOne |aux| y`; otherwise literal `y`.
- `true :: false :: rest`: outputs `0^(wordToNat rest + 3)` in `wordToNat rest + 4` steps.
- `true :: true :: false :: rest`: decodes `pairWords pat count` and outputs `pat^count`.
- `true :: true :: true :: rest`: decodes `pairWords codeBits argBits`, parses `M : HProg`,
  charges `|codeBits| + 4` parse steps plus `|codeBits| + 1` steps per simulated step of `M`,
  and executes `M` on `(argBits, aux)`. -/
def evalUAux : ℕ → ℕ → Word → Word → Option Word
  | 0, _, _, _ => none
  | _, 0, _, _ => none
  | g + 1, b + 1, seed, aux =>
      match seed with
      | [] =>
          if aux.length ≤ b then some (List.replicate aux.length false) else none
      | false :: y =>
          if !aux.isEmpty && y.length < aux.length then
            if aux.length ≤ b then some (padOne aux.length y) else none
          else
            if y.length ≤ b then some y else none
      | true :: false :: rest =>
          let m := wordToNat rest + 3
          if m ≤ b then some (List.replicate m false) else none
      | true :: true :: false :: rest =>
          match decodeDelim rest with
          | some (pat, countW) =>
              let out := (List.replicate (wordToNat countW) pat).flatten
              if out.length + rest.length ≤ b then some out else none
          | none => none
      | true :: true :: true :: rest =>
          match decodeDelim rest with
          | some (codeBits, argBits) =>
              match decodeHProg codeBits with
              | some M =>
                  if codeBits.length + 3 ≤ b then
                    let subBudget := (b - (codeBits.length + 3)) / (codeBits.length + 1)
                    (runAux g subBudget M argBits aux).map Prod.fst
                  else none
              | none => none
          | none => none
      | _ => none
end

/-- Concrete step-counted execution of `P : HProg` with step budget `t`, input `inp`, and `aux`. -/
def runHProg (t : ℕ) (P : HProg) (inp aux : Word) : Option (Word × ℕ) :=
  runAux t t P inp aux

/-- Concrete universal machine `evalU t seed aux`: runs binary seed `seed` on auxiliary input `aux`
for at most `t` steps. -/
def evalU (t : ℕ) (seed aux : Word) : Option Word :=
  evalUAux t t seed aux

/-- Remaining budget invariant for `iterLoop`. -/
private theorem iterLoop_rem_le {stepFn : ℕ → Word → Option (Word × ℕ)}
    (hstep : ∀ rem w out rem', stepFn rem w = some (out, rem') → rem' ≤ rem) :
    ∀ {k idx rem acc out rem'},
      iterLoop stepFn k idx rem acc = some (out, rem') → rem' ≤ rem
  | 0, _, _, _, _, _, h => by
      simp only [iterLoop, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ Nat.le_refl _
  | k + 1, idx, rem, acc, out, rem', h => by
      simp only [iterLoop] at h
      cases hs : stepFn rem (pairWords (natToWord idx) acc) with
      | none => rw [hs] at h; cases h
      | some res =>
          rw [hs] at h
          exact Nat.le_trans (iterLoop_rem_le hstep h) (hstep _ _ _ _ hs)

/-- Output-length bound for `iterLoop`: if `init` already satisfies `|acc| ≤ budget - rem`
and each step satisfies `|out| ≤ rem - rem'`, then `iterLoop` preserves `|out| ≤ budget - rem'`. -/
private theorem iterLoop_output_le {stepFn : ℕ → Word → Option (Word × ℕ)}
    (hstep : ∀ rem w out rem', stepFn rem w = some (out, rem') →
      rem' ≤ rem ∧ out.length ≤ rem - rem') :
    ∀ {k idx total rem acc out rem'},
      rem ≤ total → acc.length ≤ total - rem →
      iterLoop stepFn k idx rem acc = some (out, rem') →
      rem' ≤ total ∧ out.length ≤ total - rem'
  | 0, _, _, _, _, _, _, hle, hacc, h => by
      simp only [iterLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hle, hacc⟩
  | k + 1, idx, total, rem, acc, out, rem', hle, _, h => by
      simp only [iterLoop] at h
      cases hs : stepFn rem (pairWords (natToWord idx) acc) with
      | none => rw [hs] at h; cases h
      | some res =>
          rw [hs] at h
          obtain ⟨hr, ho⟩ := hstep _ _ _ _ hs
          exact iterLoop_output_le hstep (Nat.le_trans hr hle) (by omega) h

/-- Congruence for `iterLoop` on equal step functions over budgets `≤ cap`. -/
private theorem iterLoop_congr {f₁ f₂ : ℕ → Word → Option (Word × ℕ)} {cap : ℕ}
    (hf1 : ∀ rem w out rem', rem ≤ cap → f₁ rem w = some (out, rem') → rem' ≤ rem)
    (heq : ∀ rem w, rem ≤ cap → f₁ rem w = f₂ rem w) :
    ∀ {k idx rem acc}, rem ≤ cap →
      iterLoop f₁ k idx rem acc = iterLoop f₂ k idx rem acc
  | 0, _, _, _, _ => rfl
  | k + 1, idx, rem, acc, hle => by
      simp only [iterLoop]
      rw [← heq rem _ hle]
      cases h1 : f₁ rem (pairWords (natToWord idx) acc) with
      | none => rfl
      | some res =>
          exact iterLoop_congr hf1 heq (Nat.le_trans (hf1 _ _ _ _ hle h1) hle)

/-- Shift-invariance for `iterLoop`. -/
private theorem iterLoop_shift {f₁ f₂ : ℕ → Word → Option (Word × ℕ)} {d : ℕ}
    (hshift : ∀ rem w out rem', f₁ rem w = some (out, rem') → f₂ (rem + d) w = some (out, rem' + d)) :
    ∀ {k idx rem acc out rem'},
      iterLoop f₁ k idx rem acc = some (out, rem') →
      iterLoop f₂ k idx (rem + d) acc = some (out, rem' + d)
  | 0, _, _, _, _, _, h => by
      simp only [iterLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | k + 1, idx, rem, acc, out, rem', h => by
      simp only [iterLoop] at h ⊢
      cases hs : f₁ rem (pairWords (natToWord idx) acc) with
      | none => rw [hs] at h; cases h
      | some res =>
          rw [hs] at h
          rw [hshift _ _ _ _ hs]
          exact iterLoop_shift hshift h

/-- Every halting `runAux` strictly consumes at least one step and writes at most `budget - rem`
output bits; simultaneously, every halting `evalUAux` outputs a word strictly shorter than `budget`. -/
theorem runAux_and_evalUAux_bounds : ∀ g : ℕ,
    (∀ budget P inp aux out rem,
      runAux g budget P inp aux = some (out, rem) →
      rem < budget ∧ out.length ≤ budget - rem) ∧
    (∀ budget seed aux out,
      evalUAux g budget seed aux = some out →
      out.length < budget) := by
  intro g
  induction g with
  | zero =>
      constructor <;> intro budget <;> simp [runAux, evalUAux]
  | succ g ih =>
      obtain ⟨ihR, ihU⟩ := ih
      have ihR_le : ∀ rem P inp aux out rem',
          runAux g rem P inp aux = some (out, rem') → rem' ≤ rem :=
        fun _ _ _ _ _ _ h => Nat.le_of_lt (ihR _ _ _ _ _ _ h).1
      constructor
      · intro budget P inp aux out rem h
        cases budget with
        | zero => simp [runAux] at h
        | succ b =>
            cases P with
            | copy =>
                simp only [runAux] at h
                split at h
                · cases h; omega
                · cases h
            | readAux =>
                simp only [runAux] at h
                split at h
                · cases h; omega
                · cases h
            | const w =>
                simp only [runAux] at h
                split at h
                · cases h; omega
                · cases h
            | fst =>
                simp only [runAux] at h
                cases hu : unpairWords inp with
                | none => rw [hu] at h; cases h
                | some p =>
                    obtain ⟨a, s⟩ := p
                    simp only [hu] at h
                    split at h
                    · cases h
                      have hl := decodeDelim_fst_length_le hu
                      omega
                    · cases h
            | snd =>
                simp only [runAux] at h
                cases hu : unpairWords inp with
                | none => rw [hu] at h; cases h
                | some p =>
                    obtain ⟨a, s⟩ := p
                    simp only [hu] at h
                    split at h
                    · cases h
                      have hl := decodeDelim_fst_length_le hu
                      omega
                    · cases h
            | op wop =>
                simp only [runAux] at h
                cases ho : evalWordOp wop inp with
                | none => rw [ho] at h; cases h
                | some o =>
                    simp only [ho] at h
                    split at h
                    · cases h; omega
                    · cases h
            | comp p q =>
                simp only [runAux] at h
                cases hp : runAux g b p inp aux with
                | none => rw [hp] at h; cases h
                | some r1 =>
                    obtain ⟨y, r1'⟩ := r1
                    simp only [hp] at h
                    obtain ⟨hr1, _⟩ := ihR _ _ _ _ _ _ hp
                    obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ h
                    omega
            | withAux a bProg =>
                simp only [runAux] at h
                cases ha : runAux g b a inp aux with
                | none => rw [ha] at h; cases h
                | some r1 =>
                    obtain ⟨a', r1'⟩ := r1
                    simp only [ha] at h
                    obtain ⟨hr1, _⟩ := ihR _ _ _ _ _ _ ha
                    obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ h
                    omega
            | pair p q =>
                simp only [runAux] at h
                cases hp : runAux g b p inp aux with
                | none => rw [hp] at h; cases h
                | some r1 =>
                    obtain ⟨a, r1'⟩ := r1
                    simp only [hp] at h
                    cases hq : runAux g r1' q inp aux with
                    | none => rw [hq] at h; cases h
                    | some r2 =>
                        obtain ⟨bW, r2'⟩ := r2
                        simp only [hq] at h
                        split at h
                        · cases h
                          obtain ⟨hr1, ho1⟩ := ihR _ _ _ _ _ _ hp
                          obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ hq
                          simp only [pairWords_length]
                          omega
                        · cases h
            | cond c t f =>
                simp only [runAux] at h
                cases hc : runAux g b c inp aux with
                | none => rw [hc] at h; cases h
                | some r1 =>
                    obtain ⟨flag, r1'⟩ := r1
                    simp only [hc] at h
                    obtain ⟨hr1, _⟩ := ihR _ _ _ _ _ _ hc
                    split at h
                    · obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ h
                      omega
                    · obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ h
                      omega
            | iter count init step =>
                simp only [runAux] at h
                cases hc : runAux g b count inp aux with
                | none => rw [hc] at h; cases h
                | some r1 =>
                    obtain ⟨nW, r1'⟩ := r1
                    simp only [hc] at h
                    cases hi : runAux g r1' init inp aux with
                    | none => rw [hi] at h; cases h
                    | some r2 =>
                        obtain ⟨acc0, r2'⟩ := r2
                        simp only [hi] at h
                        obtain ⟨hr1, _⟩ := ihR _ _ _ _ _ _ hc
                        obtain ⟨hr2, ho2⟩ := ihR _ _ _ _ _ _ hi
                        have hstep : ∀ rem w o rem',
                            runAux g rem step w aux = some (o, rem') →
                            rem' ≤ rem ∧ o.length ≤ rem - rem' := fun _ _ _ _ hs =>
                          let ⟨h1, h2⟩ := ihR _ _ _ _ _ _ hs
                          ⟨Nat.le_of_lt h1, h2⟩
                        obtain ⟨hfin, hlen⟩ := iterLoop_output_le hstep
                          (show r2' ≤ b by omega) (by omega) h
                        omega
            | simUniv =>
                simp only [runAux] at h
                cases hu1 : unpairWords inp with
                | none => rw [hu1] at h; cases h
                | some p1 =>
                    obtain ⟨prog, rest⟩ := p1
                    simp only [hu1] at h
                    cases hu2 : unpairWords rest with
                    | none => rw [hu2] at h; cases h
                    | some p2 =>
                        obtain ⟨arg, capW⟩ := p2
                        simp only [hu2] at h
                        split at h
                        · cases h
                          cases hres : evalUAux g (wordToNat capW) prog arg with
                          | none => simp [encodeOptWord]
                          | some w =>
                              have hwl := ihU _ _ _ _ hres
                              simp [encodeOptWord]; omega
                        · cases h
            | partrec c =>
                simp only [runAux] at h
                cases hf : firstEvaln c (wordToNat inp) b with
                | none => rw [hf] at h; cases h
                | some res =>
                    obtain ⟨y, k⟩ := res
                    simp only [hf] at h
                    split at h
                    · cases h; omega
                    · cases h
      · intro budget seed aux out h
        cases budget with
        | zero => simp [evalUAux] at h
        | succ b =>
            cases seed with
            | nil =>
                simp only [evalUAux] at h
                split at h
                · cases h; simp; omega
                · cases h
            | cons b0 rest0 =>
                cases b0 with
                | false =>
                    simp only [evalUAux] at h
                    split at h
                    · rename_i hcond
                      split at h
                      · cases h
                        have hlt : rest0.length < aux.length := by simp at hcond; exact hcond.2
                        rw [padOne_length hlt]; omega
                      · cases h
                    · split at h
                      · cases h; omega
                      · cases h
                | true =>
                    cases rest0 with
                    | nil => simp [evalUAux] at h
                    | cons b1 rest1 =>
                        cases b1 with
                        | false =>
                            simp only [evalUAux] at h
                            split at h
                            · cases h; simp; omega
                            · cases h
                        | true =>
                            cases rest1 with
                            | nil => simp [evalUAux] at h
                            | cons b2 rest2 =>
                                cases b2 with
                                | false =>
                                    simp only [evalUAux] at h
                                    cases hd : decodeDelim rest2 with
                                    | none => rw [hd] at h; cases h
                                    | some p =>
                                        obtain ⟨pat, countW⟩ := p
                                        simp only [hd] at h
                                        split at h
                                        · cases h; omega
                                        · cases h
                                | true =>
                                    simp only [evalUAux] at h
                                    cases hd : decodeDelim rest2 with
                                    | none => rw [hd] at h; cases h
                                    | some p =>
                                        obtain ⟨codeBits, argBits⟩ := p
                                        simp only [hd] at h
                                        cases hp : decodeHProg codeBits with
                                        | none => rw [hp] at h; cases h
                                        | some M =>
                                            simp only [hp] at h
                                            split at h
                                            · simp only [Option.map_eq_some_iff] at h
                                              rcases h with ⟨⟨w, rem⟩, hrun, rfl⟩
                                              obtain ⟨hrem, hlen⟩ := ihR _ _ _ _ _ _ hrun
                                              have hsub : (b - (codeBits.length + 3)) /
                                                  (codeBits.length + 1) ≤ b :=
                                                Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
                                              dsimp only
                                              omega
                                            · cases h

/-- Gas independence: once `budget ≤ gas`, `runAux gas budget` and `evalUAux gas budget`
are completely independent of `gas` and agree with `runHProg budget` and `evalU budget`. -/
theorem runAux_and_evalUAux_gas_indep : ∀ g₁ g₂ : ℕ,
    (∀ budget ≤ g₁, budget ≤ g₂ → ∀ P inp aux,
      runAux g₁ budget P inp aux = runAux g₂ budget P inp aux) ∧
    (∀ budget ≤ g₁, budget ≤ g₂ → ∀ seed aux,
      evalUAux g₁ budget seed aux = evalUAux g₂ budget seed aux) := by
  intro g₁
  induction g₁ with
  | zero =>
      intro g₂
      constructor
      · intro budget hb1 _ P inp aux
        have : budget = 0 := by omega
        subst this
        cases g₂ <;> rfl
      · intro budget hb1 _ seed aux
        have : budget = 0 := by omega
        subst this
        cases g₂ <;> rfl
  | succ g₁ ih =>
      intro g₂
      cases g₂ with
      | zero =>
          constructor
          · intro budget _ hb2 P inp aux
            have : budget = 0 := by omega
            subst this; rfl
          · intro budget _ hb2 seed aux
            have : budget = 0 := by omega
            subst this; rfl
      | succ g₂ =>
          obtain ⟨ihR, ihU⟩ := ih g₂
          have hrem1 : ∀ rem P inp aux out rem',
              runAux g₁ rem P inp aux = some (out, rem') → rem' ≤ rem :=
            fun _ _ _ _ _ _ h => Nat.le_of_lt ((runAux_and_evalUAux_bounds g₁).1 _ _ _ _ _ _ h).1
          constructor
          · intro budget hb1 hb2 P inp aux
            cases budget with
            | zero => rfl
            | succ b =>
                have hb1' : b ≤ g₁ := by omega
                have hb2' : b ≤ g₂ := by omega
                cases P with
                | copy | readAux | const _ | fst | snd | op _ | partrec _ => rfl
                | comp p q =>
                    simp only [runAux]
                    rw [ihR b hb1' hb2' p inp aux]
                    cases h1 : runAux g₂ b p inp aux with
                    | none => rfl
                    | some r1 =>
                        have hr1 : r1.2 ≤ b :=
                          Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h1).1
                        exact ihR r1.2 (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') q r1.1 aux
                | withAux a bProg =>
                    simp only [runAux]
                    rw [ihR b hb1' hb2' a inp aux]
                    cases h1 : runAux g₂ b a inp aux with
                    | none => rfl
                    | some r1 =>
                        have hr1 : r1.2 ≤ b :=
                          Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h1).1
                        exact ihR r1.2 (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') bProg inp r1.1
                | pair p q =>
                    simp only [runAux]
                    rw [ihR b hb1' hb2' p inp aux]
                    cases h1 : runAux g₂ b p inp aux with
                    | none => rfl
                    | some r1 =>
                        obtain ⟨a, r1'⟩ := r1
                        dsimp only
                        have hr1 : r1' ≤ b :=
                          Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h1).1
                        rw [ihR r1' (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') q inp aux]
                | cond c t f =>
                    simp only [runAux]
                    rw [ihR b hb1' hb2' c inp aux]
                    cases h1 : runAux g₂ b c inp aux with
                    | none => rfl
                    | some r1 =>
                        obtain ⟨flag, r1'⟩ := r1
                        dsimp only
                        have hr1 : r1' ≤ b :=
                          Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h1).1
                        split
                        · exact ihR r1' (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') f inp aux
                        · exact ihR r1' (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') t inp aux
                | iter count init step =>
                    simp only [runAux]
                    rw [ihR b hb1' hb2' count inp aux]
                    cases h1 : runAux g₂ b count inp aux with
                    | none => rfl
                    | some r1 =>
                        obtain ⟨nW, r1'⟩ := r1
                        dsimp only
                        have hr1 : r1' ≤ b :=
                          Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h1).1
                        rw [ihR r1' (Nat.le_trans hr1 hb1') (Nat.le_trans hr1 hb2') init inp aux]
                        cases h2 : runAux g₂ r1' init inp aux with
                        | none => rfl
                        | some r2 =>
                            obtain ⟨acc0, r2'⟩ := r2
                            dsimp only
                            have hr2 : r2' ≤ b :=
                              Nat.le_trans
                                (Nat.le_of_lt ((runAux_and_evalUAux_bounds g₂).1 _ _ _ _ _ _ h2).1)
                                hr1
                            exact iterLoop_congr
                              (cap := b)
                              (fun rem w o rem' _ hs => hrem1 rem step w aux o rem' hs)
                              (fun rem w hrem =>
                                ihR rem (Nat.le_trans hrem hb1') (Nat.le_trans hrem hb2') step w aux)
                              hr2
                | simUniv =>
                    simp only [runAux]
                    cases hu1 : unpairWords inp with
                    | none => rfl
                    | some p1 =>
                        obtain ⟨prog, rest⟩ := p1
                        dsimp only
                        cases hu2 : unpairWords rest with
                        | none => rfl
                        | some p2 =>
                            obtain ⟨arg, capW⟩ := p2
                            dsimp only
                            split
                            · rename_i hle
                              have hcap1 : wordToNat capW ≤ g₁ := by omega
                              have hcap2 : wordToNat capW ≤ g₂ := by omega
                              rw [ihU (wordToNat capW) hcap1 hcap2 prog arg]
                            · rfl
          · intro budget hb1 hb2 seed aux
            cases budget with
            | zero => rfl
            | succ b =>
                have hb1' : b ≤ g₁ := by omega
                have hb2' : b ≤ g₂ := by omega
                cases seed with
                | nil => rfl
                | cons b0 rest0 =>
                    cases b0 with
                    | false => rfl
                    | true =>
                        cases rest0 with
                        | nil => rfl
                        | cons b1 rest1 =>
                            cases b1 with
                            | false => rfl
                            | true =>
                                cases rest1 with
                                | nil => rfl
                                | cons b2 rest2 =>
                                    cases b2 with
                                    | false => rfl
                                    | true =>
                                        simp only [evalUAux]
                                        cases hd : decodeDelim rest2 with
                                        | none => rfl
                                        | some p =>
                                            obtain ⟨codeBits, argBits⟩ := p
                                            dsimp only
                                            cases hp : decodeHProg codeBits with
                                            | none => rfl
                                            | some M =>
                                                dsimp only
                                                split
                                                · have hsub : (b - (codeBits.length + 3)) /
                                                      (codeBits.length + 1) ≤ b :=
                                                    Nat.le_trans (Nat.div_le_self _ _)
                                                      (Nat.sub_le _ _)
                                                  rw [ihR _ (Nat.le_trans hsub hb1')
                                                    (Nat.le_trans hsub hb2') M argBits aux]
                                                · rfl

/-- `runAux g budget` equals `runHProg budget` whenever `budget ≤ g`. -/
theorem runAux_eq_runHProg {g budget : ℕ} (h : budget ≤ g) (P : HProg) (inp aux : Word) :
    runAux g budget P inp aux = runHProg budget P inp aux :=
  (runAux_and_evalUAux_gas_indep g budget).1 budget h (Nat.le_refl _) P inp aux

/-- `evalUAux g budget` equals `evalU budget` whenever `budget ≤ g`. -/
theorem evalUAux_eq_evalU {g budget : ℕ} (h : budget ≤ g) (seed aux : Word) :
    evalUAux g budget seed aux = evalU budget seed aux :=
  (runAux_and_evalUAux_gas_indep g budget).2 budget h (Nat.le_refl _) seed aux

/-- Output-length bound for `runHProg`: `out.length ≤ t - rem` and `rem < t`. -/
theorem runHProg_bounds {t : ℕ} {P : HProg} {inp aux out : Word} {rem : ℕ}
    (h : runHProg t P inp aux = some (out, rem)) :
    rem < t ∧ out.length ≤ t - rem :=
  (runAux_and_evalUAux_bounds t).1 t P inp aux out rem h

/-- Output-length bound for `runHProg`: `out.length ≤ t`. -/
theorem runHProg_output_length_le_steps {t : ℕ} {P : HProg} {inp aux out : Word} {rem : ℕ}
    (h : runHProg t P inp aux = some (out, rem)) : out.length ≤ t :=
  Nat.le_trans (runHProg_bounds h).2 (Nat.sub_le _ _)

/-- Output-length bound for `evalU`: every halting run outputs a word strictly shorter than `t`. -/
theorem evalU_output_length_lt {t : ℕ} {seed aux out : Word}
    (h : evalU t seed aux = some out) : out.length < t :=
  (runAux_and_evalUAux_bounds t).2 t seed aux out h

/-- Exact budget-shift invariance for `runHProg` and monotonicity for `evalU`. -/
theorem runHProg_shift_and_evalU_mono : ∀ t : ℕ,
    (∀ P inp aux out rem d,
      runHProg t P inp aux = some (out, rem) →
      runHProg (t + d) P inp aux = some (out, rem + d)) ∧
    (∀ seed aux out d,
      evalU t seed aux = some out →
      evalU (t + d) seed aux = some out) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
      constructor
      · intro P inp aux out rem d h
        cases t with
        | zero => simp [runHProg, runAux] at h
        | succ b =>
            have h' : runAux (b + 1) (b + 1) P inp aux = some (out, rem) := h
            have hadd : b + 1 + d = b + d + 1 := by omega
            rw [hadd]
            change runAux (b + d + 1) (b + d + 1) P inp aux = some (out, rem + d)
            cases P with
            | copy =>
                simp only [runAux] at h' ⊢
                split at h'
                · cases h'; split
                  · congr 2; omega
                  · omega
                · cases h'
            | readAux =>
                simp only [runAux] at h' ⊢
                split at h'
                · cases h'; split
                  · congr 2; omega
                  · omega
                · cases h'
            | const w =>
                simp only [runAux] at h' ⊢
                split at h'
                · cases h'; split
                  · congr 2; omega
                  · omega
                · cases h'
            | fst =>
                simp only [runAux] at h' ⊢
                cases hu : unpairWords inp with
                | none => rw [hu] at h'; cases h'
                | some p =>
                    obtain ⟨a, s⟩ := p
                    simp only [hu] at h' ⊢
                    split at h'
                    · cases h'; split
                      · congr 2; omega
                      · omega
                    · cases h'
            | snd =>
                simp only [runAux] at h' ⊢
                cases hu : unpairWords inp with
                | none => rw [hu] at h'; cases h'
                | some p =>
                    obtain ⟨a, s⟩ := p
                    simp only [hu] at h' ⊢
                    split at h'
                    · cases h'; split
                      · congr 2; omega
                      · omega
                    · cases h'
            | op wop =>
                simp only [runAux] at h' ⊢
                cases ho : evalWordOp wop inp with
                | none => rw [ho] at h'; cases h'
                | some o =>
                    simp only [ho] at h' ⊢
                    split at h'
                    · cases h'; split
                      · congr 2; omega
                      · omega
                    · cases h'
            | comp p q =>
                simp only [runAux] at h' ⊢
                rw [runAux_eq_runHProg (Nat.le_refl b)] at h'
                rw [runAux_eq_runHProg (Nat.le_refl (b + d))]
                cases hp : runHProg b p inp aux with
                | none => rw [hp] at h'; cases h'
                | some r1 =>
                    obtain ⟨y, r1'⟩ := r1
                    simp only [hp] at h'
                    have hr1 : r1' < b := (runHProg_bounds hp).1
                    rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                    have hp' := (ih b (by omega)).1 p inp aux y r1' d hp
                    simp only [hp']
                    rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                    exact (ih r1' (by omega)).1 q y aux out rem d h'
            | withAux a bProg =>
                simp only [runAux] at h' ⊢
                rw [runAux_eq_runHProg (Nat.le_refl b)] at h'
                rw [runAux_eq_runHProg (Nat.le_refl (b + d))]
                cases ha : runHProg b a inp aux with
                | none => rw [ha] at h'; cases h'
                | some r1 =>
                    obtain ⟨a', r1'⟩ := r1
                    simp only [ha] at h'
                    have hr1 : r1' < b := (runHProg_bounds ha).1
                    rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                    have ha' := (ih b (by omega)).1 a inp aux a' r1' d ha
                    simp only [ha']
                    rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                    exact (ih r1' (by omega)).1 bProg inp a' out rem d h'
            | pair p q =>
                simp only [runAux] at h' ⊢
                rw [runAux_eq_runHProg (Nat.le_refl b)] at h'
                rw [runAux_eq_runHProg (Nat.le_refl (b + d))]
                cases hp : runHProg b p inp aux with
                | none => rw [hp] at h'; cases h'
                | some r1 =>
                    obtain ⟨a, r1'⟩ := r1
                    simp only [hp] at h'
                    have hr1 : r1' < b := (runHProg_bounds hp).1
                    rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                    cases hq : runHProg r1' q inp aux with
                    | none => rw [hq] at h'; cases h'
                    | some r2 =>
                        obtain ⟨bW, r2'⟩ := r2
                        simp only [hq] at h'
                        have hp' := (ih b (by omega)).1 p inp aux a r1' d hp
                        have hq' := (ih r1' (by omega)).1 q inp aux bW r2' d hq
                        simp only [hp']
                        rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                        simp only [hq']
                        split at h'
                        · cases h'; split
                          · congr 2; omega
                          · omega
                        · cases h'
            | cond c tProg fProg =>
                simp only [runAux] at h' ⊢
                rw [runAux_eq_runHProg (Nat.le_refl b)] at h'
                rw [runAux_eq_runHProg (Nat.le_refl (b + d))]
                cases hc : runHProg b c inp aux with
                | none => rw [hc] at h'; cases h'
                | some r1 =>
                    obtain ⟨flag, r1'⟩ := r1
                    simp only [hc] at h'
                    have hr1 : r1' < b := (runHProg_bounds hc).1
                    have hc' := (ih b (by omega)).1 c inp aux flag r1' d hc
                    simp only [hc']
                    split at h'
                    · rename_i hfl
                      simp only [hfl, ↓reduceIte]
                      rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                      rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                      exact (ih r1' (by omega)).1 fProg inp aux out rem d h'
                    · rename_i hfl
                      split
                      · exact absurd ‹_› hfl
                      · rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                        rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                        exact (ih r1' (by omega)).1 tProg inp aux out rem d h'
            | iter count init step =>
                simp only [runAux] at h' ⊢
                rw [runAux_eq_runHProg (Nat.le_refl b)] at h'
                rw [runAux_eq_runHProg (Nat.le_refl (b + d))]
                cases hc : runHProg b count inp aux with
                | none => rw [hc] at h'; cases h'
                | some r1 =>
                    obtain ⟨nW, r1'⟩ := r1
                    simp only [hc] at h'
                    have hr1 : r1' < b := (runHProg_bounds hc).1
                    rw [runAux_eq_runHProg (Nat.le_of_lt hr1)] at h'
                    cases hi : runHProg r1' init inp aux with
                    | none => rw [hi] at h'; cases h'
                    | some r2 =>
                        obtain ⟨acc0, r2'⟩ := r2
                        simp only [hi] at h'
                        have hr2 : r2' < r1' := (runHProg_bounds hi).1
                        have hc' := (ih b (by omega)).1 count inp aux nW r1' d hc
                        have hi' := (ih r1' (by omega)).1 init inp aux acc0 r2' d hi
                        simp only [hc']
                        rw [runAux_eq_runHProg (show r1' + d ≤ b + d by omega)]
                        simp only [hi']
                        have hloop1 :
                            iterLoop (fun rem pairW => runAux b rem step pairW aux)
                              (wordToNat nW) 0 r2' acc0 =
                            iterLoop (fun rem pairW => runHProg rem step pairW aux)
                              (wordToNat nW) 0 r2' acc0 :=
                          iterLoop_congr (cap := b)
                            (fun rem w o rem' _ hs =>
                              Nat.le_of_lt ((runAux_and_evalUAux_bounds b).1 _ _ _ _ _ _ hs).1)
                            (fun rem w hrem => runAux_eq_runHProg hrem step w aux)
                            (by omega)
                        have hloop2 :
                            iterLoop (fun rem pairW => runAux (b + d) rem step pairW aux)
                              (wordToNat nW) 0 (r2' + d) acc0 =
                            iterLoop (fun rem pairW => runHProg rem step pairW aux)
                              (wordToNat nW) 0 (r2' + d) acc0 :=
                          iterLoop_congr (cap := b + d)
                            (fun rem w o rem' _ hs =>
                              Nat.le_of_lt ((runAux_and_evalUAux_bounds (b + d)).1 _ _ _ _ _ _ hs).1)
                            (fun rem w hrem => runAux_eq_runHProg hrem step w aux)
                            (by omega)
                        rw [hloop1] at h'
                        rw [hloop2]
                        have hshift : ∀ rem w o rem', rem ≤ b →
                            runHProg rem step w aux = some (o, rem') →
                            runHProg (rem + d) step w aux = some (o, rem' + d) :=
                          fun rem w o rem' hle hs => (ih rem (by omega)).1 step w aux o rem' d hs
                        have hloopShift : ∀ k idx rem0 acc0', rem0 ≤ b →
                            iterLoop (fun rem pairW => runHProg rem step pairW aux)
                              k idx rem0 acc0' = some (out, rem) →
                            iterLoop (fun rem pairW => runHProg rem step pairW aux)
                              k idx (rem0 + d) acc0' = some (out, rem + d) := by
                          intro k
                          induction k with
                          | zero =>
                              intro idx rem0 acc0' _ h0
                              simp only [iterLoop, Option.some.injEq, Prod.mk.injEq] at h0 ⊢
                              rcases h0 with ⟨rfl, rfl⟩
                              exact ⟨rfl, rfl⟩
                          | succ k ihk =>
                              intro idx rem0 acc0' hle h0
                              simp only [iterLoop] at h0 ⊢
                              cases hs : runHProg rem0 step (pairWords (natToWord idx) acc0') aux with
                              | none => rw [hs] at h0; cases h0
                              | some r3 =>
                                  obtain ⟨o3, rem3⟩ := r3
                                  simp only [hs] at h0
                                  rw [hshift _ _ _ _ hle hs]
                                  dsimp only
                                  exact ihk (idx + 1) rem3 o3
                                    (Nat.le_trans (Nat.le_of_lt (runHProg_bounds hs).1) hle) h0
                        exact hloopShift (wordToNat nW) 0 r2' acc0 (by omega) h'
            | simUniv =>
                simp only [runAux] at h' ⊢
                cases hu1 : unpairWords inp with
                | none => rw [hu1] at h'; cases h'
                | some p1 =>
                    obtain ⟨prog, rest⟩ := p1
                    simp only [hu1] at h' ⊢
                    cases hu2 : unpairWords rest with
                    | none => rw [hu2] at h'; cases h'
                    | some p2 =>
                        obtain ⟨arg, capW⟩ := p2
                        simp only [hu2] at h' ⊢
                        split at h'
                        · rename_i hle
                          have hle' : wordToNat capW + inp.length ≤ b + d := by omega
                          simp only [hle', ↓reduceIte]
                          rw [evalUAux_eq_evalU (by omega)] at h'
                          rw [evalUAux_eq_evalU (by omega)]
                          cases h'
                          congr 2; omega
                        · cases h'
            | partrec c =>
                simp only [runAux] at h' ⊢
                cases hf : firstEvaln c (wordToNat inp) b with
                | none => rw [hf] at h'; cases h'
                | some res =>
                    obtain ⟨y, k⟩ := res
                    simp only [hf] at h'
                    rw [firstEvaln_mono (Nat.le_add_right b d) hf]
                    dsimp only
                    split at h'
                    · cases h'; split
                      · congr 2; omega
                      · omega
                    · cases h'
      · intro seed aux out d h
        cases t with
        | zero => simp [evalU, evalUAux] at h
        | succ b =>
            have h' : evalUAux (b + 1) (b + 1) seed aux = some out := h
            have hadd : b + 1 + d = b + d + 1 := by omega
            rw [hadd]
            change evalUAux (b + d + 1) (b + d + 1) seed aux = some out
            cases seed with
            | nil =>
                simp only [evalUAux] at h' ⊢
                split at h'
                · cases h'; split
                  · rfl
                  · omega
                · cases h'
            | cons b0 rest0 =>
                cases b0 with
                | false =>
                    simp only [evalUAux] at h' ⊢
                    split at h'
                    · rename_i hcond
                      split
                      · split at h'
                        · cases h'; split
                          · rfl
                          · omega
                        · cases h'
                      · exact absurd hcond ‹_›
                    · rename_i hcond
                      split
                      · exact absurd ‹_› hcond
                      · split at h'
                        · cases h'; split
                          · rfl
                          · omega
                        · cases h'
                | true =>
                    cases rest0 with
                    | nil => simp [evalUAux] at h'
                    | cons b1 rest1 =>
                        cases b1 with
                        | false =>
                            simp only [evalUAux] at h' ⊢
                            split at h'
                            · cases h'; split
                              · rfl
                              · omega
                            · cases h'
                        | true =>
                            cases rest1 with
                            | nil => simp [evalUAux] at h'
                            | cons b2 rest2 =>
                                cases b2 with
                                | false =>
                                    simp only [evalUAux] at h' ⊢
                                    cases hd : decodeDelim rest2 with
                                    | none => rw [hd] at h'; cases h'
                                    | some p =>
                                        obtain ⟨pat, countW⟩ := p
                                        simp only [hd] at h' ⊢
                                        split at h'
                                        · cases h'; split
                                          · rfl
                                          · omega
                                        · cases h'
                                | true =>
                                    simp only [evalUAux] at h' ⊢
                                    cases hd : decodeDelim rest2 with
                                    | none => rw [hd] at h'; cases h'
                                    | some p =>
                                        obtain ⟨codeBits, argBits⟩ := p
                                        simp only [hd] at h' ⊢
                                        cases hp : decodeHProg codeBits with
                                        | none => rw [hp] at h'; cases h'
                                        | some M =>
                                            simp only [hp] at h' ⊢
                                            split at h'
                                            · rename_i hge
                                              have hge' : codeBits.length + 3 ≤ b + d := by omega
                                              simp only [hge', ↓reduceIte]
                                              have hsub1 : (b - (codeBits.length + 3)) /
                                                  (codeBits.length + 1) ≤ b :=
                                                Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
                                              have hsub2 : (b + d - (codeBits.length + 3)) /
                                                  (codeBits.length + 1) ≤ b + d :=
                                                Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
                                              rw [runAux_eq_runHProg hsub1] at h'
                                              rw [runAux_eq_runHProg hsub2]
                                              simp only [Option.map_eq_some_iff] at h' ⊢
                                              rcases h' with ⟨⟨w, rem⟩, hrun, rfl⟩
                                              have hdivle : (b - (codeBits.length + 3)) /
                                                  (codeBits.length + 1) ≤
                                                  (b + d - (codeBits.length + 3)) /
                                                    (codeBits.length + 1) :=
                                                Nat.div_le_div_right (by omega)
                                              obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hdivle
                                              rw [hδ]
                                              exact ⟨(w, rem + δ),
                                                (ih _ (by omega)).1 M argBits aux w rem δ hrun, rfl⟩
                                            · cases h'

/-- Shift invariance for `runHProg`: adding `d` budget units adds `d` to the remaining budget. -/
theorem runHProg_shift {t : ℕ} {P : HProg} {inp aux out : Word} {rem : ℕ} (d : ℕ)
    (h : runHProg t P inp aux = some (out, rem)) :
    runHProg (t + d) P inp aux = some (out, rem + d) :=
  (runHProg_shift_and_evalU_mono t).1 P inp aux out rem d h

/-- Monotonicity of `runHProg` in step budget `t`. -/
theorem runHProg_mono {t₁ t₂ : ℕ} {P : HProg} {inp aux out : Word} {rem₁ : ℕ}
    (hle : t₁ ≤ t₂) (h : runHProg t₁ P inp aux = some (out, rem₁)) :
    ∃ rem₂, runHProg t₂ P inp aux = some (out, rem₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨rem₁ + d, runHProg_shift d h⟩

/-- Monotonicity of `evalU` in step budget `t`. -/
theorem evalU_mono {t₁ t₂ : ℕ} {seed aux out : Word}
    (hle : t₁ ≤ t₂) (h : evalU t₁ seed aux = some out) :
    evalU t₂ seed aux = some out := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (runHProg_shift_and_evalU_mono t₁).2 seed aux out d h

/-- Determinism of `evalU` across arbitrary step budgets `t₁` and `t₂`. -/
theorem evalU_det {t₁ t₂ : ℕ} {seed aux x y : Word}
    (h1 : evalU t₁ seed aux = some x) (h2 : evalU t₂ seed aux = some y) : x = y := by
  have h1' := evalU_mono (Nat.le_max_left t₁ t₂) h1
  have h2' := evalU_mono (Nat.le_max_right t₁ t₂) h2
  exact Option.some.inj (h1'.symm.trans h2')

/-- Determinism of `runHProg` across arbitrary step budgets. -/
theorem runHProg_det {t₁ t₂ : ℕ} {P : HProg} {inp aux x y : Word} {r₁ r₂ : ℕ}
    (h1 : runHProg t₁ P inp aux = some (x, r₁)) (h2 : runHProg t₂ P inp aux = some (y, r₂)) :
    x = y := by
  obtain ⟨r1', h1'⟩ := runHProg_mono (Nat.le_max_left t₁ t₂) h1
  obtain ⟨r2', h2'⟩ := runHProg_mono (Nat.le_max_right t₁ t₂) h2
  have heq := h1'.symm.trans h2'
  exact congrArg Prod.fst (Option.some.inj heq)

/-! ### Clean Unfolding Lemmas for `runHProg` -/

/-- Unfolding `runHProg` on `.copy`. -/
theorem runHProg_copy {t : ℕ} {inp aux : Word} (h : inp.length + 1 ≤ t) :
    runHProg t .copy inp aux = some (inp, t - (inp.length + 1)) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : inp.length ≤ b := by omega
      simp [runHProg, runAux, hb]

/-- Unfolding `runHProg` on `.readAux`. -/
theorem runHProg_readAux {t : ℕ} {inp aux : Word} (h : aux.length + 1 ≤ t) :
    runHProg t .readAux inp aux = some (aux, t - (aux.length + 1)) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : aux.length ≤ b := by omega
      simp [runHProg, runAux, hb]

/-- Unfolding `runHProg` on `.const w`. -/
theorem runHProg_const {t : ℕ} {w inp aux : Word} (h : w.length + 1 ≤ t) :
    runHProg t (.const w) inp aux = some (w, t - (w.length + 1)) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : w.length ≤ b := by omega
      simp [runHProg, runAux, hb]

/-- Unfolding `runHProg` on `.fst` applied to `pairWords a b`. -/
theorem runHProg_fst {t : ℕ} {a b aux : Word} (h : (pairWords a b).length + 1 ≤ t) :
    runHProg t .fst (pairWords a b) aux = some (a, t - ((pairWords a b).length + 1)) := by
  cases t with
  | zero => omega
  | succ b' =>
      have hb : (pairWords a b).length ≤ b' := by omega
      simp only [runHProg, runAux, unpairWords_pairWords, hb, ↓reduceIte]
      congr 2; omega

/-- Unfolding `runHProg` on `.snd` applied to `pairWords a b`. -/
theorem runHProg_snd {t : ℕ} {a b aux : Word} (h : (pairWords a b).length + 1 ≤ t) :
    runHProg t .snd (pairWords a b) aux = some (b, t - ((pairWords a b).length + 1)) := by
  cases t with
  | zero => omega
  | succ b' =>
      have hb : (pairWords a b).length ≤ b' := by omega
      simp only [runHProg, runAux, unpairWords_pairWords, hb, ↓reduceIte]
      congr 2; omega

/-- Unfolding `runHProg` on `.op wop`. -/
theorem runHProg_op {t : ℕ} {wop : WordOp} {inp aux out : Word}
    (heval : evalWordOp wop inp = some out) (h : inp.length + out.length + 1 ≤ t) :
    runHProg t (.op wop) inp aux = some (out, t - (inp.length + out.length + 1)) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : inp.length + out.length ≤ b := by omega
      simp only [runHProg, runAux, heval, hb, ↓reduceIte]
      congr 2; omega

/-- Exact compositional step accounting for `.comp p q`. -/
theorem runHProg_comp {t₁ t₂ : ℕ} {p q : HProg} {inp aux y z : Word} {r₁ r₂ : ℕ}
    (hp : runHProg t₁ p inp aux = some (y, r₁))
    (hq : runHProg t₂ q y aux = some (z, r₂)) :
    runHProg (t₁ + t₂ + 1) (.comp p q) inp aux = some (z, r₁ + r₂) := by
  change runAux (t₁ + t₂ + 1) (t₁ + t₂ + 1) (.comp p q) inp aux = some (z, r₁ + r₂)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl (t₁ + t₂))]
  have hp' := runHProg_shift t₂ hp
  simp only [hp']
  have hle : r₁ + t₂ ≤ t₁ + t₂ := by
    have := (runHProg_bounds hp).1; omega
  rw [runAux_eq_runHProg hle]
  have hq' := runHProg_shift r₁ hq
  rw [Nat.add_comm r₁ t₂, hq', Nat.add_comm r₂ r₁]

/-- Exact compositional step accounting for `.withAux a b`. -/
theorem runHProg_withAux {t₁ t₂ : ℕ} {a b : HProg} {inp aux aux' z : Word} {r₁ r₂ : ℕ}
    (ha : runHProg t₁ a inp aux = some (aux', r₁))
    (hb : runHProg t₂ b inp aux' = some (z, r₂)) :
    runHProg (t₁ + t₂ + 1) (.withAux a b) inp aux = some (z, r₁ + r₂) := by
  change runAux (t₁ + t₂ + 1) (t₁ + t₂ + 1) (.withAux a b) inp aux = some (z, r₁ + r₂)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl (t₁ + t₂))]
  have ha' := runHProg_shift t₂ ha
  simp only [ha']
  have hle : r₁ + t₂ ≤ t₁ + t₂ := by
    have := (runHProg_bounds ha).1; omega
  rw [runAux_eq_runHProg hle]
  have hb' := runHProg_shift r₁ hb
  rw [Nat.add_comm r₁ t₂, hb', Nat.add_comm r₂ r₁]

/-- Exact compositional step accounting for `.pair p q`. -/
theorem runHProg_pair {t₁ t₂ : ℕ} {p q : HProg} {inp aux a b : Word} {r₁ r₂ : ℕ}
    (hp : runHProg t₁ p inp aux = some (a, r₁))
    (hq : runHProg t₂ q inp aux = some (b, r₂)) :
    runHProg (t₁ + t₂ + a.length + 3) (.pair p q) inp aux = some (pairWords a b, r₁ + r₂) := by
  let B : ℕ := t₁ + (t₂ + a.length + 2)
  have hsub : t₁ + t₂ + a.length + 3 = B + 1 := by omega
  rw [hsub]
  change runAux (B + 1) (B + 1) (.pair p q) inp aux = some (pairWords a b, r₁ + r₂)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl B)]
  have hp' := runHProg_shift (t₂ + a.length + 2) hp
  change (match runHProg (t₁ + (t₂ + a.length + 2)) p inp aux with
    | none => none
    | some (a_1, r1) =>
        match runAux B r1 q inp aux with
        | none => none
        | some (bW, r2) =>
            if a_1.length + 2 ≤ r2 then some (pairWords a_1 bW, r2 - (a_1.length + 2)) else none)
    = some (pairWords a b, r₁ + r₂)
  simp only [hp']
  have hle : r₁ + (t₂ + a.length + 2) ≤ B := by
    have := (runHProg_bounds hp).1; omega
  rw [runAux_eq_runHProg hle]
  have hq' := runHProg_shift (r₁ + a.length + 2) hq
  have heq : r₁ + (t₂ + a.length + 2) = t₂ + (r₁ + a.length + 2) := by omega
  rw [heq]
  simp only [hq']
  have hge : a.length + 2 ≤ r₂ + (r₁ + a.length + 2) := by omega
  simp only [hge, ↓reduceIte]
  congr 2; omega

/-- Exact compositional step accounting for `.cond c t f` when `c` returns a non-empty word. -/
theorem runHProg_cond_true {t₁ t₂ : ℕ} {c tProg fProg : HProg} {inp aux flag z : Word} {r₁ r₂ : ℕ}
    (hc : runHProg t₁ c inp aux = some (flag, r₁)) (hne : flag.isEmpty = false)
    (ht : runHProg t₂ tProg inp aux = some (z, r₂)) :
    runHProg (t₁ + t₂ + 1) (.cond c tProg fProg) inp aux = some (z, r₁ + r₂) := by
  change runAux (t₁ + t₂ + 1) (t₁ + t₂ + 1) (.cond c tProg fProg) inp aux = some (z, r₁ + r₂)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl (t₁ + t₂))]
  have hc' := runHProg_shift t₂ hc
  simp only [hc', hne, Bool.false_eq_true, ↓reduceIte]
  have hle : r₁ + t₂ ≤ t₁ + t₂ := by
    have := (runHProg_bounds hc).1; omega
  rw [runAux_eq_runHProg hle]
  have ht' := runHProg_shift r₁ ht
  rw [Nat.add_comm r₁ t₂, ht', Nat.add_comm r₂ r₁]

/-- Exact compositional step accounting for `.cond c t f` when `c` returns `[]`. -/
theorem runHProg_cond_false {t₁ t₂ : ℕ} {c tProg fProg : HProg} {inp aux z : Word} {r₁ r₂ : ℕ}
    (hc : runHProg t₁ c inp aux = some ([], r₁))
    (hf : runHProg t₂ fProg inp aux = some (z, r₂)) :
    runHProg (t₁ + t₂ + 1) (.cond c tProg fProg) inp aux = some (z, r₁ + r₂) := by
  change runAux (t₁ + t₂ + 1) (t₁ + t₂ + 1) (.cond c tProg fProg) inp aux = some (z, r₁ + r₂)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl (t₁ + t₂))]
  have hc' := runHProg_shift t₂ hc
  simp only [hc', List.isEmpty_nil, ↓reduceIte]
  have hle : r₁ + t₂ ≤ t₁ + t₂ := by
    have := (runHProg_bounds hc).1; omega
  rw [runAux_eq_runHProg hle]
  have hf' := runHProg_shift r₁ hf
  rw [Nat.add_comm r₁ t₂, hf', Nat.add_comm r₂ r₁]

/-- Unfolding `runHProg` on `.simUniv`. -/
theorem runHProg_simUniv {t cap : ℕ} {prog arg aux : Word}
    (h : cap + (pairWords prog (pairWords arg (natToWord cap))).length + 1 ≤ t) :
    runHProg t .simUniv (pairWords prog (pairWords arg (natToWord cap))) aux =
      some (encodeOptWord (evalU cap prog arg),
        t - (cap + (pairWords prog (pairWords arg (natToWord cap))).length + 1)) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : cap + (pairWords prog (pairWords arg (natToWord cap))).length ≤ b := by omega
      simp only [runHProg, runAux, unpairWords_pairWords, wordToNat_natToWord, hb, ↓reduceIte]
      rw [evalUAux_eq_evalU (by omega)]
      congr 2; omega

/-- Compositional step accounting for `.iter count init step` with uniform per-iteration budget `S`. -/
theorem runHProg_iter_of_step {tc ti S N : ℕ} {count init step : HProg}
    {inp aux : Word} {acc : ℕ → Word} {rc ri : ℕ}
    (hc : runHProg tc count inp aux = some (natToWord N, rc))
    (hi : runHProg ti init inp aux = some (acc 0, ri))
    (hstep : ∀ i < N, ∃ r, runHProg S step (pairWords (natToWord i) (acc i)) aux =
      some (acc (i + 1), r)) :
    ∃ r, runHProg (tc + ti + N * S + 1) (.iter count init step) inp aux = some (acc N, r) := by
  change ∃ r, runAux (tc + ti + N * S + 1) (tc + ti + N * S + 1)
    (.iter count init step) inp aux = some (acc N, r)
  simp only [runAux]
  rw [runAux_eq_runHProg (Nat.le_refl _)]
  have hc' := runHProg_shift (ti + N * S) hc
  have h1eq : tc + ti + N * S = tc + (ti + N * S) := by omega
  rw [h1eq]
  simp only [hc']
  have hle1 : rc + (ti + N * S) ≤ tc + (ti + N * S) := by
    have := (runHProg_bounds hc).1; omega
  rw [runAux_eq_runHProg hle1]
  have hi' := runHProg_shift (rc + N * S) hi
  have h2eq : rc + (ti + N * S) = ti + (rc + N * S) := by omega
  rw [h2eq]
  simp only [hi', wordToNat_natToWord]
  have hloopEq :
      iterLoop (fun rem pairW => runAux (tc + (ti + N * S)) rem step pairW aux)
        N 0 (ri + (rc + N * S)) (acc 0) =
      iterLoop (fun rem pairW => runHProg rem step pairW aux)
        N 0 (ri + (rc + N * S)) (acc 0) :=
    iterLoop_congr (cap := tc + (ti + N * S))
      (fun rem w o rem' _ hs =>
        Nat.le_of_lt ((runAux_and_evalUAux_bounds _).1 _ _ _ _ _ _ hs).1)
      (fun rem w hrem => runAux_eq_runHProg hrem step w aux)
      (by have := (runHProg_bounds hc).1; have := (runHProg_bounds hi).1; omega)
  rw [hloopEq]
  have hgen : ∀ k idx rem, k + idx = N → k * S ≤ rem →
      ∃ r, iterLoop (fun rem pairW => runHProg rem step pairW aux) k idx rem (acc idx) =
        some (acc N, r) := by
    intro k
    induction k with
    | zero =>
        intro idx rem hsum _
        have : idx = N := by omega
        subst this
        exact ⟨rem, rfl⟩
    | succ k ihk =>
        intro idx rem hsum hrem
        have hlt : idx < N := by omega
        obtain ⟨rs, hs⟩ := hstep idx hlt
        have hSle : S ≤ rem := by
          have : S ≤ (k + 1) * S := by rw [Nat.succ_mul]; omega
          omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSle
        have hs' : runHProg rem step (pairWords (natToWord idx) (acc idx)) aux =
            some (acc (idx + 1), rs + d) := by
          rw [hd]; exact runHProg_shift d hs
        simp only [iterLoop, hs']
        apply ihk (idx + 1) (rs + d) (by omega)
        rw [Nat.succ_mul] at hrem
        omega
  exact hgen N 0 (ri + (rc + N * S)) (by omega) (by omega)

/-- Unfolding `runHProg` on `.partrec c` when `Code.evaln k c (wordToNat inp) = some y`. -/
theorem runHProg_partrec_of_evaln {c : Nat.Partrec.Code} {inp aux : Word} {k y : ℕ}
    (heval : Nat.Partrec.Code.evaln k c (wordToNat inp) = some y) :
    ∃ r, runHProg (k + (natToWord y).length + 1) (.partrec c) inp aux = some (natToWord y, r) := by
  obtain ⟨k', hk'le, hfirst⟩ := firstEvaln_of_evaln heval
  have hfirst2 := firstEvaln_mono (Nat.le_add_right k (natToWord y).length) hfirst
  refine ⟨k + (natToWord y).length - (k' + (natToWord y).length), ?_⟩
  change runAux (k + (natToWord y).length + 1) (k + (natToWord y).length + 1)
    (.partrec c) inp aux = _
  simp only [runAux, hfirst2]
  simp [hk'le]

/-! ## Section 3: Generalized Time-Bounded Kolmogorov Complexity & `K[f(n), g(n)]` -/

/-- Conditional generalized time-bounded Kolmogorov complexity predicate `K^t(x | aux) ≤ k`:
some binary seed `p` of length `≤ k` causes universal machine `evalU` to output `x` given `aux`
within `t` steps. -/
def HasTimeBoundedCondK (aux x : Word) (k t : ℕ) : Prop :=
  ∃ p : Word, p.length ≤ k ∧ evalU t p aux = some x

/-- Unconditional time-bounded Kolmogorov complexity predicate `K^t(x) ≤ k`. -/
def HasTimeBoundedK (x : Word) (k t : ℕ) : Prop :=
  HasTimeBoundedCondK [] x k t

/-- Length-conditional time-bounded Kolmogorov complexity predicate `K^t(x | 1^|x|) ≤ k`,
corresponding to Hartmanis's length-parameterized `K[f(n), g(n)]`. -/
def HasLenTimeBoundedK (x : Word) (k t : ℕ) : Prop :=
  HasTimeBoundedCondK (List.replicate x.length true) x k t

/-- Unbounded conditional Kolmogorov complexity predicate `K(x | aux) ≤ k`. -/
def HasCondK (aux x : Word) (k : ℕ) : Prop :=
  ∃ t : ℕ, HasTimeBoundedCondK aux x k t

/-- Unbounded Kolmogorov complexity predicate `K(x) ≤ k`. -/
def HasK (x : Word) (k : ℕ) : Prop :=
  HasCondK [] x k

/-- Hartmanis's generalized Kolmogorov complexity set `K[f(n), g(n)]`:
the set of binary words `x` producible by `evalU` from a seed of length `≤ f(|x|)`
in at most `g(|x|)` steps. -/
def KClass (f g : ℕ → ℕ) : Set Word :=
  { x : Word | HasTimeBoundedK x (f x.length) (g x.length) }

/-- Alias `KS[f(n), g(n)]` matching Hartmanis (1983) notation for generalized Kolmogorov classes. -/
abbrev KSClass (f g : ℕ → ℕ) : Set Word := KClass f g

/-- Length-given generalized Kolmogorov complexity class `K_len[f(n), g(n)]`:
the set of words `x` producible given unary length `1^|x|` from a seed of length `≤ f(|x|)`
within `g(|x|)` steps. -/
def KLenClass (f g : ℕ → ℕ) : Set Word :=
  { x : Word | HasLenTimeBoundedK x (f x.length) (g x.length) }

/-- Extended-natural conditional time-bounded Kolmogorov complexity `K^t(x | aux) : ENat`. -/
noncomputable def timeBoundedCondK (t : ℕ) (aux x : Word) : ENat :=
  sInf { k : ENat | ∃ n : ℕ, k = n ∧ HasTimeBoundedCondK aux x n t }

/-- Extended-natural unconditional time-bounded Kolmogorov complexity `K^t(x) : ENat`. -/
noncomputable def timeBoundedK (t : ℕ) (x : Word) : ENat :=
  timeBoundedCondK t [] x

/-- Extended-natural unbounded Kolmogorov complexity `K(x) : ENat`. -/
noncomputable def unboundedK (x : Word) : ENat :=
  sInf { k : ENat | ∃ n : ℕ, k = n ∧ HasK x n }

/-- `timeBoundedCondK t aux x ≤ n` whenever `HasTimeBoundedCondK aux x n t`. -/
theorem timeBoundedCondK_le_of_has {t n : ℕ} {aux x : Word}
    (h : HasTimeBoundedCondK aux x n t) :
    timeBoundedCondK t aux x ≤ (n : ENat) :=
  sInf_le ⟨n, rfl, h⟩

/-! ## Section 4: Fundamental Structural Theorems -/

/-! ### 4.1 Monotonicity and Constructive Upper Bounds -/

/-- Monotonicity of `HasTimeBoundedCondK` in both length budget `k` and step budget `t`. -/
theorem hasTimeBoundedCondK_mono {aux x : Word} {k₁ k₂ t₁ t₂ : ℕ}
    (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) (h : HasTimeBoundedCondK aux x k₁ t₁) :
    HasTimeBoundedCondK aux x k₂ t₂ := by
  rcases h with ⟨p, hlen, hev⟩
  exact ⟨p, Nat.le_trans hlen hk, evalU_mono ht hev⟩

/-- Monotonicity of `HasTimeBoundedK` in both length and time budgets. -/
theorem hasTimeBoundedK_mono {x : Word} {k₁ k₂ t₁ t₂ : ℕ}
    (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) (h : HasTimeBoundedK x k₁ t₁) :
    HasTimeBoundedK x k₂ t₂ :=
  hasTimeBoundedCondK_mono hk ht h

/-- Monotonicity of `HasCondK` in the length budget `k`. -/
theorem hasCondK_mono {aux x : Word} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasCondK aux x k₁) : HasCondK aux x k₂ := by
  rcases h with ⟨t, ht⟩
  exact ⟨t, hasTimeBoundedCondK_mono hk (Nat.le_refl t) ht⟩

/-- Monotonicity of `HasK` in the length budget `k`. -/
theorem hasK_mono {x : Word} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasK x k₁) : HasK x k₂ :=
  hasCondK_mono hk h

/-- Any time-bounded bound implies the corresponding unbounded Kolmogorov complexity bound. -/
theorem hasTimeBoundedCondK_imp_hasCondK {aux x : Word} {k t : ℕ}
    (h : HasTimeBoundedCondK aux x k t) : HasCondK aux x k := ⟨t, h⟩

/-- Any unconditional time-bounded bound implies the corresponding unbounded `HasK` bound. -/
theorem hasTimeBoundedK_imp_hasK {x : Word} {k t : ℕ}
    (h : HasTimeBoundedK x k t) : HasK x k := ⟨t, h⟩

/-- Monotonicity of `KClass`: `f₁ ≤ f₂ ∧ g₁ ≤ g₂ → K[f₁, g₁] ⊆ K[f₂, g₂]`. -/
theorem KClass_mono {f₁ f₂ g₁ g₂ : ℕ → ℕ}
    (hf : ∀ n, f₁ n ≤ f₂ n) (hg : ∀ n, g₁ n ≤ g₂ n) :
    KClass f₁ g₁ ⊆ KClass f₂ g₂ := fun x hx =>
  hasTimeBoundedK_mono (hf x.length) (hg x.length) hx

/-- Monotonicity of `KLenClass`: `f₁ ≤ f₂ ∧ g₁ ≤ g₂ → K_len[f₁, g₁] ⊆ K_len[f₂, g₂]`. -/
theorem KLenClass_mono {f₁ f₂ g₁ g₂ : ℕ → ℕ}
    (hf : ∀ n, f₁ n ≤ f₂ n) (hg : ∀ n, g₁ n ≤ g₂ n) :
    KLenClass f₁ g₁ ⊆ KLenClass f₂ g₂ := fun x hx =>
  hasTimeBoundedCondK_mono (hf x.length) (hg x.length) hx

/-- Trivial copy-program upper bound: `evalU t (false :: x) [] = some x` for `t ≥ |x| + 1`. -/
theorem evalU_copy {x : Word} {t : ℕ} (ht : x.length + 1 ≤ t) :
    evalU t (false :: x) [] = some x := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : x.length ≤ b := by omega
      simp [evalU, evalUAux, hb]

/-- Trivial copy-program complexity upper bound: `K^t(x) ≤ |x| + 1` whenever `t ≥ |x| + 1`. -/
theorem hasTimeBoundedK_copy {x : Word} {t : ℕ} (ht : x.length + 1 ≤ t) :
    HasTimeBoundedK x (x.length + 1) t :=
  ⟨false :: x, by simp, evalU_copy ht⟩

/-- Conditional copy-program upper bound: `K^t(x | aux) ≤ |x| + 1` whenever `t ≥ max |x| |aux| + 1`
(specifically, for unconditional `aux = []` or via literal `false :: x` when `|aux| ≤ |x|`). -/
theorem hasTimeBoundedK_copy_enat {x : Word} {t : ℕ} (ht : x.length + 1 ≤ t) :
    timeBoundedK t x ≤ ((x.length + 1 : ℕ) : ENat) :=
  timeBoundedCondK_le_of_has (hasTimeBoundedK_copy ht)

/-- Exact zero-seed evaluation on `aux = 1^n`: `evalU t [] (1^n) = some (0^n)` for `t ≥ n + 1`. -/
theorem evalU_nil_unary {n t : ℕ} (ht : n + 1 ≤ t) :
    evalU t [] (List.replicate n true) = some (List.replicate n false) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : n ≤ b := by omega
      simp [evalU, evalUAux, hb]

/-- Exact `padOne` evaluation on `aux = 1^n`: `evalU t (false :: y) (1^n) = some (padOne n y)`
for `|y| < n` and `t ≥ n + 1`. -/
theorem evalU_padOne_unary {n t : ℕ} {y : Word} (hy : y.length < n) (ht : n + 1 ≤ t) :
    evalU t (false :: y) (List.replicate n true) = some (padOne n y) := by
  cases t with
  | zero => omega
  | succ b =>
      have hb : n ≤ b := by omega
      have hne : (List.replicate n true).isEmpty = false := by
        cases n with
        | zero => omega
        | succ m => rfl
      simp [evalU, evalUAux, hne, hy, hb]

/-- Exact length-conditional upper bound: every word `x` of length `n` satisfies
`K^t(x | 1^n) ≤ n` whenever `t ≥ n + 1`. -/
theorem hasLenTimeBoundedK_le_len {x : Word} {t : ℕ} (ht : x.length + 1 ≤ t) :
    HasLenTimeBoundedK x x.length t := by
  rcases eq_zeros_or_padOne x with h0 | ⟨y, hylt, hy⟩
  · refine ⟨[], Nat.zero_le _, ?_⟩
    conv_rhs => rw [h0]
    exact evalU_nil_unary ht
  · refine ⟨false :: y, by simp; omega, ?_⟩
    conv_rhs => rw [hy]
    exact evalU_padOne_unary hylt ht

/-- Fast all-zeros compression: for `n ≥ 3` and `t ≥ n + 1`, `0^n` has seed length
`Nat.log 2 (n - 2) + 2`. -/
theorem hasTimeBoundedK_repeatZero {n t : ℕ} (hn : 3 ≤ n) (ht : n + 1 ≤ t) :
    HasTimeBoundedK (List.replicate n false) (Nat.log 2 (n - 2) + 2) t := by
  refine ⟨true :: false :: natToWord (n - 3), ?_, ?_⟩
  · simp only [List.length_cons, natToWord_length]
    have hsub : n - 3 + 1 = n - 2 := by omega
    rw [hsub]
  · cases t with
    | zero => omega
    | succ b =>
        have hm : wordToNat (natToWord (n - 3)) + 3 = n := by rw [wordToNat_natToWord]; omega
        have hbn : n ≤ b := by omega
        simp only [evalU, evalUAux, hm, hbn, ↓reduceIte]

/-- Periodic string compression: `(List.replicate r pat).flatten` has seed length
`2 * |pat| + Nat.log 2 (r + 1) + 5` and linear decompression time. -/
theorem hasTimeBoundedK_periodic (pat : Word) (r : ℕ) :
    HasTimeBoundedK (List.replicate r pat).flatten
      (2 * pat.length + Nat.log 2 (r + 1) + 5)
      ((List.replicate r pat).flatten.length + 2 * pat.length + Nat.log 2 (r + 1) + 3) := by
  let rest := encodeDelim pat ++ natToWord r
  refine ⟨true :: true :: false :: rest, ?_, ?_⟩
  · simp only [rest, List.length_cons, List.length_append, encodeDelim_length, natToWord_length]
    omega
  · change evalUAux
      (((List.replicate r pat).flatten.length + 2 * pat.length + Nat.log 2 (r + 1) + 2) + 1)
      (((List.replicate r pat).flatten.length + 2 * pat.length + Nat.log 2 (r + 1) + 2) + 1)
      (true :: true :: false :: rest) [] = some (List.replicate r pat).flatten
    simp only [evalUAux, rest, decodeDelim_encodeDelim, wordToNat_natToWord]
    have hlen : (List.replicate r pat).flatten.length +
        (encodeDelim pat ++ natToWord r).length ≤
        (List.replicate r pat).flatten.length + 2 * pat.length + Nat.log 2 (r + 1) + 2 := by
      simp only [List.length_append, encodeDelim_length, natToWord_length]; omega
    simp only [hlen, ↓reduceIte]

/-! ### 4.2 Invariance / Optimality Theorem -/

/-- A concrete clocked binary-string machine defined by an executable `HProg`. -/
structure ClockedMachine where
  -- Executable program defining the clocked machine.
  prog : HProg

/-- Step-counted evaluation of a `ClockedMachine`. -/
def ClockedMachine.eval (M : ClockedMachine) (t : ℕ) (p aux : Word) : Option Word :=
  (runHProg t M.prog p aux).map Prod.fst

/-- Time-bounded conditional Kolmogorov complexity relative to a clocked machine `M`. -/
def HasMachineTimeBoundedK (M : ClockedMachine) (aux x : Word) (k t : ℕ) : Prop :=
  ∃ p : Word, p.length ≤ k ∧ M.eval t p aux = some x

/-- Extended-natural time-bounded conditional Kolmogorov complexity relative to `M`. -/
noncomputable def machineTimeBoundedCondK (M : ClockedMachine) (t : ℕ) (aux x : Word) : ENat :=
  sInf { k : ENat | ∃ n : ℕ, k = n ∧ HasMachineTimeBoundedK M aux x n t }

/-- Explicit additive program-length and simulation-overhead constant for simulating `M` on `evalU`. -/
def simConst (M : ClockedMachine) : ℕ :=
  2 * (encodeHProg M.prog).length + 5

/-- Direct universal simulation lemma: `evalU` simulates any `M : HProg` on `(p, aux)`
with explicit seed prefix `true :: true :: true :: encodeDelim (encodeHProg M)` and
explicit linear table-lookup step overhead. -/
theorem evalU_sim_HProg (M : HProg) (p aux x : Word) (t : ℕ)
    (hrun : (runHProg t M p aux).map Prod.fst = some x) :
    let codeBits := encodeHProg M
    let seed := true :: true :: true :: (encodeDelim codeBits ++ p)
    seed.length = p.length + (2 * codeBits.length + 5) ∧
    evalU ((codeBits.length + 1) * t + (codeBits.length + 4)) seed aux = some x := by
  intro codeBits seed
  constructor
  · simp only [seed, List.length_cons, List.length_append, encodeDelim_length]
    omega
  · have hsum : (codeBits.length + 1) * t + (codeBits.length + 4) =
        ((codeBits.length + 1) * t + (codeBits.length + 3)) + 1 := by omega
    rw [hsum]
    change evalUAux ((codeBits.length + 1) * t + (codeBits.length + 3) + 1)
      ((codeBits.length + 1) * t + (codeBits.length + 3) + 1) seed aux = some x
    simp only [seed, evalUAux, decodeDelim_encodeDelim, codeBits, decodeHProg_encodeHProg]
    have hge : (encodeHProg M).length + 3 ≤
        ((encodeHProg M).length + 1) * t + ((encodeHProg M).length + 3) := by omega
    simp only [hge, ↓reduceIte]
    have hsub : (((encodeHProg M).length + 1) * t + ((encodeHProg M).length + 3) -
        ((encodeHProg M).length + 3)) / ((encodeHProg M).length + 1) = t := by
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left t (Nat.succ_pos _)]
    rw [hsub]
    have htle : t ≤ ((encodeHProg M).length + 1) * t + ((encodeHProg M).length + 3) := by
      have : 1 * t ≤ ((encodeHProg M).length + 1) * t :=
        Nat.mul_le_mul_right t (by omega)
      omega
    rw [runAux_eq_runHProg htle]
    exact hrun

/-- **Invariance / Optimality Theorem (Linear Overhead Form):**
For every concrete clocked machine `M`, `evalU` simulates `M` with additive description
constant `simConst M` and linear step overhead `simConst M * t + simConst M`. -/
theorem timeBounded_invariance (M : ClockedMachine) {aux x : Word} {k t : ℕ}
    (h : HasMachineTimeBoundedK M aux x k t) :
    HasTimeBoundedCondK aux x (k + simConst M) (simConst M * t + simConst M) := by
  rcases h with ⟨p, hlen, hev⟩
  have ⟨hslen, hsim⟩ := evalU_sim_HProg M.prog p aux x t hev
  refine ⟨true :: true :: true :: (encodeDelim (encodeHProg M.prog) ++ p), ?_, ?_⟩
  · unfold simConst; omega
  · refine evalU_mono ?_ hsim
    unfold simConst
    have h1 : (encodeHProg M.prog).length + 1 ≤ 2 * (encodeHProg M.prog).length + 5 := by omega
    have h2 := Nat.mul_le_mul_right t h1
    omega

/-- **Invariance / Optimality Theorem (`c_M * t * log t + c_M` Form):**
Explicit Hartmanis / Hennie–Stearns quasilinear time-bounded invariance:
`K_U^{c_M * t * (log₂(t + 2) + 1) + c_M}(x | aux) ≤ K_M^t(x | aux) + c_M`. -/
theorem timeBounded_invariance_log (M : ClockedMachine) {aux x : Word} {k t : ℕ}
    (h : HasMachineTimeBoundedK M aux x k t) :
    HasTimeBoundedCondK aux x (k + simConst M)
      (simConst M * t * (Nat.log 2 (t + 2) + 1) + simConst M) := by
  refine hasTimeBoundedCondK_mono (Nat.le_refl _) ?_ (timeBounded_invariance M h)
  have h1 : 1 ≤ Nat.log 2 (t + 2) + 1 := by omega
  have h2 : simConst M * t * 1 ≤ simConst M * t * (Nat.log 2 (t + 2) + 1) :=
    Nat.mul_le_mul_left _ h1
  omega

/-- **`ENat` Inequality Form of the Invariance / Optimality Theorem:**
`K_U^{c_M * t * (log₂(t + 2) + 1) + c_M}(x | aux) ≤ K_M^t(x | aux) + c_M`. -/
theorem timeBounded_invariance_enat (M : ClockedMachine) (t : ℕ) (aux x : Word) :
    timeBoundedCondK (simConst M * t * (Nat.log 2 (t + 2) + 1) + simConst M) aux x ≤
      machineTimeBoundedCondK M t aux x + (simConst M : ENat) := by
  unfold machineTimeBoundedCondK
  rw [ENat.sInf_add]
  refine le_iInf₂ fun k hk => ?_
  rcases hk with ⟨n, rfl, hn⟩
  have hbound := timeBounded_invariance_log M hn
  have hle := timeBoundedCondK_le_of_has hbound
  simpa [Nat.cast_add] using hle

/-- **General Simulation Invariance Theorem:**
For ANY external clocked evaluator `evalM : ℕ → Word → Word → Option Word` simulated by some
concrete `HProg` `sim` with step overhead `ov : ℕ → ℕ`, there exists an explicit constant `c`
such that `evalU` simulates `evalM` with additive length overhead `c` and time `c * ov t + c`. -/
theorem timeBounded_invariance_of_sim (evalM : ℕ → Word → Word → Option Word)
    (sim : HProg) (ov : ℕ → ℕ)
    (hsim : ∀ t p aux x, evalM t p aux = some x → (runHProg (ov t) sim p aux).map Prod.fst = some x) :
    ∃ c : ℕ, ∀ t p aux x, evalM t p aux = some x →
      HasTimeBoundedCondK aux x (p.length + c) (c * ov t + c) := by
  refine ⟨simConst ⟨sim⟩, fun t p aux x hm => ?_⟩
  exact timeBounded_invariance ⟨sim⟩ ⟨p, Nat.le_refl _, hsim t p aux x hm⟩

/-! ### 4.3 Exact Counting / Incompressibility Theorem -/

/-- Executably filter `allWordsOfLen n` for strings producible by `evalU` in time `t` from some
seed of length strictly `< m`. -/
def compressibleWords (aux : Word) (n m t : ℕ) : List Word :=
  (allWordsOfLen n).filter (fun x => (allWordsLtLen m).any (fun p => evalU t p aux == some x))

/-- Executably filter `allWordsOfLen n` for strings that are `m`-incompressible in time `t`
given `aux`. -/
def incompressibleWords (aux : Word) (n m t : ℕ) : List Word :=
  (allWordsOfLen n).filter (fun x => !((allWordsLtLen m).any (fun p => evalU t p aux == some x)))

/-- Exact membership in `compressibleWords aux n m t`. -/
theorem mem_compressibleWords_iff (aux : Word) (n m t : ℕ) (x : Word) :
    x ∈ compressibleWords aux n m t ↔
      x.length = n ∧ ∃ p : Word, p.length < m ∧ evalU t p aux = some x := by
  unfold compressibleWords
  simp only [List.mem_filter, mem_allWordsOfLen_iff, List.any_eq_true, mem_allWordsLtLen_iff,
    beq_iff_eq]

/-- Exact membership in `incompressibleWords aux n m t`. -/
theorem mem_incompressibleWords_iff (aux : Word) (n m t : ℕ) (x : Word) :
    x ∈ incompressibleWords aux n m t ↔
      x.length = n ∧ ∀ p : Word, p.length < m → evalU t p aux ≠ some x := by
  unfold incompressibleWords
  simp only [List.mem_filter, mem_allWordsOfLen_iff, Bool.not_eq_true', List.any_eq_false,
    mem_allWordsLtLen_iff, beq_iff_eq, ne_eq]

/-- Helper: any duplicate-free list `L` whose elements all lie in `M` has `L.length ≤ M.length`. -/
theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α] {L M : List α}
    (hnd : L.Nodup) (hsub : ∀ a ∈ L, a ∈ M) : L.length ≤ M.length := by
  have hsub' : L.toFinset ⊆ M.toFinset := fun a ha =>
    List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  have hc := Finset.card_le_card hsub'
  rw [List.toFinset_card_of_nodup hnd] at hc
  exact Nat.le_trans hc (List.toFinset_card_le M)

/-- Exact upper bound on the number of `m`-compressible `n`-bit words:
at most `2^m - 1` (strictly `< 2^m`) strings of length `n` have `K^t(x | aux) < m`. -/
theorem compressible_count_le (aux : Word) (n m t : ℕ) :
    (compressibleWords aux n m t).length ≤ 2 ^ m - 1 := by
  let outputs : List Word := (allWordsLtLen m).filterMap (fun p => evalU t p aux)
  have hnd : (compressibleWords aux n m t).Nodup :=
    List.Nodup.filter _ (allWordsOfLen_nodup n)
  have hsub : ∀ x ∈ compressibleWords aux n m t, x ∈ outputs := by
    intro x hx
    obtain ⟨_, p, hplen, hev⟩ := (mem_compressibleWords_iff aux n m t x).mp hx
    exact List.mem_filterMap.mpr ⟨p, (mem_allWordsLtLen_iff m p).mpr hplen, hev⟩
  have hle := nodup_length_le_of_subset hnd hsub
  have hout : outputs.length ≤ (allWordsLtLen m).length := List.length_filterMap_le _ _
  rw [allWordsLtLen_length] at hout
  exact Nat.le_trans hle hout

/-- Strict upper bound: strictly fewer than `2 ^ m` strings of length `n` have `K^t(x | aux) < m`. -/
theorem compressible_count_lt (aux : Word) (n m t : ℕ) :
    (compressibleWords aux n m t).length < 2 ^ m := by
  have hle := compressible_count_le aux n m t
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Partition identity: `compressibleWords` and `incompressibleWords` partition `allWordsOfLen n`. -/
theorem compressible_add_incompressible (aux : Word) (n m t : ℕ) :
    (compressibleWords aux n m t).length + (incompressibleWords aux n m t).length = 2 ^ n := by
  have hpart : ∀ (L : List Word) (P : Word → Bool),
      (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
    intro L P
    induction L with
    | nil => rfl
    | cons a as ih =>
        cases hP : P a <;> simp [hP] <;> omega
  have h := hpart (allWordsOfLen n) (fun x => (allWordsLtLen m).any (fun p => evalU t p aux == some x))
  simpa [compressibleWords, incompressibleWords, allWordsOfLen_length] using h

/-- **Exact Counting / Incompressibility Theorem:**
For every `n`, `k ≤ n`, auxiliary input `aux`, and time bound `t`:
1. Strictly fewer than `2^(n - k)` (at most `2^(n - k) - 1`) strings in `{0,1}^n` satisfy
   `K^t(x | aux) < n - k`.
2. At least `2^n - (2^(n - k) - 1)` strings in `{0,1}^n` are `(n - k)`-incompressible in time `t`
   (which equals `2^n - 2^(n - k) + 1` whenever `k < n`, and `2^n` when `k = n`). -/
theorem incompressible_count_lower_bound (aux : Word) (n k t : ℕ) (_hk : k ≤ n) :
    (compressibleWords aux n (n - k) t).length ≤ 2 ^ (n - k) - 1 ∧
    (compressibleWords aux n (n - k) t).length < 2 ^ (n - k) ∧
    2 ^ n - (2 ^ (n - k) - 1) ≤ (incompressibleWords aux n (n - k) t).length := by
  have hle := compressible_count_le aux n (n - k) t
  have hlt := compressible_count_lt aux n (n - k) t
  have hsum := compressible_add_incompressible aux n (n - k) t
  exact ⟨hle, hlt, by omega⟩

/-- Corollary in exact `2^n - 2^(n - k) + 1` form for `k < n` (or `1 ≤ 2^(n - k)`). -/
theorem incompressible_count_ge_add_one (aux : Word) (n k t : ℕ) (hk : k ≤ n) :
    2 ^ n - 2 ^ (n - k) + 1 ≤ (incompressibleWords aux n (n - k) t).length := by
  have ⟨_, _, hge⟩ := incompressible_count_lower_bound aux n k t hk
  have hpow1 : 1 ≤ 2 ^ (n - k) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (n - k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le n k)
  omega

/-- Existence of an `n`-incompressible `n`-bit string for every `n ≥ 1`, `aux`, and `t`. -/
theorem exists_incompressible_word (aux : Word) {n : ℕ} (_hn : 1 ≤ n) (t : ℕ) :
    ∃ x : Word, x.length = n ∧ ∀ p : Word, p.length < n → evalU t p aux ≠ some x := by
  have hge := incompressible_count_ge_add_one aux n 0 t (Nat.zero_le n)
  simp only [Nat.sub_zero, Nat.sub_self, Nat.zero_add] at hge
  cases hL : incompressibleWords aux n n t with
  | nil => rw [hL] at hge; simp at hge
  | cons x xs =>
      exact ⟨x, (mem_incompressibleWords_iff aux n n t x).mp (by rw [hL]; simp)⟩

/-- **Unbounded Counting / Incompressibility Theorem:**
Because `evalU` is deterministic across all time bounds (`evalU_det`), every duplicate-free list
of words satisfying `∃ p, p.length < m ∧ ∃ t, evalU t p aux = some x` has length `≤ 2^m - 1`. -/
theorem unbounded_compressible_nodup_le (aux : Word) (m : ℕ) (L : List Word)
    (hnd : L.Nodup)
    (hcomp : ∀ x ∈ L, ∃ p : Word, p.length < m ∧ ∃ t, evalU t p aux = some x) :
    L.length ≤ 2 ^ m - 1 := by
  classical
  -- Map each `x ∈ L` to a seed `p` of length `< m` producing `x`.
  have hpick : ∀ x ∈ L, ∃ p ∈ allWordsLtLen m, ∃ t, evalU t p aux = some x := by
    intro x hx
    obtain ⟨p, hplen, ht⟩ := hcomp x hx
    exact ⟨p, (mem_allWordsLtLen_iff m p).mpr hplen, ht⟩
  let f : Word → Word := fun x =>
    if hx : x ∈ L then Classical.choose (hpick x hx) else []
  have hf_mem : ∀ x ∈ L, f x ∈ allWordsLtLen m := by
    intro x hx
    simp only [f, dite_eq_left, hx]
    exact (Classical.choose_spec (hpick x hx)).1
  have hf_inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro x hx y hy hfeq
    have hxspec := (Classical.choose_spec (hpick x hx)).2
    have hyspec := (Classical.choose_spec (hpick y hy)).2
    simp only [f, dite_eq_left, hx, hy] at hfeq
    rcases hxspec with ⟨t1, ht1⟩
    rcases hyspec with ⟨t2, ht2⟩
    rw [hfeq] at ht1
    exact evalU_det ht1 ht2
  have hmap_nd : (L.map f).Nodup := List.Nodup.map_on hf_inj hnd
  have hmap_sub : ∀ p ∈ L.map f, p ∈ allWordsLtLen m := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    exact hf_mem x hx
  have hle := nodup_length_le_of_subset hmap_nd hmap_sub
  simpa [allWordsLtLen_length] using hle

/-- **Unbounded Incompressibility Existence & Counting Lower Bound:**
For every `n`, `k ≤ n`, and `aux`, at least `2^n - (2^(n - k) - 1)` strings of length `n` have
unbounded Kolmogorov complexity `K(x | aux) ≥ n - k` (i.e. `¬ HasCondK aux x (n - k - 1)`). -/
theorem unbounded_incompressible_count_lower_bound (aux : Word) (n k : ℕ) (_hk : k ≤ n) :
    ∃ x : Word, x.length = n ∧ ∀ p : Word, p.length < n - k → ∀ t, evalU t p aux ≠ some x := by
  classical
  let compL := (allWordsOfLen n).filter
    (fun x => decide (∃ p : Word, p.length < n - k ∧ ∃ t, evalU t p aux = some x))
  have hcomp_le : compL.length ≤ 2 ^ (n - k) - 1 := by
    apply unbounded_compressible_nodup_le aux (n - k) compL
    · exact List.Nodup.filter _ (allWordsOfLen_nodup n)
    · intro x hx
      have h := (List.mem_filter.mp hx).2
      exact of_decide_eq_true h
  have hlt : compL.length < (allWordsOfLen n).length := by
    rw [allWordsOfLen_length]
    have hpow1 : 1 ≤ 2 ^ (n - k) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (n - k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le n k)
    omega
  have hne : ∃ x ∈ allWordsOfLen n, x ∉ compL := by
    by_contra hall
    push Not at hall
    have hle := nodup_length_le_of_subset (allWordsOfLen_nodup n) hall
    omega
  rcases hne with ⟨x, hxlen, hxnot⟩
  refine ⟨x, (mem_allWordsOfLen_iff n x).mp hxlen, ?_⟩
  intro p hplen t hev
  apply hxnot
  exact List.mem_filter.mpr ⟨hxlen, decide_eq_true ⟨p, hplen, t, hev⟩⟩

/-- Every `m : ℕ` admits a word `x` of length `m + 1` with `¬ HasK x m` (`K(x) > m`). -/
theorem exists_word_not_hasK (m : ℕ) : ∃ x : Word, x.length = m + 1 ∧ ¬ HasK x m := by
  obtain ⟨x, hxlen, hinc⟩ := unbounded_incompressible_count_lower_bound [] (m + 1) 0 (Nat.zero_le _)
  refine ⟨x, hxlen, ?_⟩
  rintro ⟨t, p, hplen, hev⟩
  exact hinc p (by omega) t hev

end PNP.Hartmanis83TimeBoundedKolmCore
