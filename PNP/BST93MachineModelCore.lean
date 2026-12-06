/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OracleCircuit
import PNP.OracleComplexityClasses
import PNP.ConstructiveKarpLipton
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Logspace Register Machines and Configuration-Graph De-Adaptivization Core (BST 1993)

This module provides the concrete machine-model foundation for Harry Buhrman, Edith Spaan, and
Leen Torenvliet, *"The Relative Power of Logspace and Polynomial Time Reductions"*,
*Computational Complexity* **3**(3):231–244 (1993), `doi:10.1007/bf01271369` (companion
conference paper: *"Bounded reductions"*, *STACS '91*, LNCS 480, pp. 410–421,
`doi:10.1007/bfb0020816`), together with the Ladner–Lynch (1976) and Ruzzo–Simon–Tompa (1984)
logspace oracle machine models:

1. **Binary Codecs, Query-Stream Framing, and Polynomial Bounds (Section 1):**
   Self-delimiting binary natural-number codecs (`natBits`, `bitsToNat`, `toFixedBits`),
   a 2-bit-framed stream codec (`encodeWordList`, `decodeWordList`), and explicit polynomial and
   exponential resource bounds (`PolyBounded`, `ExpBounded`).
2. **Concrete Logspace Register Machines (`LogMachine`, `LLOracleMachine`, `RSTOracleMachine`,
   Section 2):**
   Deterministic logspace register machines with `O(log n)`-bit work registers, write-only
   output/oracle tape erased upon every query (Ladner–Lynch semantics), optional `O(log n)`
   query-length cap (Ruzzo–Simon–Tompa semantics), finite-state pigeonhole compression
   (`iterSum_compress`, `log_halts_within_macro_bound`, `queryFree_halts_within_cfgCount`),
   exact configuration-graph de-adaptivization (`traceFrom`, `llQueries`, `llEvalTT`,
   `llEvalTT_eq_of_runStepsLL`), RST oracle locality (`runRST_congr_of_agree_upto`), and
   countable machine self-encodings (`encodeLogMachine`/`decodeLogMachine`, `encodeRST`/`decodeRST`).
-/

set_option autoImplicit false

namespace PNP.BST93

open PNP.OracleCircuit (Word unary parseUnary unary_length parseUnary_append parseUnary_sound)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsUpTo mem_wordsOfLen_iff
  mem_wordsUpTo_iff wordsOfLen_nodup)

/-! ## Section 1: Binary Codecs, Query-Stream Framing, and Polynomial Bounds -/

/-- Explicit polynomial bound `c * (n + 1) ^ d + c`. -/
def polyBound (c d n : Nat) : Nat :=
  c * (n + 1) ^ d + c

/-- A function `f : Nat → Nat` is polynomially bounded iff `∃ c d, ∀ n, f n ≤ polyBound c d n`. -/
def PolyBounded (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ polyBound c d n

/-- A function `f : Nat → Nat` is exponentially bounded iff
`∃ c d, ∀ n, f n ≤ 2 ^ polyBound c d n`. -/
def ExpBounded (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ 2 ^ polyBound c d n

/-- Safe list indexing helper avoiding bracket-precedence ambiguity. -/
@[simp] def listGet? {α : Type} (xs : List α) (i : Nat) : Option α :=
  xs[i]?

/-- Every `polyBound c d` is monotone in its input `n`. -/
theorem polyBound_mono {c d m n : Nat} (h : m ≤ n) :
    polyBound c d m ≤ polyBound c d n := by
  unfold polyBound
  have hpow : (m + 1) ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d
  have hmul : c * (m + 1) ^ d ≤ c * (n + 1) ^ d := Nat.mul_le_mul_left c hpow
  omega

/-- Increasing degree or coefficient increases `polyBound`. -/
theorem polyBound_mono_params {c₁ c₂ d₁ d₂ n : Nat} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    polyBound c₁ d₁ n ≤ polyBound c₂ d₂ n := by
  unfold polyBound
  have hpow : (n + 1) ^ d₁ ≤ (n + 1) ^ d₂ := Nat.pow_le_pow_right (Nat.succ_pos n) hd
  have hmul : c₁ * (n + 1) ^ d₁ ≤ c₂ * (n + 1) ^ d₂ := Nat.mul_le_mul hc hpow
  omega

/-- The sum of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂) (max d₁ d₂) n := by
  have h1 := polyBound_mono_params (n := n) (le_refl c₁) (le_max_left d₁ d₂)
  have h2 := polyBound_mono_params (n := n) (le_refl c₂) (le_max_right d₁ d₂)
  unfold polyBound at h1 h2 ⊢
  have hmul : c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ =
      (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by ring
  omega

/-- Product of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤
      polyBound (4 * (c₁ + 1) * (c₂ + 1)) (d₁ + d₂) n := by
  unfold polyBound
  have hp1 : 1 ≤ (n + 1) ^ d₁ := Nat.one_le_pow d₁ (n + 1) (Nat.succ_pos n)
  have hp2 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hb1 : c₁ * (n + 1) ^ d₁ + c₁ ≤ 2 * (c₁ + 1) * (n + 1) ^ d₁ := by nlinarith
  have hb2 : c₂ * (n + 1) ^ d₂ + c₂ ≤ 2 * (c₂ + 1) * (n + 1) ^ d₂ := by nlinarith
  have hmul : (c₁ * (n + 1) ^ d₁ + c₁) * (c₂ * (n + 1) ^ d₂ + c₂) ≤
      (2 * (c₁ + 1) * (n + 1) ^ d₁) * (2 * (c₂ + 1) * (n + 1) ^ d₂) :=
    Nat.mul_le_mul hb1 hb2
  have heq : (2 * (c₁ + 1) * (n + 1) ^ d₁) * (2 * (c₂ + 1) * (n + 1) ^ d₂) =
      4 * (c₁ + 1) * (c₂ + 1) * (n + 1) ^ (d₁ + d₂) := by
    rw [pow_add]; ring
  omega

/-- Composition of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤
      polyBound (c₁ * (2 * c₂ + 2) ^ d₁ + c₁) (d₁ * d₂) n := by
  unfold polyBound
  have hp2 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hbase : c₂ * (n + 1) ^ d₂ + c₂ + 1 ≤ (2 * c₂ + 2) * (n + 1) ^ d₂ := by nlinarith
  have hpow : (c₂ * (n + 1) ^ d₂ + c₂ + 1) ^ d₁ ≤ ((2 * c₂ + 2) * (n + 1) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  have hrw : ((2 * c₂ + 2) * (n + 1) ^ d₂) ^ d₁ =
      (2 * c₂ + 2) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm d₂ d₁]
  rw [hrw] at hpow
  have hmul : c₁ * (c₂ * (n + 1) ^ d₂ + c₂ + 1) ^ d₁ ≤
      c₁ * ((2 * c₂ + 2) ^ d₁ * (n + 1) ^ (d₁ * d₂)) := Nat.mul_le_mul_left c₁ hpow
  have hmul2 : c₁ * ((2 * c₂ + 2) ^ d₁ * (n + 1) ^ (d₁ * d₂)) =
      c₁ * (2 * c₂ + 2) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by ring
  have hle1 : c₁ * (c₂ * (n + 1) ^ d₂ + c₂ + 1) ^ d₁ ≤
      (c₁ * (2 * c₂ + 2) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) := by
    have hstep : c₁ * (2 * c₂ + 2) ^ d₁ * (n + 1) ^ (d₁ * d₂) ≤
        (c₁ * (2 * c₂ + 2) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega
  omega

/-- Logarithmic upper bound on a polynomial value:
`Nat.log 2 (polyBound c d n + 1) ≤ d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1`. -/
theorem log_polyBound_succ_le (c d n : Nat) :
    Nat.log 2 (polyBound c d n + 1) ≤
      d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log_lt_iff_lt_pow (by omega) (Nat.succ_ne_zero _)]
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have h2 : (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt h1) d
  have h3 : (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d = 2 ^ (d * Nat.log 2 (n + 1) + d) := by
    rw [← pow_mul]; congr 1; ring
  have h4 : 2 * c + 2 < 2 ^ (Nat.log 2 (2 * c + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (2 * c + 2)
  have hp : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have h5 : polyBound c d n + 1 ≤ (2 * c + 2) * (n + 1) ^ d := by
    unfold polyBound; nlinarith
  have h6 : (2 * c + 2) * (n + 1) ^ d <
      2 ^ (Nat.log 2 (2 * c + 2) + 1) * 2 ^ (d * Nat.log 2 (n + 1) + d) := by
    have hmul1 : (2 * c + 2) * (n + 1) ^ d ≤
        (2 * c + 2) * 2 ^ (d * Nat.log 2 (n + 1) + d) :=
      Nat.mul_le_mul_left _ (h3 ▸ h2)
    have hmul2 : (2 * c + 2) * 2 ^ (d * Nat.log 2 (n + 1) + d) <
        2 ^ (Nat.log 2 (2 * c + 2) + 1) * 2 ^ (d * Nat.log 2 (n + 1) + d) :=
      Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega))
    omega
  have h7 : 2 ^ (Nat.log 2 (2 * c + 2) + 1) * 2 ^ (d * Nat.log 2 (n + 1) + d) ≤
      2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1 + 1) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    omega
  omega

/-- Binary bit-length of a natural number (`0` has length `0`; `i > 0` has length
`Nat.log 2 i + 1`). -/
def natBitsLen (i : Nat) : Nat :=
  if i = 0 then 0 else Nat.log 2 i + 1

/-- Canonical little-endian binary encoding of `i : Nat` with no trailing zeros. -/
def natBits (i : Nat) : Word :=
  (List.range (natBitsLen i)).map (Nat.testBit i)

/-- Fixed-width little-endian `m`-bit binary encoding of `idx : Nat`. -/
def toFixedBits (m idx : Nat) : Word :=
  (List.range m).map (Nat.testBit idx)

/-- Little-endian binary decoding of a bitstring into `Nat`. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Length of `toFixedBits m idx` is identically `m`. -/
@[simp] theorem toFixedBits_length (m idx : Nat) :
    (toFixedBits m idx).length = m := by
  simp [toFixedBits]

/-- Length of `natBits i` is identically `natBitsLen i`. -/
@[simp] theorem natBits_length (i : Nat) :
    (natBits i).length = natBitsLen i := by
  simp [natBits]

/-- `bitsToNat` distributes over appending a single bit at the high end. -/
theorem bitsToNat_append_singleton (bs : Word) (b : Bool) :
    bitsToNat (bs ++ [b]) = bitsToNat bs + (if b then 2 ^ bs.length else 0) := by
  induction bs with
  | nil => cases b <;> simp [bitsToNat]
  | cons a as ih =>
    simp only [List.cons_append, bitsToNat, List.length_cons, ih]
    cases a <;> cases b <;> simp [pow_succ] <;> ring

/-- Decoding `toFixedBits m idx` yields `idx % 2 ^ m`. -/
theorem bitsToNat_toFixedBits_mod (m idx : Nat) :
    bitsToNat (toFixedBits m idx) = idx % 2 ^ m := by
  induction m with
  | zero => simp [toFixedBits, bitsToNat, Nat.mod_one]
  | succ m ih =>
    unfold toFixedBits at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, bitsToNat_append_singleton,
      List.length_map, List.length_range, ih]
    have hdiv : idx % 2 ^ (m + 1) = idx % 2 ^ m + 2 ^ m * ((idx / 2 ^ m) % 2) := by
      have h1 : idx % (2 ^ m * 2) = idx % 2 ^ m + 2 ^ m * ((idx / 2 ^ m) % 2) := by
        rw [Nat.mod_mul]
      simpa [pow_succ] using h1
    rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ m) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Exact round-trip for fixed-width binary encoding when `idx < 2 ^ m`. -/
theorem bitsToNat_toFixedBits {m idx : Nat} (h : idx < 2 ^ m) :
    bitsToNat (toFixedBits m idx) = idx := by
  rw [bitsToNat_toFixedBits_mod, Nat.mod_eq_of_lt h]

/-- `toFixedBits m` is injective on `{0, ..., 2 ^ m - 1}`. -/
theorem toFixedBits_injective {m i j : Nat} (hi : i < 2 ^ m) (hj : j < 2 ^ m)
    (heq : toFixedBits m i = toFixedBits m j) : i = j := by
  have := congrArg bitsToNat heq
  rwa [bitsToNat_toFixedBits hi, bitsToNat_toFixedBits hj] at this

/-- Exact round-trip for canonical binary encoding: `bitsToNat (natBits i) = i`. -/
@[simp] theorem bitsToNat_natBits (i : Nat) :
    bitsToNat (natBits i) = i := by
  unfold natBits natBitsLen
  split_ifs with h0
  · subst h0; rfl
  · change bitsToNat (toFixedBits (Nat.log 2 i + 1) i) = i
    exact bitsToNat_toFixedBits (Nat.lt_pow_succ_log_self (by omega) i)

/-- `natBits` is injective on all of `Nat`. -/
theorem natBits_injective : Function.Injective natBits := by
  intro a b hab
  have := congrArg bitsToNat hab
  simpa using this

/-- `natBitsLen i ≤ i` for every `i : Nat`. -/
theorem natBitsLen_le (i : Nat) : natBitsLen i ≤ i := by
  unfold natBitsLen
  split_ifs with h0
  · omega
  · have hlt : Nat.log 2 i < i := Nat.log_lt_self 2 (by omega)
    omega

/-- `natBits i` has bit-length at most `i`. -/
theorem natBits_length_le (i : Nat) : (natBits i).length ≤ i := by
  rw [natBits_length]; exact natBitsLen_le i

/-- `natBitsLen (m + 1) = Nat.log 2 (m + 1) + 1`. -/
@[simp] theorem natBitsLen_succ (m : Nat) : natBitsLen (m + 1) = Nat.log 2 (m + 1) + 1 := by
  simp [natBitsLen]

/-- `natBitsLen i ≤ Nat.log 2 (i + 1) + 1` for every `i : Nat`. -/
theorem natBitsLen_le_log_succ (i : Nat) : natBitsLen i ≤ Nat.log 2 (i + 1) + 1 := by
  unfold natBitsLen
  split_ifs with h0
  · omega
  · have hmono : Nat.log 2 i ≤ Nat.log 2 (i + 1) := Nat.log_mono_right (Nat.le_succ i)
    omega

/-- Word-to-Boolean interpretation: `true` iff the word starts with `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Boolean-to-word encoding: `true ↦ [true]`, `false ↦ []`. -/
def boolToWord : Bool → Word
  | true => [true]
  | false => []

/-- Round-trip identity `wordToBool (boolToWord b) = b`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by
  cases b <;> rfl

/-- Length of `boolToWord b` is at most `1`. -/
theorem boolToWord_length_le (b : Bool) : (boolToWord b).length ≤ 1 := by
  cases b <;> simp [boolToWord]

/-- Bijection from `Nat` to `Word` via `natBits (idx + 1)` with its leading MSB dropped. -/
def natToWord (idx : Nat) : Word :=
  (natBits (idx + 1)).dropLast

/-- Inverse of `natToWord`: appends a sentinel `true` bit and decodes with `bitsToNat`. -/
def wordToNat (w : Word) : Nat :=
  bitsToNat (w ++ [true]) - 1

/-- `bitsToNat (w ++ [true])` lies in `[2 ^ w.length, 2 ^ (w.length + 1) - 1]`. -/
theorem bitsToNat_append_true_bounds (w : Word) :
    2 ^ w.length ≤ bitsToNat (w ++ [true]) ∧ bitsToNat (w ++ [true]) < 2 ^ (w.length + 1) := by
  rw [bitsToNat_append_singleton]
  simp only [↓reduceIte]
  have hlt : bitsToNat w < 2 ^ w.length := by
    induction w with
    | nil => simp [bitsToNat]
    | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, pow_succ]
      cases b <;> simp <;> omega
  rw [pow_succ]
  omega

/-- `natBits (bitsToNat (w ++ [true])) = w ++ [true]`. -/
theorem natBits_bitsToNat_append_true (w : Word) :
    natBits (bitsToNat (w ++ [true])) = w ++ [true] := by
  have hb := bitsToNat_append_true_bounds w
  have hpos : bitsToNat (w ++ [true]) ≠ 0 := by
    have : 0 < 2 ^ w.length := Nat.pow_pos (by omega)
    omega
  have hlog : Nat.log 2 (bitsToNat (w ++ [true])) = w.length := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) hpos).mpr hb.2)
    · exact (Nat.le_log_iff_pow_le (by omega) hpos).mpr hb.1
  have hlen : natBitsLen (bitsToNat (w ++ [true])) = w.length + 1 := by
    simp [natBitsLen, hpos, hlog]
  apply List.ext_getElem
  · simp [natBits, hlen]
  · intro i hi1 hi2
    have hi : i < w.length + 1 := by simpa [natBits, hlen] using hi1
    simp only [natBits, hlen, List.getElem_map, List.getElem_range]
    have htb : ∀ (u : Word) (j : Nat) (hj : j < u.length),
        (bitsToNat u).testBit j = u[j] := by
      intro u
      induction u with
      | nil => intro j hj; simp at hj
      | cons a as ih =>
        intro j hj
        cases j with
        | zero =>
          simp only [bitsToNat, Nat.testBit_zero, List.getElem_cons_zero]
          cases a <;> simp
        | succ j =>
          simp only [bitsToNat, Nat.testBit_succ, List.getElem_cons_succ]
          have hdiv : ((if a then 1 else 0) + 2 * bitsToNat as) / 2 = bitsToNat as := by
            cases a
            · simp
            · simp; omega
          rw [hdiv]
          exact ih j (by simpa using hj)
    exact htb (w ++ [true]) i (by simpa using hi)

/-- Exact round-trip `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat (w : Word) :
    natToWord (wordToNat w) = w := by
  unfold natToWord wordToNat
  have hb := bitsToNat_append_true_bounds w
  have hpos : 1 ≤ bitsToNat (w ++ [true]) := by
    have : 0 < 2 ^ w.length := Nat.pow_pos (by omega)
    omega
  rw [Nat.sub_add_cancel hpos, natBits_bitsToNat_append_true]
  simp [List.dropLast_append_of_ne_nil]

/-- Upper bound `wordToNat w < 2 ^ (w.length + 1)`. -/
theorem wordToNat_lt_pow (w : Word) :
    wordToNat w < 2 ^ (w.length + 1) := by
  unfold wordToNat
  have hb := bitsToNat_append_true_bounds w
  omega

/-- Encodes a single word into 2-bit-framed stream format (`[true, b]` per bit, terminated by
`[false]`). Parseable on the fly in two finite states without any length buffer. -/
def encodeStreamWord (w : Word) : Word :=
  w.flatMap (fun b => [true, b]) ++ [false]

/-- Encodes a list of words as the concatenation of their 2-bit-framed streams. -/
def encodeWordList (ws : List Word) : Word :=
  ws.flatMap encodeStreamWord

/-- Tail-recursive streaming decoder for `encodeWordList`. -/
def decodeWordListAux (acc : Word) : Word → List Word
  | [] => []
  | false :: rest => acc.reverse :: decodeWordListAux [] rest
  | true :: b :: rest => decodeWordListAux (b :: acc) rest
  | true :: [] => []

/-- Decodes a 2-bit-framed word stream back into a `List Word`. -/
def decodeWordList (raw : Word) : List Word :=
  decodeWordListAux [] raw

private theorem decodeWordListAux_encodeStreamWord (acc w rest : Word) :
    decodeWordListAux acc (encodeStreamWord w ++ rest) =
      (acc.reverse ++ w) :: decodeWordListAux [] rest := by
  induction w generalizing acc with
  | nil => simp [encodeStreamWord, decodeWordListAux]
  | cons b bs ih =>
    have hstep : encodeStreamWord (b :: bs) ++ rest =
        true :: b :: (encodeStreamWord bs ++ rest) := by
      simp [encodeStreamWord, List.append_assoc]
    rw [hstep, decodeWordListAux, ih (b :: acc)]
    simp [List.append_assoc]

/-- Exact round-trip for 2-bit-framed word-list encoding. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change decodeWordListAux [] (encodeStreamWord w ++ encodeWordList ws) = w :: ws
    rw [decodeWordListAux_encodeStreamWord]
    simpa [decodeWordList] using ih

/-- `encodeWordList` is homomorphic with respect to list append. -/
theorem encodeWordList_append (ws₁ ws₂ : List Word) :
    encodeWordList (ws₁ ++ ws₂) = encodeWordList ws₁ ++ encodeWordList ws₂ := by
  simp [encodeWordList, List.flatMap_append]

/-- Exact length of a single encoded stream word. -/
theorem encodeStreamWord_length (w : Word) :
    (encodeStreamWord w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [encodeStreamWord, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Upper bound on the encoded bit-length of a word list with bounded entry lengths. -/
theorem encodeWordList_length_le (M : Nat) (ws : List Word) (h : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, List.flatMap_cons, List.length_append, List.length_cons]
    have hw : (encodeStreamWord w).length ≤ 2 * M + 1 := by
      rw [encodeStreamWord_length]
      have := h w (List.mem_cons_self ..)
      omega
    have hws := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    calc (encodeStreamWord w).length + (encodeWordList ws).length
        ≤ (2 * M + 1) + ws.length * (2 * M + 1) := Nat.add_le_add hw hws
      _ = (ws.length + 1) * (2 * M + 1) := by ring

private theorem decodeWordListAux_length_le :
    ∀ (raw acc : Word), (decodeWordListAux acc raw).length ≤ raw.length
  | [], _ => by simp [decodeWordListAux]
  | false :: rest, acc => by
    simp only [decodeWordListAux, List.length_cons]
    have := decodeWordListAux_length_le rest []
    omega
  | true :: b :: rest, acc => by
    simp only [decodeWordListAux, List.length_cons]
    have := decodeWordListAux_length_le rest (b :: acc)
    omega
  | true :: [], _ => by simp [decodeWordListAux]

/-- The number of decoded words never exceeds the encoded bit-length. -/
theorem decodeWordList_length_le (raw : Word) :
    (decodeWordList raw).length ≤ raw.length :=
  decodeWordListAux_length_le raw []

private theorem mem_decodeWordListAux_length_le :
    ∀ (raw acc : Word) {q : Word}, q ∈ decodeWordListAux acc raw →
      q.length ≤ acc.length + raw.length
  | [], _, _, h => by simp [decodeWordListAux] at h
  | false :: rest, acc, q, h => by
    simp only [decodeWordListAux, List.mem_cons] at h
    rcases h with rfl | hmem
    · simp
    · have := mem_decodeWordListAux_length_le rest [] hmem
      simp only [List.length_nil, Nat.zero_add, List.length_cons] at this ⊢
      omega
  | true :: b :: rest, acc, q, h => by
    simp only [decodeWordListAux] at h
    have := mem_decodeWordListAux_length_le rest (b :: acc) h
    simp only [List.length_cons] at this ⊢
    omega
  | true :: [], _, _, h => by simp [decodeWordListAux] at h

/-- Every decoded word has length at most the raw encoded bit-length. -/
theorem mem_decodeWordList_length_le {raw q : Word} (hq : q ∈ decodeWordList raw) :
    q.length ≤ raw.length := by
  simpa using mem_decodeWordListAux_length_le raw [] hq

/-! ## Section 2: Concrete Logspace Register Machines & Configuration-Graph De-Adaptivization -/

/-- Register value modulus `2 ^ (d * Nat.log 2 (n + 1) + b)` for an `O(log n)`-bit register. -/
def regCap (d b n : Nat) : Nat :=
  2 ^ (d * Nat.log 2 (n + 1) + b)

/-- Every register modulus `regCap d b n` is strictly positive. -/
theorem regCap_pos (d b n : Nat) : 0 < regCap d b n :=
  Nat.pow_pos (by omega)

/-- Every `O(log n)`-bit register modulus is bounded by a fixed polynomial in `n + 1`. -/
theorem regCap_le_poly (d b n : Nat) : regCap d b n ≤ 2 ^ b * (n + 1) ^ d := by
  unfold regCap
  rw [pow_add, Nat.mul_comm d (Nat.log 2 (n + 1)), pow_mul, Nat.mul_comm _ (2 ^ b)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)

/-- Divisibility of register moduli whenever the exponent of the first is at most that of the
second. -/
theorem regCap_dvd_of_le {d₁ b₁ n₁ d₂ b₂ n₂ : Nat}
    (h : d₁ * Nat.log 2 (n₁ + 1) + b₁ ≤ d₂ * Nat.log 2 (n₂ + 1) + b₂) :
    regCap d₁ b₁ n₁ ∣ regCap d₂ b₂ n₂ :=
  Nat.pow_dvd_pow 2 h

/-- Primitive `O(log n)`-bit word operations executable by a logspace register machine. -/
inductive RegOp : Type where
  -- Integer addition `a + b` (modulo `regCap`).
  | add
  -- Truncated subtraction `a - b`.
  | sub
  -- Integer multiplication `a * b` (modulo `regCap`).
  | mul
  -- Integer floor division `a / b`.
  | div
  -- Integer remainder `a % b`.
  | mod
  -- Binary bit extraction `if a.testBit b then 1 else 0`.
  | testBit
  -- Binary bit-length `natBitsLen a`.
  | bitLen
  -- Power of two `2 ^ a` (modulo `regCap`).
  | pow2
  -- Floor base-2 logarithm `Nat.log 2 a`.
  | log2
  deriving DecidableEq

/-- Exact semantics of `RegOp` on natural numbers before modular reduction. -/
def evalRegOp : RegOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .testBit, a, b => if a.testBit b then 1 else 0
  | .bitLen, a, _ => natBitsLen a
  | .pow2, a, _ => 2 ^ a
  | .log2, a, _ => Nat.log 2 a

/-- Instruction set of a deterministic logspace register machine over arbitrary control-state type
`S` and `R` work registers, with a read-only input tape and a write-only output/oracle tape erased
on query. -/
inductive LogInstrS (S : Type) (R : Nat) : Type where
  -- Halt and output `reg[r] ≠ 0` (with current write-only buffer as transducer output).
  | halt (r : Fin R)
  -- Load constant `v` (modulo `regCap`) into register `r`.
  | loadConst (r : Fin R) (v : Nat) (next : S)
  -- Load the input length `|x|` (modulo `regCap`) into register `r`.
  | loadLen (r : Fin R) (next : S)
  -- Read bit `x[reg[rIdx]]` (`1` if `some true`, `0` otherwise) into `rDst`.
  | readInput (rDst rIdx : Fin R) (next : S)
  -- Apply primitive `O(log n)`-bit operation `op` to `(reg[rA], reg[rB])` into `rDst`.
  | binOp (op : RegOp) (rDst rA rB : Fin R) (next : S)
  -- Branch to `onZero` if `reg[r] = 0`, else to `onNonZero`.
  | branchZero (r : Fin R) (onZero onNonZero : S)
  -- Branch to `onLt` if `reg[rA] < reg[rB]`, else to `onGe`.
  | branchLt (rA rB : Fin R) (onLt onGe : S)
  -- Append bit `reg[r] ≠ 0` to the write-only output/oracle tape.
  | emitBit (r : Fin R) (next : S)
  -- Append constant literal bit `bit` to the write-only output/oracle tape (zero worktape bits).
  | emitConst (bit : Bool) (next : S)
  -- Query the oracle on the write-only oracle tape, store answer in `rDst`, and erase the tape.
  | queryOracle (rDst : Fin R) (next : S)
  deriving DecidableEq

/-- Canonical finite-index logspace instruction set over `Fin Q`. -/
abbrev LogInstr (Q R : Nat) := LogInstrS (Fin Q) R

/-- Maps control-state labels across a function `f : S₁ → S₂` inside a `LogInstrS`. -/
def LogInstrS.mapState {S₁ S₂ : Type} {R : Nat} (f : S₁ → S₂) :
    LogInstrS S₁ R → LogInstrS S₂ R
  | .halt r => .halt r
  | .loadConst r v next => .loadConst r v (f next)
  | .loadLen r next => .loadLen r (f next)
  | .readInput rDst rIdx next => .readInput rDst rIdx (f next)
  | .binOp op rDst rA rB next => .binOp op rDst rA rB (f next)
  | .branchZero r onZ onNZ => .branchZero r (f onZ) (f onNZ)
  | .branchLt rA rB onLt onGe => .branchLt rA rB (f onLt) (f onGe)
  | .emitBit r next => .emitBit r (f next)
  | .emitConst bit next => .emitConst bit (f next)
  | .queryOracle rDst next => .queryOracle rDst (f next)

/-- Concrete finite-control logspace register machine (`LLOracleMachine`).
On an input of length `n`, it uses `R` registers of `d * Nat.log 2 (n + 1) + b` bits each
(`O(log n)` total worktape bits), a read-only input tape, and a write-only output/oracle tape
erased immediately upon every `queryOracle` transition (Ladner–Lynch semantics). -/
structure LogMachine : Type where
  -- Number of finite control states.
  Q : Nat
  -- Positivity proof for `Q`.
  hQ : 0 < Q
  -- Number of `O(log n)`-bit work registers.
  R : Nat
  -- Positivity proof for `R`.
  hR : 0 < R
  -- Multiplicative logarithmic space factor per register.
  d : Nat
  -- Additive constant space bits per register.
  b : Nat
  -- Initial finite control state.
  init : Fin Q
  -- Finite control transition table.
  step : Fin Q → LogInstr Q R

/-- Alias emphasizing Ladner–Lynch logspace oracle-machine semantics (write-only erase-on-query
oracle tape). -/
abbrev LLOracleMachine := LogMachine

/-- A `LogMachine` is query-free iff none of its control states executes `queryOracle`. -/
def LogMachine.IsQueryFree (M : LogMachine) : Prop :=
  ∀ (q : Fin M.Q) (r : Fin M.R) (next : Fin M.Q), M.step q ≠ .queryOracle r next

/-- Ruzzo–Simon–Tompa (1984) logspace oracle machine: a Ladner–Lynch logspace oracle machine
whose write-only oracle query tape is capped at length `qC * Nat.log 2 (n + 1) + qB`. -/
structure RSTOracleMachine : Type where
  -- Underlying logspace oracle machine.
  base : LLOracleMachine
  -- Multiplicative logarithmic query-length constant.
  qC : Nat
  -- Additive constant query-length term.
  qB : Nat

/-- Logarithmic query-length cap `qC * Nat.log 2 (n + 1) + qB` of an `RSTOracleMachine`. -/
def rstQueryBound (qC qB n : Nat) : Nat :=
  qC * Nat.log 2 (n + 1) + qB

/-- Register file mapping `R` register indices to values in `Fin B`. -/
abbrev RegFile (R B : Nat) := Fin R → Fin B

/-- Worktape configuration of a `LogMachine` on input length `n` (excluding the write-only tape). -/
abbrev LogCfg (M : LogMachine) (n : Nat) := Fin M.Q × RegFile M.R (regCap M.d M.b n)

/-- Full execution state of a `LogMachine`: worktape configuration plus write-only buffer. -/
abbrev LogState (M : LogMachine) (n : Nat) := LogCfg M n × Word

/-- Total number of distinct worktape configurations of `M` on inputs of length `n`. -/
def cfgCount (M : LogMachine) (n : Nat) : Nat :=
  M.Q * (regCap M.d M.b n) ^ M.R

/-- `cfgCount M n` is strictly positive for every `M` and `n`. -/
theorem cfgCount_pos (M : LogMachine) (n : Nat) : 0 < cfgCount M n :=
  Nat.mul_pos M.hQ (Nat.pow_pos (regCap_pos M.d M.b n))

/-- Every `LogMachine` has polynomially many configurations `cfgCount M n ≤ C * (n + 1)^D + C`. -/
theorem cfgCount_poly (M : LogMachine) : PolyBounded (cfgCount M) := by
  refine ⟨M.Q * (2 ^ M.b) ^ M.R, M.d * M.R, fun n => ?_⟩
  unfold cfgCount polyBound
  have hcap : (regCap M.d M.b n) ^ M.R ≤ (2 ^ M.b) ^ M.R * (n + 1) ^ (M.d * M.R) := by
    have h1 := Nat.pow_le_pow_left (regCap_le_poly M.d M.b n) M.R
    rw [mul_pow, ← pow_mul (n + 1) M.d M.R] at h1
    exact h1
  have hmul : M.Q * (regCap M.d M.b n) ^ M.R ≤
      M.Q * ((2 ^ M.b) ^ M.R * (n + 1) ^ (M.d * M.R)) := Nat.mul_le_mul_left M.Q hcap
  have hrw : M.Q * ((2 ^ M.b) ^ M.R * (n + 1) ^ (M.d * M.R)) =
      M.Q * (2 ^ M.b) ^ M.R * (n + 1) ^ (M.d * M.R) := by ring
  omega

/-- Mixed-radix encoder for a register file `Fin R → Fin B` into `Fin (B ^ R)`. -/
def encodeRegFile : {R B : Nat} → (0 < B) → RegFile R B → Fin (B ^ R)
  | 0, _, _, _ => ⟨0, by simp⟩
  | k + 1, B, hB, regs =>
    let tail := encodeRegFile (R := k) hB (fun i => regs i.succ)
    ⟨(regs 0).val + B * tail.val, by
      have h0 : (regs 0).val < B := (regs 0).isLt
      have ht : tail.val < B ^ k := tail.isLt
      have h1 : (regs 0).val + B * tail.val < B + B * tail.val := Nat.add_lt_add_right h0 _
      have h2 : B + B * tail.val = B * (tail.val + 1) := by ring
      have h3 : B * (tail.val + 1) ≤ B * B ^ k := Nat.mul_le_mul_left B ht
      have h4 : B * B ^ k = B ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      omega⟩

/-- Mixed-radix decoder from `Fin (B ^ R)` back to `Fin R → Fin B`. -/
def decodeRegFile : {R B : Nat} → (0 < B) → Fin (B ^ R) → RegFile R B
  | 0, _, _, _, i => i.elim0
  | k + 1, B, hB, c, i =>
    Fin.cases
      ⟨c.val % B, Nat.mod_lt c.val hB⟩
      (fun j =>
        decodeRegFile (R := k) hB ⟨c.val / B, by
          have hc : c.val < B ^ k * B := by simpa [pow_succ] using c.isLt
          exact (Nat.div_lt_iff_lt_mul hB).mpr hc⟩ j)
      i

/-- `decodeRegFile` is a left inverse to `encodeRegFile`. -/
theorem decodeRegFile_encodeRegFile :
    ∀ {R B : Nat} (hB : 0 < B) (regs : RegFile R B),
      decodeRegFile hB (encodeRegFile hB regs) = regs
  | 0, _, _, regs => funext fun i => i.elim0
  | k + 1, B, hB, regs => by
    funext i
    refine Fin.cases ?_ ?_ i
    · apply Fin.ext
      simp only [decodeRegFile, encodeRegFile, Fin.cases_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (regs 0).isLt]
    · intro j
      simp only [decodeRegFile, encodeRegFile, Fin.cases_succ]
      have hdiv : ((regs 0).val + B * (encodeRegFile hB (fun x => regs x.succ)).val) / B =
          (encodeRegFile hB (fun x => regs x.succ)).val := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (regs 0).isLt, Nat.zero_add]
      have hlt : ((regs 0).val + B * (encodeRegFile hB (fun x => regs x.succ)).val) / B < B ^ k := by
        rw [hdiv]; exact (encodeRegFile hB (fun x => regs x.succ)).isLt
      have hfin : (⟨((regs 0).val + B * (encodeRegFile hB (fun x => regs x.succ)).val) / B, hlt⟩ :
          Fin (B ^ k)) = encodeRegFile hB (fun x => regs x.succ) := Fin.ext hdiv
      rw [hfin]
      exact congrFun (decodeRegFile_encodeRegFile hB (fun x => regs x.succ)) j

/-- `encodeRegFile` is a left inverse to `decodeRegFile`. -/
theorem encodeRegFile_decodeRegFile :
    ∀ {R B : Nat} (hB : 0 < B) (c : Fin (B ^ R)),
      encodeRegFile hB (decodeRegFile hB c) = c
  | 0, _, _, c => Fin.ext (by
      have hc : c.val < 1 := by simpa using c.isLt
      simp only [encodeRegFile]
      omega)
  | k + 1, B, hB, c => by
    apply Fin.ext
    simp only [encodeRegFile]
    have hlt : c.val / B < B ^ k := by
      have hc : c.val < B ^ k * B := by simpa [pow_succ] using c.isLt
      exact (Nat.div_lt_iff_lt_mul hB).mpr hc
    have hsub : (fun i : Fin k => decodeRegFile hB c i.succ) =
        decodeRegFile hB ⟨c.val / B, hlt⟩ := by
      funext j; simp [decodeRegFile]
    rw [hsub, encodeRegFile_decodeRegFile]
    simp only [decodeRegFile, Fin.cases_zero]
    rw [Nat.add_comm, Nat.div_add_mod]

/-- Canonical bijection encoding a `LogCfg M n` into `Fin (cfgCount M n)`. -/
def encodeCfg (M : LogMachine) (n : Nat) (cfg : LogCfg M n) : Fin (cfgCount M n) :=
  let rf := encodeRegFile (regCap_pos M.d M.b n) cfg.2
  ⟨cfg.1.val + M.Q * rf.val, by
    unfold cfgCount
    have hq : cfg.1.val < M.Q := cfg.1.isLt
    have hr : rf.val < (regCap M.d M.b n) ^ M.R := rf.isLt
    have h1 : cfg.1.val + M.Q * rf.val < M.Q + M.Q * rf.val := Nat.add_lt_add_right hq _
    have h2 : M.Q + M.Q * rf.val = M.Q * (rf.val + 1) := by ring
    have h3 : M.Q * (rf.val + 1) ≤ M.Q * (regCap M.d M.b n) ^ M.R := Nat.mul_le_mul_left M.Q hr
    omega⟩

/-- Canonical decoder from `Fin (cfgCount M n)` back to `LogCfg M n`. -/
def decodeCfg (M : LogMachine) (n : Nat) (c : Fin (cfgCount M n)) : LogCfg M n :=
  (⟨c.val % M.Q, Nat.mod_lt c.val M.hQ⟩,
   decodeRegFile (regCap_pos M.d M.b n) ⟨c.val / M.Q, by
     have hc : c.val < M.Q * (regCap M.d M.b n) ^ M.R := c.isLt
     exact (Nat.div_lt_iff_lt_mul M.hQ).mpr (by rwa [Nat.mul_comm])⟩)

/-- `decodeCfg` is a left inverse to `encodeCfg`. -/
@[simp] theorem decodeCfg_encodeCfg (M : LogMachine) (n : Nat) (cfg : LogCfg M n) :
    decodeCfg M n (encodeCfg M n cfg) = cfg := by
  rcases cfg with ⟨q, regs⟩
  apply Prod.ext
  · apply Fin.ext
    simp only [decodeCfg, encodeCfg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  · simp only [decodeCfg, encodeCfg]
    have hdiv : (q.val + M.Q * (encodeRegFile (regCap_pos M.d M.b n) regs).val) / M.Q =
        (encodeRegFile (regCap_pos M.d M.b n) regs).val := by
      rw [Nat.add_mul_div_left _ _ M.hQ, Nat.div_eq_of_lt q.isLt, Nat.zero_add]
    have hlt : (q.val + M.Q * (encodeRegFile (regCap_pos M.d M.b n) regs).val) / M.Q <
        (regCap M.d M.b n) ^ M.R := by
      rw [hdiv]; exact (encodeRegFile (regCap_pos M.d M.b n) regs).isLt
    have hfin : (⟨(q.val + M.Q * (encodeRegFile (regCap_pos M.d M.b n) regs).val) / M.Q, hlt⟩ :
          Fin ((regCap M.d M.b n) ^ M.R)) =
        encodeRegFile (regCap_pos M.d M.b n) regs := Fin.ext hdiv
    rw [hfin]
    exact decodeRegFile_encodeRegFile (regCap_pos M.d M.b n) regs

/-- `encodeCfg` is a left inverse to `decodeCfg`. -/
@[simp] theorem encodeCfg_decodeCfg (M : LogMachine) (n : Nat) (c : Fin (cfgCount M n)) :
    encodeCfg M n (decodeCfg M n c) = c := by
  apply Fin.ext
  simp only [encodeCfg, decodeCfg, encodeRegFile_decodeRegFile]
  rw [Nat.add_comm, Nat.div_add_mod]

/-- Initial configuration of `M` on inputs of length `n`: control state `M.init`, all registers `0`. -/
def initCfg (M : LogMachine) (n : Nat) : LogCfg M n :=
  (M.init, fun _ => ⟨0, regCap_pos M.d M.b n⟩)

/-- Updates register `r` to `v % B` in register file `regs`. -/
def setReg {R B : Nat} (hB : 0 < B) (regs : RegFile R B) (r : Fin R) (v : Nat) : RegFile R B :=
  fun i => if i = r then ⟨v % B, Nat.mod_lt v hB⟩ else regs i

/-- Outcome of a single local-transition classification of a `LogMachine` configuration,
completely independent of the write-only buffer and any oracle. -/
inductive LocalAction (M : LogMachine) (n : Nat) : Type where
  -- Halt with Boolean answer `ans`.
  | halt (ans : Bool)
  -- Execute `queryOracle rDst next` with continuation configurations `(cfgYes, cfgNo)`.
  | query (cfgYes cfgNo : LogCfg M n)
  -- Take a purely local step to `nextCfg`, optionally emitting a single bit `emitted?`.
  | localStep (nextCfg : LogCfg M n) (emitted? : Option Bool)

/-- Classifies the single step of `M` at configuration `cfg` on input `x` without touching the
write-only buffer or any oracle. -/
def classifyStep (M : LogMachine) (x : Word) (cfg : LogCfg M x.length) :
    LocalAction M x.length :=
  let hB := regCap_pos M.d M.b x.length
  let regs := cfg.2
  match M.step cfg.1 with
  | .halt r => .halt (decide ((regs r).val ≠ 0))
  | .queryOracle rDst next =>
    .query (next, setReg hB regs rDst 1) (next, setReg hB regs rDst 0)
  | .emitBit r next =>
    .localStep (next, regs) (some (decide ((regs r).val ≠ 0)))
  | .emitConst bit next =>
    .localStep (next, regs) (some bit)
  | .loadConst r v next => .localStep (next, setReg hB regs r v) none
  | .loadLen r next => .localStep (next, setReg hB regs r x.length) none
  | .readInput rDst rIdx next =>
    let bit := match listGet? x (regs rIdx).val with | some true => 1 | _ => 0
    .localStep (next, setReg hB regs rDst bit) none
  | .binOp op rDst rA rB next =>
    .localStep (next, setReg hB regs rDst (evalRegOp op (regs rA).val (regs rB).val)) none
  | .branchZero r onZ onNZ =>
    .localStep ((if (regs r).val = 0 then onZ else onNZ), regs) none
  | .branchLt rA rB onLt onGe =>
    .localStep ((if (regs rA).val < (regs rB).val then onLt else onGe), regs) none

/-- Appends an optional emitted bit to `buf`, respecting an optional RST length cap `qCap`. -/
def appendBuf (qCap : Option Nat) (buf : Word) : Option Bool → Word
  | none => buf
  | some b =>
    match qCap with
    | none => buf ++ [b]
    | some cap => if buf.length < cap then buf ++ [b] else buf

/-- Unified single-step transition of `M` with optional query-length cap `qCap` (`none` for
Ladner–Lynch, `some (rstQueryBound qC qB |x|)` for Ruzzo–Simon–Tompa). -/
def stepLog (qCap : Option Nat) (O : Word → Bool) (M : LogMachine) (x : Word)
    (st : LogState M x.length) : Sum Bool (LogState M x.length) :=
  match classifyStep M x st.1 with
  | .halt ans => .inl ans
  | .query cfgYes cfgNo => .inr (if O st.2 then cfgYes else cfgNo, [])
  | .localStep nextCfg em? => .inr (nextCfg, appendBuf qCap st.2 em?)

/-- Unified multi-step execution of `stepLog` for at most `steps` transitions. -/
def runStepsLog (qCap : Option Nat) (O : Word → Bool) (M : LogMachine) (x : Word) :
    Nat → LogState M x.length → Option (Bool × Word)
  | 0, _ => none
  | k + 1, st =>
    match stepLog qCap O M x st with
    | .inl ans => some (ans, st.2)
    | .inr st' => runStepsLog qCap O M x k st'

/-- Ladner–Lynch multi-step execution (`qCap = none`). -/
abbrev runStepsLL (O : Word → Bool) (M : LogMachine) (x : Word) :=
  runStepsLog none O M x

/-- Ruzzo–Simon–Tompa multi-step execution (`qCap = some (rstQueryBound M.qC M.qB x.length)`). -/
abbrev runStepsRST (O : Word → Bool) (M : RSTOracleMachine) (x : Word) :=
  runStepsLog (some (rstQueryBound M.qC M.qB x.length)) O M.base x

/-- Monotonicity of `runStepsLog` in the step budget. -/
theorem runStepsLog_mono {qCap : Option Nat} {O : Word → Bool} {M : LogMachine} {x : Word}
    {k₁ k₂ : Nat} {st : LogState M x.length} {res : Bool × Word}
    (h : runStepsLog qCap O M x k₁ st = some res) (hle : k₁ ≤ k₂) :
    runStepsLog qCap O M x k₂ st = some res := by
  induction k₁ generalizing k₂ st with
  | zero => simp [runStepsLog] at h
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [runStepsLog] at h ⊢
      cases hs : stepLog qCap O M x st with
      | inl ans => simpa [hs] using h
      | inr st' => simp only [hs] at h; exact ih h (by omega)

/-- Output buffer length grows by at most `1` per step in `appendBuf`. -/
theorem appendBuf_length_le (qCap : Option Nat) (buf : Word) (em? : Option Bool) :
    (appendBuf qCap buf em?).length ≤ buf.length + 1 := by
  cases em? with
  | none => simp [appendBuf]
  | some b =>
    cases qCap with
    | none => simp [appendBuf]
    | some cap =>
      simp only [appendBuf]
      split_ifs <;> simp

/-- `appendBuf (some cap)` preserves the invariant `buf.length ≤ cap`. -/
theorem appendBuf_cap_le (cap : Nat) (buf : Word) (em? : Option Bool) (h : buf.length ≤ cap) :
    (appendBuf (some cap) buf em?).length ≤ cap := by
  cases em? with
  | none => simpa [appendBuf] using h
  | some b =>
    simp only [appendBuf]
    split_ifs with hlt
    · simp; omega
    · exact h

/-- Output length of `runStepsLog` within `k` steps is bounded by `st.2.length + k`. -/
theorem runStepsLog_out_len_le (qCap : Option Nat) (O : Word → Bool) (M : LogMachine) (x : Word) :
    ∀ (k : Nat) (st : LogState M x.length) {ans : Bool} {out : Word},
      runStepsLog qCap O M x k st = some (ans, out) → out.length ≤ st.2.length + k
  | 0, _, _, _, h => by simp [runStepsLog] at h
  | k + 1, st, ans, out, h => by
    simp only [runStepsLog, stepLog] at h
    cases hc : classifyStep M x st.1 with
    | halt a =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; omega
    | query cY cN =>
      simp only [hc] at h
      have := runStepsLog_out_len_le qCap O M x k _ h
      dsimp at this; omega
    | localStep nextCfg em? =>
      simp only [hc] at h
      have := runStepsLog_out_len_le qCap O M x k _ h
      have ha := appendBuf_length_le qCap st.2 em?
      dsimp at this; omega

/-- Generic deterministic transition iterator on `Fin N`. -/
def iterSum {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N)) : Nat → Fin N → Option β
  | 0, _ => none
  | k + 1, a =>
    match f a with
    | .inl b => some b
    | .inr a' => iterSum f k a'

/-- Monotonicity of `iterSum` in the step budget. -/
theorem iterSum_mono {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N))
    {k₁ k₂ : Nat} {a : Fin N} {b : β} (h : iterSum f k₁ a = some b) (hle : k₁ ≤ k₂) :
    iterSum f k₂ a = some b := by
  induction k₁ generalizing k₂ a with
  | zero => simp [iterSum] at h
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [iterSum] at h ⊢
      cases hf : f a with
      | inl ans => simpa [hf] using h
      | inr a' => simp only [hf] at h; exact ih h (by omega)

private def iterTrace {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N)) : Nat → Fin N → Fin N
  | 0, a => a
  | k + 1, a => match f a with | .inl _ => a | .inr a' => iterTrace f k a'

private theorem iterTrace_step_of_none {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N)) :
    ∀ (k : Nat) (a : Fin N), iterSum f k a = none →
      ∀ j, j < k → ∃ a', f (iterTrace f j a) = .inr a' ∧ iterTrace f (j + 1) a = a'
  | 0, _, _, _, hj => by omega
  | k + 1, a, hnone, j, hj => by
    simp only [iterSum] at hnone
    cases hf : f a with
    | inl b => simp [hf] at hnone
    | inr a' =>
      simp only [hf] at hnone
      cases j with
      | zero => exact ⟨a', hf, by simp [iterTrace, hf]⟩
      | succ j =>
        obtain ⟨a'', ha'', hnext⟩ := iterTrace_step_of_none f k a' hnone j (by omega)
        exact ⟨a'', by simpa [iterTrace, hf] using ha'', by simpa [iterTrace, hf] using hnext⟩

private theorem iterTrace_succ_eq {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N)) :
    ∀ (s : Nat) (z : Fin N), iterTrace f (s + 1) z = iterTrace f 1 (iterTrace f s z)
  | 0, _ => rfl
  | s + 1, z => by
    simp only [iterTrace]
    cases hf : f z with
    | inl _ => simp [hf]
    | inr z' => exact iterTrace_succ_eq f s z'

private theorem iterTrace_add {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N)) (p : Nat) :
    ∀ (q : Nat) (z : Fin N), iterTrace f (p + q) z = iterTrace f q (iterTrace f p z)
  | 0, _ => rfl
  | q + 1, z => by
    rw [← Nat.add_assoc, iterTrace_succ_eq, iterTrace_add f p q z, ← iterTrace_succ_eq]

private theorem iterSum_none_of_cycle {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N))
    {a : Fin N} {i d : Nat} (hd : 0 < d)
    (hsteps : ∀ j, j < i + d → ∃ a', f (iterTrace f j a) = .inr a' ∧ iterTrace f (j + 1) a = a')
    (hcyc : iterTrace f i a = iterTrace f (i + d) a) :
    ∀ T : Nat, iterSum f T a = none := by
  have hper : ∀ k : Nat, iterTrace f (i + k) a = iterTrace f (i + k % d) a := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hkd : k < d
      · rw [Nat.mod_eq_of_lt hkd]
      · have hsub : i + k = (i + d) + (k - d) := by omega
        rw [hsub, iterTrace_add f (i + d) (k - d), ← hcyc, ← iterTrace_add f i (k - d)]
        rw [ih (k - d) (by omega)]
        have hmodEq : (k - d) % d = k % d := by
          have := Nat.mod_eq_sub_mod (by omega : d ≤ k); omega
        rw [hmodEq]
  have hall : ∀ m : Nat, ∃ a', f (iterTrace f m a) = .inr a' ∧ iterTrace f (m + 1) a = a' := by
    intro m
    by_cases hlt : m < i + d
    · exact hsteps m hlt
    · have hm : m = i + (m - i) := by omega
      have heq : iterTrace f m a = iterTrace f (i + (m - i) % d) a := by
        conv_lhs => rw [hm]
        exact hper (m - i)
      obtain ⟨a', hf, hnext⟩ := hsteps (i + (m - i) % d) (by have := Nat.mod_lt (m - i) hd; omega)
      refine ⟨a', by rwa [heq], ?_⟩
      rw [iterTrace_succ_eq, heq, ← iterTrace_succ_eq, hnext]
  have haux : ∀ T m : Nat, iterSum f T (iterTrace f m a) = none := by
    intro T
    induction T with
    | zero => intro _; rfl
    | succ T ih =>
      intro m
      obtain ⟨a', hf, hnext⟩ := hall m
      simp only [iterSum, hf]
      rw [← hnext]
      exact ih (m + 1)
  intro T; exact haux T 0

/-- **Generic Finite-State Pigeonhole Cycle Theorem:** if a deterministic transition function
`f : Fin N → Sum β (Fin N)` halts from `a` in any number of steps `T`, then it already halts
within at most `N` steps with the exact same answer. -/
theorem iterSum_compress {N : Nat} {β : Type} (f : Fin N → Sum β (Fin N))
    {T : Nat} {a : Fin N} {b : β} (h : iterSum f T a = some b) :
    iterSum f N a = some b := by
  by_contra hne
  cases hN : iterSum f N a with
  | some b' =>
    rcases Nat.le_total T N with hle | hle
    · have := iterSum_mono f h hle; rw [hN] at this; exact hne (by simpa using this.symm ▸ hN)
    · have := iterSum_mono f hN hle; rw [h] at this; exact hne (by simpa using this ▸ hN)
  | none =>
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    let g : Fin (N + 1) → Fin N := fun j => iterTrace f j.val a
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h1 | h1
    · have hcyc : iterTrace f u.val a = iterTrace f (u.val + (v.val - u.val)) a := by
        simpa [g, Nat.add_sub_cancel' (Nat.le_of_lt h1)] using heq
      have hnone := iterSum_none_of_cycle f (a := a) (i := u.val) (d := v.val - u.val) (by omega)
        (fun j hj => iterTrace_step_of_none f N a hN j (by omega)) hcyc T
      rw [h] at hnone; cases hnone
    · have hcyc : iterTrace f v.val a = iterTrace f (v.val + (u.val - v.val)) a := by
        simpa [g, Nat.add_sub_cancel' (Nat.le_of_lt h1)] using heq.symm
      have hnone := iterSum_none_of_cycle f (a := a) (i := v.val) (d := u.val - v.val) (by omega)
        (fun j hj => iterTrace_step_of_none f N a hN j (by omega)) hcyc T
      rw [h] at hnone; cases hnone

/-- Outcome of tracing a `LogMachine` locally (without oracle queries) from a single
configuration `c ∈ Fin (cfgCount M |x|)`. -/
inductive TraceOutcome (N : Nat) : Type where
  -- The machine halts with Boolean answer `ans` without issuing an oracle query.
  | halt (ans : Bool)
  -- The machine reaches `queryOracle` with deterministic write-only query `q`, branching to
  -- `cYes` if the oracle accepts `q` and `cNo` otherwise.
  | query (q : Word) (cYes cNo : Fin N)
  -- The machine does not halt or query within `N` local steps (infinite local cycle).
  | loop
  deriving DecidableEq

/-- Unified deterministic local tracer for a `LogMachine` with optional query-length cap `qCap`,
completely independent of any oracle. -/
def traceLocalAux (qCap : Option Nat) (M : LogMachine) (x : Word) :
    Nat → LogCfg M x.length → Word → TraceOutcome (cfgCount M x.length)
  | 0, _, _ => .loop
  | k + 1, cfg, acc =>
    match classifyStep M x cfg with
    | .halt ans => .halt ans
    | .query cfgYes cfgNo =>
      .query acc (encodeCfg M x.length cfgYes) (encodeCfg M x.length cfgNo)
    | .localStep nextCfg em? =>
      traceLocalAux qCap M x k nextCfg (appendBuf qCap acc em?)

/-- Configuration-graph entry `traceFrom M x c` for a Ladner–Lynch logspace oracle machine. -/
def traceFrom (M : LLOracleMachine) (x : Word) (c : Fin (cfgCount M x.length)) :
    TraceOutcome (cfgCount M x.length) :=
  traceLocalAux none M x (cfgCount M x.length) (decodeCfg M x.length c) []

/-- Configuration-graph entry `traceFromRST M x c` for an RST logspace oracle machine. -/
def traceFromRST (M : RSTOracleMachine) (x : Word) (c : Fin (cfgCount M.base x.length)) :
    TraceOutcome (cfgCount M.base x.length) :=
  traceLocalAux (some (rstQueryBound M.qC M.qB x.length)) M.base x
    (cfgCount M.base x.length) (decodeCfg M.base x.length c) []

/-- Every query emitted by `traceLocalAux` within `k` steps has length at most `acc.length + k`. -/
theorem traceLocalAux_query_len_le (qCap : Option Nat) (M : LogMachine) (x : Word) :
    ∀ (k : Nat) (cfg : LogCfg M x.length) (acc q : Word) {cY cN},
      traceLocalAux qCap M x k cfg acc = .query q cY cN → q.length ≤ acc.length + k
  | 0, _, _, _, _, _, h => by simp [traceLocalAux] at h
  | k + 1, cfg, acc, q, cY, cN, h => by
    simp only [traceLocalAux] at h
    cases hc : classifyStep M x cfg with
    | halt _ => simp [hc] at h
    | query cYes cNo =>
      simp only [hc, TraceOutcome.query.injEq] at h
      rcases h with ⟨rfl, _, _⟩; omega
    | localStep nextCfg em? =>
      simp only [hc] at h
      have h1 := traceLocalAux_query_len_le qCap M x k nextCfg _ q h
      have h2 := appendBuf_length_le qCap acc em?
      omega

/-- Every query emitted by `traceLocalAux (some cap)` respects the RST cap `cap`. -/
theorem traceLocalAux_cap_le (cap : Nat) (M : LogMachine) (x : Word) :
    ∀ (k : Nat) (cfg : LogCfg M x.length) (acc q : Word) {cY cN},
      acc.length ≤ cap →
      traceLocalAux (some cap) M x k cfg acc = .query q cY cN → q.length ≤ cap
  | 0, _, _, _, _, _, _, h => by simp [traceLocalAux] at h
  | k + 1, cfg, acc, q, cY, cN, hacc, h => by
    simp only [traceLocalAux] at h
    cases hc : classifyStep M x cfg with
    | halt _ => simp [hc] at h
    | query _ _ =>
      simp only [hc, TraceOutcome.query.injEq] at h
      rcases h with ⟨rfl, _, _⟩; exact hacc
    | localStep nextCfg em? =>
      simp only [hc] at h
      exact traceLocalAux_cap_le cap M x k nextCfg _ q (appendBuf_cap_le cap acc em? hacc) h

/-- Every query emitted by `traceFrom M x c` has length at most `cfgCount M x.length`. -/
theorem traceFrom_query_len_le (M : LLOracleMachine) (x : Word) (c : Fin (cfgCount M x.length))
    {q : Word} {cY cN} (h : traceFrom M x c = .query q cY cN) :
    q.length ≤ cfgCount M x.length := by
  simpa using traceLocalAux_query_len_le none M x (cfgCount M x.length)
    (decodeCfg M x.length c) [] q h

/-- Every query emitted by `traceFromRST M x c` satisfies both the configuration-count bound
and the logarithmic RST length cap `rstQueryBound M.qC M.qB x.length`. -/
theorem traceFromRST_query_len_le (M : RSTOracleMachine) (x : Word)
    (c : Fin (cfgCount M.base x.length)) {q : Word} {cY cN}
    (h : traceFromRST M x c = .query q cY cN) :
    q.length ≤ cfgCount M.base x.length ∧ q.length ≤ rstQueryBound M.qC M.qB x.length := by
  refine ⟨?_, ?_⟩
  · have h1 := traceLocalAux_query_len_le (some (rstQueryBound M.qC M.qB x.length)) M.base x
      (cfgCount M.base x.length) (decodeCfg M.base x.length c) [] q h
    simpa using h1
  · exact traceLocalAux_cap_le (rstQueryBound M.qC M.qB x.length) M.base x
      (cfgCount M.base x.length) (decodeCfg M.base x.length c) [] q (Nat.zero_le _) h

private def localStepFin (M : LogMachine) (x : Word) (c : Fin (cfgCount M x.length)) :
    Sum Unit (Fin (cfgCount M x.length)) :=
  match classifyStep M x (decodeCfg M x.length c) with
  | .halt _ => .inl ()
  | .query _ _ => .inl ()
  | .localStep nextCfg _ => .inr (encodeCfg M x.length nextCfg)

private theorem traceLocalAux_mono (qCap : Option Nat) (M : LogMachine) (x : Word) :
    ∀ {k₁ k₂ : Nat} {cfg : LogCfg M x.length} {acc : Word}
      {out : TraceOutcome (cfgCount M x.length)},
      out ≠ .loop → traceLocalAux qCap M x k₁ cfg acc = out → k₁ ≤ k₂ →
      traceLocalAux qCap M x k₂ cfg acc = out
  | 0, _, _, _, _, hne, h, _ => by simp [traceLocalAux] at h; exact absurd h.symm hne
  | k₁ + 1, k₂, cfg, acc, out, hne, h, hle => by
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [traceLocalAux] at h ⊢
      cases hc : classifyStep M x cfg with
      | halt _ => simpa [hc] using h
      | query _ _ => simpa [hc] using h
      | localStep nextCfg em? =>
        simp only [hc] at h; exact traceLocalAux_mono qCap M x hne h (by omega)

private theorem traceLocalAux_eq_loop_iff_iterSum_none (qCap : Option Nat) (M : LogMachine)
    (x : Word) :
    ∀ (k : Nat) (cfg : LogCfg M x.length) (acc : Word),
      traceLocalAux qCap M x k cfg acc = .loop ↔
        iterSum (localStepFin M x) k (encodeCfg M x.length cfg) = none
  | 0, _, _ => by simp [traceLocalAux, iterSum]
  | k + 1, cfg, acc => by
    simp only [traceLocalAux, iterSum, localStepFin, decodeCfg_encodeCfg]
    cases hc : classifyStep M x cfg with
    | halt _ => simp
    | query _ _ => simp
    | localStep nextCfg em? =>
      exact traceLocalAux_eq_loop_iff_iterSum_none qCap M x k nextCfg _

private theorem traceLocalAux_compress (qCap : Option Nat) (M : LogMachine) (x : Word)
    {k : Nat} {cfg : LogCfg M x.length} {acc : Word}
    {out : TraceOutcome (cfgCount M x.length)}
    (hne : out ≠ .loop) (h : traceLocalAux qCap M x k cfg acc = out) :
    traceLocalAux qCap M x (cfgCount M x.length) cfg acc = out := by
  have hnotNone : iterSum (localStepFin M x) k (encodeCfg M x.length cfg) ≠ none := by
    intro hnone
    have hloop := (traceLocalAux_eq_loop_iff_iterSum_none qCap M x k cfg acc).mpr hnone
    exact hne (h.symm.trans hloop)
  cases hsome : iterSum (localStepFin M x) k (encodeCfg M x.length cfg) with
  | none => exact absurd hsome hnotNone
  | some u =>
    have hcomp := iterSum_compress (localStepFin M x) hsome
    have hnotLoop : traceLocalAux qCap M x (cfgCount M x.length) cfg acc ≠ .loop := by
      intro hloop
      have hnone := (traceLocalAux_eq_loop_iff_iterSum_none qCap M x _ cfg acc).mp hloop
      rw [hcomp] at hnone; cases hnone
    rcases Nat.le_total k (cfgCount M x.length) with hle | hle
    · exact traceLocalAux_mono qCap M x hne h hle
    · have := traceLocalAux_mono qCap M x hnotLoop rfl hle
      rw [h] at this; exact this.symm

/-- Unified macro-step functional graph induced by `traceLocalAux qCap M x` with oracle `O`. -/
def macroStepLog (qCap : Option Nat) (O : Word → Bool) (M : LogMachine) (x : Word)
    (c : Fin (cfgCount M x.length)) : Sum Bool (Fin (cfgCount M x.length)) :=
  match traceLocalAux qCap M x (cfgCount M x.length) (decodeCfg M x.length c) [] with
  | .halt ans => .inl ans
  | .query q cYes cNo => .inr (if O q then cYes else cNo)
  | .loop => .inr c

private theorem runStepsLog_to_macro_aux (qCap : Option Nat) (O : Word → Bool) (M : LogMachine)
    (x : Word) :
    ∀ (T : Nat) (cfg : LogCfg M x.length) (buf : Word) {ans : Bool} {out : Word},
      runStepsLog qCap O M x T (cfg, buf) = some (ans, out) →
      ∃ k ≤ T,
        (traceLocalAux qCap M x k cfg buf = .halt ans) ∨
        (∃ q cYes cNo T', T' < T ∧
          traceLocalAux qCap M x k cfg buf = .query q cYes cNo ∧
          runStepsLog qCap O M x T'
            (decodeCfg M x.length (if O q then cYes else cNo), []) = some (ans, out))
  | 0, _, _, _, _, h => by simp [runStepsLog] at h
  | T + 1, cfg, buf, ans, out, h => by
    simp only [runStepsLog, stepLog] at h
    cases hc : classifyStep M x cfg with
    | halt a =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨1, by omega, Or.inl (by simp [traceLocalAux, hc, h.1])⟩
    | query cfgYes cfgNo =>
      simp only [hc] at h
      let cY := encodeCfg M x.length cfgYes
      let cN := encodeCfg M x.length cfgNo
      refine ⟨1, by omega, Or.inr ⟨buf, cY, cN, T, by omega,
        by simp [traceLocalAux, hc, cY, cN], ?_⟩⟩
      cases hO : O buf with
      | true => simpa [hO, cY, decodeCfg_encodeCfg] using h
      | false => simpa [hO, cN, decodeCfg_encodeCfg] using h
    | localStep nextCfg em? =>
      simp only [hc] at h
      obtain ⟨k, hk, hdisj⟩ := runStepsLog_to_macro_aux qCap O M x T nextCfg _ h
      refine ⟨k + 1, by omega, ?_⟩
      rcases hdisj with hh | ⟨q, cY, cN, T', hT', hq, hr⟩
      · exact Or.inl (by simpa [traceLocalAux, hc] using hh)
      · exact Or.inr ⟨q, cY, cN, T', by omega, by simpa [traceLocalAux, hc] using hq, hr⟩

/-- Any halting `runStepsLog` computation compresses into a halting macro-step path of length
at most `cfgCount M x.length`. -/
theorem runStepsLog_implies_macro_halts (qCap : Option Nat) (O : Word → Bool) (M : LogMachine)
    (x : Word) {T : Nat} {c : Fin (cfgCount M x.length)} {ans : Bool} {out : Word}
    (h : runStepsLog qCap O M x T (decodeCfg M x.length c, []) = some (ans, out)) :
    iterSum (macroStepLog qCap O M x) (cfgCount M x.length) c = some ans := by
  have hex : ∃ K, iterSum (macroStepLog qCap O M x) K c = some ans := by
    induction T using Nat.strongRecOn generalizing c with
    | ind T ih =>
      obtain ⟨k, _, hdisj⟩ := runStepsLog_to_macro_aux qCap O M x T (decodeCfg M x.length c) [] h
      rcases hdisj with hh | ⟨q, cY, cN, T', hT', hq, hr⟩
      · have ht := traceLocalAux_compress qCap M x (by simp) hh
        exact ⟨1, by simp [iterSum, macroStepLog, ht]⟩
      · have ht := traceLocalAux_compress qCap M x (by simp) hq
        obtain ⟨K', hK'⟩ := ih T' hT' hr
        exact ⟨K' + 1, by simp only [iterSum, macroStepLog, ht]; exact hK'⟩
  obtain ⟨K, hK⟩ := hex
  exact iterSum_compress (macroStepLog qCap O M x) hK

private theorem runStepsLog_of_traceLocalAux (qCap : Option Nat) (O : Word → Bool) (M : LogMachine)
    (x : Word) :
    ∀ (k : Nat) (cfg : LogCfg M x.length) (acc : Word),
      (∀ ans, traceLocalAux qCap M x k cfg acc = .halt ans →
        ∃ out, runStepsLog qCap O M x k (cfg, acc) = some (ans, out)) ∧
      (∀ q cY cN, traceLocalAux qCap M x k cfg acc = .query q cY cN →
        ∀ K ans out,
          runStepsLog qCap O M x K (decodeCfg M x.length (if O q then cY else cN), []) =
            some (ans, out) →
          runStepsLog qCap O M x (k + K) (cfg, acc) = some (ans, out))
  | 0, _, _ => ⟨fun _ h => by simp [traceLocalAux] at h, fun _ _ _ h => by simp [traceLocalAux] at h⟩
  | k + 1, cfg, acc => by
    constructor
    · intro ans ht
      simp only [traceLocalAux] at ht
      cases hc : classifyStep M x cfg with
      | halt a =>
        simp only [hc, TraceOutcome.halt.injEq] at ht
        exact ⟨acc, by simp [runStepsLog, stepLog, hc, ht]⟩
      | query _ _ => simp [hc] at ht
      | localStep nextCfg em? =>
        simp only [hc] at ht
        obtain ⟨out, hout⟩ := (runStepsLog_of_traceLocalAux qCap O M x k nextCfg _).1 ans ht
        exact ⟨out, by simpa [runStepsLog, stepLog, hc] using hout⟩
    · intro q cY cN ht K ans out hcont
      simp only [traceLocalAux] at ht
      have hadd : k + 1 + K = (k + K) + 1 := by omega
      rw [hadd]
      cases hc : classifyStep M x cfg with
      | halt _ => simp [hc] at ht
      | query cfgYes cfgNo =>
        simp only [hc, TraceOutcome.query.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        simp only [runStepsLog, stepLog, hc]
        cases hO : O acc with
        | true =>
          simp only [hO, ↓reduceIte, decodeCfg_encodeCfg] at hcont ⊢
          exact runStepsLog_mono hcont (by omega)
        | false =>
          simp only [hO, Bool.false_eq_true, ↓reduceIte, decodeCfg_encodeCfg] at hcont ⊢
          exact runStepsLog_mono hcont (by omega)
      | localStep nextCfg em? =>
        simp only [hc] at ht
        simpa [runStepsLog, stepLog, hc] using
          (runStepsLog_of_traceLocalAux qCap O M x k nextCfg _).2 q cY cN ht K ans out hcont

/-- **Unified Step-Compression Theorem:** if `runStepsLog qCap O M x` halts in any number of steps
`T` with answer `ans`, it already halts within `(cfgCount M x.length) ^ 2` steps with answer
`ans`. -/
theorem log_halts_within_macro_bound (qCap : Option Nat) (O : Word → Bool) (M : LogMachine)
    (x : Word) {T : Nat} {ans : Bool} {out : Word}
    (h : runStepsLog qCap O M x T (initCfg M x.length, []) = some (ans, out)) :
    ∃ out', runStepsLog qCap O M x (cfgCount M x.length * cfgCount M x.length)
      (initCfg M x.length, []) = some (ans, out') := by
  have hmacro : iterSum (macroStepLog qCap O M x) (cfgCount M x.length)
      (encodeCfg M x.length (initCfg M x.length)) = some ans := by
    have hinit := decodeCfg_encodeCfg M x.length (initCfg M x.length)
    rw [← hinit] at h
    exact runStepsLog_implies_macro_halts qCap O M x h
  have hback : ∀ (m : Nat) (c : Fin (cfgCount M x.length)),
      iterSum (macroStepLog qCap O M x) m c = some ans →
      ∃ out', runStepsLog qCap O M x (m * cfgCount M x.length) (decodeCfg M x.length c, []) =
        some (ans, out') := by
    intro m
    induction m with
    | zero => intro c hc; simp [iterSum] at hc
    | succ m ihm =>
      intro c hc
      simp only [iterSum, macroStepLog] at hc
      cases ht : traceLocalAux qCap M x (cfgCount M x.length) (decodeCfg M x.length c) [] with
      | halt b =>
        simp only [ht, Option.some.injEq] at hc
        subst hc
        obtain ⟨out', hout'⟩ := (runStepsLog_of_traceLocalAux qCap O M x (cfgCount M x.length)
          (decodeCfg M x.length c) []).1 b ht
        exact ⟨out', runStepsLog_mono hout' (by nlinarith [cfgCount_pos M x.length])⟩
      | loop =>
        simp only [ht] at hc
        have hconst : ∀ j, iterSum (macroStepLog qCap O M x) j c = none := by
          intro j
          induction j with
          | zero => rfl
          | succ j ihj => simp [iterSum, macroStepLog, ht, ihj]
        rw [hconst m] at hc; cases hc
      | query q cY cN =>
        simp only [ht] at hc
        obtain ⟨out', hout'⟩ := ihm (if O q then cY else cN) hc
        refine ⟨out', ?_⟩
        have hstep := (runStepsLog_of_traceLocalAux qCap O M x (cfgCount M x.length)
          (decodeCfg M x.length c) []).2 q cY cN ht (m * cfgCount M x.length) ans out' hout'
        have hmul : cfgCount M x.length + m * cfgCount M x.length =
            (m + 1) * cfgCount M x.length := by ring
        rwa [hmul] at hstep
  obtain ⟨out', hout'⟩ := hback (cfgCount M x.length) _ hmacro
  rw [decodeCfg_encodeCfg] at hout'
  exact ⟨out', hout'⟩

/-- **Query-Free Pigeonhole Compression Theorem:** if a query-free `LogMachine` halts in any
number of steps `T` with `(ans, out)`, it already halts within `cfgCount M x.length` steps with the
exact same `(ans, out)`. -/
theorem queryFree_halts_within_cfgCount {M : LogMachine} (hqf : M.IsQueryFree) (x : Word)
    {T : Nat} {ans : Bool} {out : Word}
    (h : runStepsLL emptyOracle M x T (initCfg M x.length, []) = some (ans, out)) :
    runStepsLL emptyOracle M x (cfgCount M x.length) (initCfg M x.length, []) = some (ans, out) := by
  have hnoQ : ∀ cfg : LogCfg M x.length, ∀ cY cN, classifyStep M x cfg ≠ .query cY cN := by
    intro cfg cY cN heq
    unfold classifyStep at heq
    cases hs : M.step cfg.1 with
    | queryOracle r next => exact hqf cfg.1 r next hs
    | halt _ => simp [hs] at heq
    | emitBit _ _ => simp [hs] at heq
    | emitConst _ _ => simp [hs] at heq
    | loadConst _ _ _ => simp [hs] at heq
    | loadLen _ _ => simp [hs] at heq
    | readInput _ _ _ => simp [hs] at heq
    | binOp _ _ _ _ _ => simp [hs] at heq
    | branchZero _ _ _ => simp [hs] at heq
    | branchLt _ _ _ _ => simp [hs] at heq
  have haux : ∀ (k : Nat) (cfg : LogCfg M x.length) (buf : Word),
      runStepsLL emptyOracle M x k (cfg, buf) = some (ans, out) →
      iterSum (localStepFin M x) k (encodeCfg M x.length cfg) = some () := by
    intro k
    induction k with
    | zero => intro _ _ hk; simp [runStepsLog] at hk
    | succ k ihk =>
      intro cfg buf hk
      simp only [runStepsLog, stepLog] at hk
      simp only [iterSum, localStepFin, decodeCfg_encodeCfg]
      cases hc : classifyStep M x cfg with
      | halt _ => rfl
      | query cY cN => exact absurd hc (hnoQ cfg cY cN)
      | localStep nextCfg em? => simp only [hc] at hk; exact ihk nextCfg _ hk
  have hback : ∀ (k : Nat) (cfg : LogCfg M x.length) (buf : Word),
      iterSum (localStepFin M x) k (encodeCfg M x.length cfg) = some () →
      ∃ res, runStepsLL emptyOracle M x k (cfg, buf) = some res := by
    intro k
    induction k with
    | zero => intro _ _ hk; simp [iterSum] at hk
    | succ k ihk =>
      intro cfg buf hk
      simp only [iterSum, localStepFin, decodeCfg_encodeCfg] at hk
      simp only [runStepsLog, stepLog]
      cases hc : classifyStep M x cfg with
      | halt a => exact ⟨(a, buf), rfl⟩
      | query cY cN => exact absurd hc (hnoQ cfg cY cN)
      | localStep nextCfg em? => simp only [hc] at hk ⊢; exact ihk nextCfg _ hk
  have hcomp := iterSum_compress (localStepFin M x) (haux T (initCfg M x.length) [] h)
  obtain ⟨res, hres⟩ := hback (cfgCount M x.length) (initCfg M x.length) [] hcomp
  rcases Nat.le_total T (cfgCount M x.length) with hle | hle
  · exact runStepsLog_mono h hle
  · have hEq := runStepsLog_mono hres hle
    change runStepsLog none emptyOracle M x T (initCfg M x.length, []) = some (ans, out) at h
    rw [h] at hEq; cases hEq; exact hres

/-- Clocked decider execution of a query-free `LogMachine`. -/
def runDecider (M : LogMachine) (x : Word) : Option Bool :=
  (runStepsLL emptyOracle M x (cfgCount M x.length) (initCfg M x.length, [])).map Prod.fst

/-- Clocked transducer execution of a query-free `LogMachine`. -/
def runTransducer (M : LogMachine) (x : Word) : Option Word :=
  (runStepsLL emptyOracle M x (cfgCount M x.length) (initCfg M x.length, [])).map Prod.snd

/-- Clocked Ladner–Lynch oracle-machine execution. -/
def runLL (O : Word → Bool) (M : LLOracleMachine) (x : Word) : Option Bool :=
  (runStepsLL O M x (cfgCount M x.length * cfgCount M x.length)
    (initCfg M x.length, [])).map Prod.fst

/-- Clocked Ruzzo–Simon–Tompa oracle-machine execution. -/
def runRST (O : Word → Bool) (M : RSTOracleMachine) (x : Word) : Option Bool :=
  (runStepsRST O M x (cfgCount M.base x.length * cfgCount M.base x.length)
    (initCfg M.base x.length, [])).map Prod.fst

/-- Every output emitted by `runTransducer M x` has length at most `cfgCount M x.length`. -/
theorem runTransducer_len_le (M : LogMachine) (x : Word) {y : Word}
    (h : runTransducer M x = some y) : y.length ≤ cfgCount M x.length := by
  unfold runTransducer at h
  cases hr : runStepsLL emptyOracle M x (cfgCount M x.length) (initCfg M x.length, []) with
  | none => simp [hr] at h
  | some p =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    simpa using runStepsLog_out_len_le none emptyOracle M x _ _ hr

/-- Complete non-adaptive query list precomputed from all `cfgCount M x.length` configurations
of a Ladner–Lynch logspace oracle machine `M` on input `x`. -/
def llQueries (M : LLOracleMachine) (x : Word) : List Word :=
  (List.finRange (cfgCount M x.length)).map fun c =>
    match traceFrom M x c with
    | .query q _ _ => q
    | _ => []

/-- Length of `llQueries M x` equals `cfgCount M x.length`. -/
@[simp] theorem llQueries_length (M : LLOracleMachine) (x : Word) :
    (llQueries M x).length = cfgCount M x.length := by
  simp [llQueries]

/-- Every query in `llQueries M x` has length at most `cfgCount M x.length`. -/
theorem mem_llQueries_len_le (M : LLOracleMachine) (x : Word) {q : Word}
    (hq : q ∈ llQueries M x) : q.length ≤ cfgCount M x.length := by
  simp only [llQueries, List.mem_map] at hq
  rcases hq with ⟨c, _, rfl⟩
  cases ht : traceFrom M x c with
  | halt _ => simp
  | loop => simp
  | query w cY cN => exact traceFrom_query_len_le M x c ht

/-- Functional-graph truth-table evaluator for `M` given precomputed oracle answers `answers`. -/
def llEvalTTAux (M : LLOracleMachine) (x : Word) (answers : List Bool) :
    Nat → Fin (cfgCount M x.length) → Bool
  | 0, _ => false
  | k + 1, c =>
    match traceFrom M x c with
    | .halt ans => ans
    | .query _ cYes cNo =>
      llEvalTTAux M x answers k (if (listGet? answers c.val).getD false then cYes else cNo)
    | .loop => false

/-- Top-level non-adaptive truth-table evaluation of a Ladner–Lynch oracle machine `M` on input
`x` using answer vector `answers`. -/
def llEvalTT (M : LLOracleMachine) (x : Word) (answers : List Bool) : Bool :=
  llEvalTTAux M x answers (cfgCount M x.length) (encodeCfg M x.length (initCfg M x.length))

private theorem llEvalTTAux_eq_of_iterSum (O : Word → Bool) (M : LLOracleMachine) (x : Word) :
    ∀ (k : Nat) (c : Fin (cfgCount M x.length)) {ans : Bool},
      iterSum (macroStepLog none O M x) k c = some ans →
      llEvalTTAux M x ((llQueries M x).map O) k c = ans
  | 0, _, _, h => by simp [iterSum] at h
  | k + 1, c, ans, h => by
    simp only [iterSum, macroStepLog] at h
    simp only [llEvalTTAux]
    cases ht : traceFrom M x c with
    | halt b =>
      have ht' : traceLocalAux none M x (cfgCount M x.length) (decodeCfg M x.length c) [] =
          .halt b := ht
      simp only [ht', Option.some.injEq] at h
      exact h
    | loop =>
      have ht' : traceLocalAux none M x (cfgCount M x.length) (decodeCfg M x.length c) [] =
          .loop := ht
      have hconst : ∀ m, iterSum (macroStepLog none O M x) m c = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [iterSum, macroStepLog, ht', ihm]
      simp only [ht'] at h
      rw [hconst k] at h; cases h
    | query q cY cN =>
      have ht' : traceLocalAux none M x (cfgCount M x.length) (decodeCfg M x.length c) [] =
          .query q cY cN := ht
      simp only [ht'] at h
      have hidx : (listGet? ((llQueries M x).map O) c.val).getD false = O q := by
        have hlen1 : c.val < (llQueries M x).length := by simp
        have hlen2 : c.val < ((llQueries M x).map O).length := by simp
        have hq1 : (llQueries M x).get ⟨c.val, hlen1⟩ = q := by
          simp [llQueries, ht]
        rw [listGet?, List.getElem?_eq_getElem hlen2, Option.getD_some, List.getElem_map]
        exact congrArg O hq1
      rw [hidx]
      exact llEvalTTAux_eq_of_iterSum O M x k _ h

/-- **Core De-Adaptivization Correctness Theorem:** whenever a Ladner–Lynch logspace oracle
machine `M` halts on `(O, x)` in ANY number of steps `T` with output `ans`, its non-adaptive
configuration-graph truth-table evaluator `llEvalTT M x ((llQueries M x).map O)` returns the
exact same Boolean answer `ans`. -/
theorem llEvalTT_eq_of_runStepsLL (O : Word → Bool) (M : LLOracleMachine) (x : Word)
    {T : Nat} {ans : Bool} {out : Word}
    (h : runStepsLL O M x T (initCfg M x.length, []) = some (ans, out)) :
    llEvalTT M x ((llQueries M x).map O) = ans := by
  have hinit : decodeCfg M x.length (encodeCfg M x.length (initCfg M x.length)) =
      initCfg M x.length := decodeCfg_encodeCfg M x.length _
  rw [← hinit] at h
  exact llEvalTTAux_eq_of_iterSum O M x (cfgCount M x.length) _
    (runStepsLog_implies_macro_halts none O M x h)

/-- Oracle-locality for `RSTOracleMachine`: if two oracles agree on all strings of length at most
`rstQueryBound M.qC M.qB x.length`, then `runRST O₁ M x = runRST O₂ M x`. -/
theorem runRST_congr_of_agree_upto {O₁ O₂ : Word → Bool} (M : RSTOracleMachine) (x : Word)
    (hagree : ∀ q : Word, q.length ≤ rstQueryBound M.qC M.qB x.length → O₁ q = O₂ q) :
    runRST O₁ M x = runRST O₂ M x := by
  have haux : ∀ (k : Nat) (cfg : LogCfg M.base x.length) (buf : Word),
      buf.length ≤ rstQueryBound M.qC M.qB x.length →
      runStepsRST O₁ M x k (cfg, buf) = runStepsRST O₂ M x k (cfg, buf) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ihk =>
      intro cfg buf hbuf
      simp only [runStepsLog, stepLog]
      cases hc : classifyStep M.base x cfg with
      | halt _ => rfl
      | query cfgYes cfgNo =>
        rw [hagree buf hbuf]
        exact ihk _ [] (Nat.zero_le _)
      | localStep nextCfg em? =>
        exact ihk nextCfg _ (appendBuf_cap_le _ buf em? hbuf)
  unfold runRST
  rw [haux _ _ [] (Nat.zero_le _)]

/-- Deterministic evaluator for an `RSTOracleMachine` using `traceFromRST` directly. -/
def rstEvalMacroAux (O : Word → Bool) (M : RSTOracleMachine) (x : Word) :
    Nat → Fin (cfgCount M.base x.length) → Bool
  | 0, _ => false
  | k + 1, c =>
    match traceFromRST M x c with
    | .halt ans => ans
    | .query q cY cN => rstEvalMacroAux O M x k (if O q then cY else cN)
    | .loop => false

/-- Top-level macro-step evaluator for an `RSTOracleMachine`. -/
def rstEvalMacro (O : Word → Bool) (M : RSTOracleMachine) (x : Word) : Bool :=
  rstEvalMacroAux O M x (cfgCount M.base x.length)
    (encodeCfg M.base x.length (initCfg M.base x.length))

private theorem rstEvalMacroAux_eq_of_iterSum (O : Word → Bool) (M : RSTOracleMachine) (x : Word) :
    ∀ (k : Nat) (c : Fin (cfgCount M.base x.length)) {ans : Bool},
      iterSum (macroStepLog (some (rstQueryBound M.qC M.qB x.length)) O M.base x) k c =
        some ans →
      rstEvalMacroAux O M x k c = ans
  | 0, _, _, h => by simp [iterSum] at h
  | k + 1, c, ans, h => by
    simp only [iterSum, macroStepLog] at h
    simp only [rstEvalMacroAux]
    cases ht : traceFromRST M x c with
    | halt b =>
      have ht' : traceLocalAux (some (rstQueryBound M.qC M.qB x.length)) M.base x
          (cfgCount M.base x.length) (decodeCfg M.base x.length c) [] = .halt b := ht
      simp only [ht', Option.some.injEq] at h; exact h
    | loop =>
      have ht' : traceLocalAux (some (rstQueryBound M.qC M.qB x.length)) M.base x
          (cfgCount M.base x.length) (decodeCfg M.base x.length c) [] = .loop := ht
      have hconst : ∀ m,
          iterSum (macroStepLog (some (rstQueryBound M.qC M.qB x.length)) O M.base x) m c =
            none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [iterSum, macroStepLog, ht', ihm]
      simp only [ht'] at h; rw [hconst k] at h; cases h
    | query q cY cN =>
      have ht' : traceLocalAux (some (rstQueryBound M.qC M.qB x.length)) M.base x
          (cfgCount M.base x.length) (decodeCfg M.base x.length c) [] = .query q cY cN := ht
      simp only [ht'] at h
      exact rstEvalMacroAux_eq_of_iterSum O M x k _ h

/-- Macro-step exactness for `RSTOracleMachine`: whenever `runRST O M x = some ans`,
`rstEvalMacro O M x = ans`. -/
theorem rstEvalMacro_eq_of_runRST (O : Word → Bool) (M : RSTOracleMachine) (x : Word)
    {ans : Bool} (h : runRST O M x = some ans) :
    rstEvalMacro O M x = ans := by
  unfold runRST at h
  cases hr : runStepsRST O M x (cfgCount M.base x.length * cfgCount M.base x.length)
      (initCfg M.base x.length, []) with
  | none => simp [hr] at h
  | some p =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    have hinit := decodeCfg_encodeCfg M.base x.length (initCfg M.base x.length)
    rw [← hinit] at hr
    exact rstEvalMacroAux_eq_of_iterSum O M x (cfgCount M.base x.length) _
      (runStepsLog_implies_macro_halts _ O M.base x hr)

/-! ### Countable Encoding of `LogMachine` and `RSTOracleMachine` -/

/-- Encodes a `RegOp` as a natural number in `0..8`. -/
def encodeRegOp : RegOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3
  | .mod => 4 | .testBit => 5 | .bitLen => 6 | .pow2 => 7 | .log2 => 8

/-- Decodes a natural number back into a `RegOp`. -/
def decodeRegOp : Nat → RegOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div
  | 4 => .mod | 5 => .testBit | 6 => .bitLen | 7 => .pow2 | _ => .log2

/-- Round-trip identity `decodeRegOp (encodeRegOp op) = op`. -/
@[simp] theorem decodeRegOp_encodeRegOp (op : RegOp) : decodeRegOp (encodeRegOp op) = op := by
  cases op <;> rfl

/-- Encodes a `LogInstr Q R` as a single natural number. -/
def encodeLogInstr {Q R : Nat} : LogInstr Q R → Nat
  | .halt r => Nat.pair 0 r.val
  | .loadConst r v next => Nat.pair 1 (Nat.pair r.val (Nat.pair v next.val))
  | .loadLen r next => Nat.pair 2 (Nat.pair r.val next.val)
  | .readInput rD rI next => Nat.pair 3 (Nat.pair rD.val (Nat.pair rI.val next.val))
  | .binOp op rD rA rB next =>
    Nat.pair 4 (Nat.pair (encodeRegOp op) (Nat.pair rD.val (Nat.pair rA.val (Nat.pair rB.val next.val))))
  | .branchZero r onZ onNZ => Nat.pair 5 (Nat.pair r.val (Nat.pair onZ.val onNZ.val))
  | .branchLt rA rB onL onG => Nat.pair 6 (Nat.pair rA.val (Nat.pair rB.val (Nat.pair onL.val onG.val)))
  | .emitBit r next => Nat.pair 7 (Nat.pair r.val next.val)
  | .emitConst bit next => Nat.pair 8 (Nat.pair (if bit then 1 else 0) next.val)
  | .queryOracle rD next => Nat.pair 9 (Nat.pair rD.val next.val)

/-- Decodes a natural number into a `LogInstr Q R` given `0 < Q` and `0 < R`. -/
def decodeLogInstr {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R) (code : Nat) : LogInstr Q R :=
  let mkQ (n : Nat) : Fin Q := ⟨n % Q, Nat.mod_lt n hQ⟩
  let mkR (n : Nat) : Fin R := ⟨n % R, Nat.mod_lt n hR⟩
  let tag := (Nat.unpair code).1
  let body := (Nat.unpair code).2
  match tag with
  | 0 => .halt (mkR body)
  | 1 =>
    let p1 := Nat.unpair body; let p2 := Nat.unpair p1.2
    .loadConst (mkR p1.1) p2.1 (mkQ p2.2)
  | 2 => let p := Nat.unpair body; .loadLen (mkR p.1) (mkQ p.2)
  | 3 =>
    let p1 := Nat.unpair body; let p2 := Nat.unpair p1.2
    .readInput (mkR p1.1) (mkR p2.1) (mkQ p2.2)
  | 4 =>
    let p1 := Nat.unpair body; let p2 := Nat.unpair p1.2
    let p3 := Nat.unpair p2.2; let p4 := Nat.unpair p3.2
    .binOp (decodeRegOp p1.1) (mkR p2.1) (mkR p3.1) (mkR p4.1) (mkQ p4.2)
  | 5 =>
    let p1 := Nat.unpair body; let p2 := Nat.unpair p1.2
    .branchZero (mkR p1.1) (mkQ p2.1) (mkQ p2.2)
  | 6 =>
    let p1 := Nat.unpair body; let p2 := Nat.unpair p1.2; let p3 := Nat.unpair p2.2
    .branchLt (mkR p1.1) (mkR p2.1) (mkQ p3.1) (mkQ p3.2)
  | 7 => let p := Nat.unpair body; .emitBit (mkR p.1) (mkQ p.2)
  | 8 => let p := Nat.unpair body; .emitConst (decide (p.1 ≠ 0)) (mkQ p.2)
  | _ => let p := Nat.unpair body; .queryOracle (mkR p.1) (mkQ p.2)

/-- Round-trip identity `decodeLogInstr hQ hR (encodeLogInstr ins) = ins`. -/
@[simp] theorem decodeLogInstr_encodeLogInstr {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R)
    (ins : LogInstr Q R) : decodeLogInstr hQ hR (encodeLogInstr ins) = ins := by
  cases ins with
  | halt r =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt r.isLt, Fin.eta]
  | loadConst r v n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt n.isLt, Fin.eta]
  | loadLen r n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt n.isLt, Fin.eta]
  | readInput rD rI n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt rD.isLt,
      Nat.mod_eq_of_lt rI.isLt, Nat.mod_eq_of_lt n.isLt, Fin.eta]
  | binOp op rD rA rB n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, decodeRegOp_encodeRegOp,
      Nat.mod_eq_of_lt rD.isLt, Nat.mod_eq_of_lt rA.isLt, Nat.mod_eq_of_lt rB.isLt,
      Nat.mod_eq_of_lt n.isLt, Fin.eta]
  | branchZero r z nz =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt nz.isLt, Fin.eta]
  | branchLt rA rB l g =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt rA.isLt,
      Nat.mod_eq_of_lt rB.isLt, Nat.mod_eq_of_lt l.isLt, Nat.mod_eq_of_lt g.isLt, Fin.eta]
  | emitBit r n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt n.isLt, Fin.eta]
  | emitConst bit n =>
    cases bit <;>
      simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt n.isLt, Fin.eta]
    · rfl
    · rfl
  | queryOracle rD n =>
    simp only [encodeLogInstr, decodeLogInstr, Nat.unpair_pair, Nat.mod_eq_of_lt rD.isLt,
      Nat.mod_eq_of_lt n.isLt, Fin.eta]

/-- Encodes a `List Nat` into a single `Nat` via iterated `Nat.pair`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatList xs) + 1

/-- Decodes a `Nat` back into a `List Nat`. -/
def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 => (Nat.unpair n).1 :: decodeNatList (Nat.unpair n).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

/-- Round-trip identity `decodeNatList (encodeNatList xs) = xs`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List Nat) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => simp [encodeNatList, decodeNatList]
  | cons x xs ih =>
    simp only [encodeNatList]
    rw [decodeNatList]
    simp only [Nat.unpair_pair, ih]

/-- Encodes any `LogMachine` as a natural number. -/
def encodeLogMachine (M : LogMachine) : Nat :=
  let table := (List.finRange M.Q).map (fun q => encodeLogInstr (M.step q))
  Nat.pair (M.Q - 1) (Nat.pair (M.R - 1) (Nat.pair M.d (Nat.pair M.b
    (Nat.pair M.init.val (encodeNatList table)))))

/-- Helper decoding a `LogMachine` directly from unpacked fields. -/
private def decodeLogMachineFields (qPred rPred d b initVal tblCode : Nat) : LogMachine :=
  let Q := qPred + 1
  let R := rPred + 1
  let tbl := decodeNatList tblCode
  { Q := Q
    hQ := Nat.succ_pos _
    R := R
    hR := Nat.succ_pos _
    d := d
    b := b
    init := ⟨initVal % Q, Nat.mod_lt _ (Nat.succ_pos _)⟩
    step := fun q =>
      decodeLogInstr (Nat.succ_pos _) (Nat.succ_pos _) ((listGet? tbl q.val).getD 0) }

/-- Decodes any natural number into a `LogMachine`. -/
def decodeLogMachine (code : Nat) : LogMachine :=
  let p1 := Nat.unpair code
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  let p5 := Nat.unpair p4.2
  decodeLogMachineFields p1.1 p2.1 p3.1 p4.1 p5.1 p5.2

/-- Surjectivity round-trip: `decodeLogMachine (encodeLogMachine M) = M`. -/
theorem decodeLogMachine_encodeLogMachine (M : LogMachine) :
    decodeLogMachine (encodeLogMachine M) = M := by
  rcases M with ⟨Q, hQ, R, hR, d, b, init, step⟩
  cases Q with
  | zero => omega
  | succ Q' =>
    cases R with
    | zero => omega
    | succ R' =>
      have hu : decodeLogMachine (encodeLogMachine ⟨Q' + 1, hQ, R' + 1, hR, d, b, init, step⟩) =
          decodeLogMachineFields Q' R' d b init.val
            (encodeNatList ((List.finRange (Q' + 1)).map (fun q => encodeLogInstr (step q)))) := by
        unfold encodeLogMachine decodeLogMachine
        dsimp only
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        simp only [Nat.unpair_pair]
      rw [hu]
      unfold decodeLogMachineFields
      simp only [decodeNatList_encodeNatList]
      have hinit : (⟨init.val % (Q' + 1), Nat.mod_lt init.val (Nat.succ_pos Q')⟩ : Fin (Q' + 1)) =
          init := Fin.ext (Nat.mod_eq_of_lt init.isLt)
      have hstep : (fun q : Fin (Q' + 1) =>
          decodeLogInstr (Nat.succ_pos Q') (Nat.succ_pos R')
            ((listGet? ((List.finRange (Q' + 1)).map (fun i => encodeLogInstr (step i))) q.val).getD
              0)) = step := by
        funext q
        have hqle : q.val ≤ Q' := Nat.le_of_lt_succ q.isLt
        have hlen : q.val < ((List.finRange (Q' + 1)).map (fun i => encodeLogInstr (step i))).length := by
          simpa using q.isLt
        rw [listGet?, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map]
        have hfr : (List.finRange (Q' + 1)).get ⟨q.val, by simpa using q.isLt⟩ = q := by
          apply Fin.ext; simp
        change decodeLogInstr (Nat.succ_pos Q') (Nat.succ_pos R')
            (encodeLogInstr (step ((List.finRange (Q' + 1)).get ⟨q.val, by simpa using q.isLt⟩))) = step q
        rw [hfr]
        exact decodeLogInstr_encodeLogInstr (Nat.succ_pos Q') (Nat.succ_pos R') (step q)
      rw [hinit, hstep]

/-- Encodes any `RSTOracleMachine` as a natural number. -/
def encodeRST (M : RSTOracleMachine) : Nat :=
  Nat.pair (encodeLogMachine M.base) (Nat.pair M.qC M.qB)

/-- Decodes any natural number into an `RSTOracleMachine`. -/
def decodeRST (code : Nat) : RSTOracleMachine :=
  let p1 := Nat.unpair code
  let p2 := Nat.unpair p1.2
  { base := decodeLogMachine p1.1, qC := p2.1, qB := p2.2 }

/-- Surjectivity round-trip: `decodeRST (encodeRST M) = M`. -/
@[simp] theorem decodeRST_encodeRST (M : RSTOracleMachine) :
    decodeRST (encodeRST M) = M := by
  rcases M with ⟨base, qC, qB⟩
  simp [encodeRST, decodeRST, decodeLogMachine_encodeLogMachine]


end PNP.BST93
