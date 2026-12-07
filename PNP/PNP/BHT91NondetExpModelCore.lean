/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman, Homer, and Torenvliet (1991): Concrete Clocked Word-Machine Model Core

This module provides the concrete clocked deterministic and nondeterministic syntactic
word-machine foundation supporting the formalization of Harry Buhrman, Steven Homer, and Leen
Torenvliet, *"Completeness for nondeterministic complexity classes"*, *Mathematical Systems
Theory* **24**(3):179–200 (1991), `doi:10.1007/bf02090397`.

## Main Components

1. **Binary words, self-delimiting pairing, word lists, and binary naturals (Section 1).**
   Total binary words `Word := List Bool`, languages `Lang := Word → Bool`, self-delimiting
   pairing `pairWord`/`unpairWord`, nested-pair word lists `encodeWordList`/`decodeWordList`,
   LSB-first binary natural codec `natToBits`/`bitsToNat`, exact powers of two `pow2Word`,
   computable bounded word quantification `existsWordLe`, and bijective syntax-tree word
   encoding `encodeWordNat`/`decodeWordNat`.
2. **Polynomial bounds and exponential-domination thresholds (Section 2).**
   Explicit polynomials `PolyBound` (`c * (n + 1) ^ d`) with closure under addition,
   multiplication, and composition, plus computable thresholds `kBeatPow2` and `polyBeatPow2`
   and linear-exponential absorption lemmas.
3. **Concrete step- and bit-charged syntactic program model (Section 3).**
   Countable syntactic word-machine algebra `WordProg` with oracle queries (`oracleQuery`),
   counted loops (`loopNat`), and step-charged oracle-free universal simulation (`simProg`),
   effective Gödel numbering `encodeWordProg`/`decodeWordProg` (`decodeWordProg_encodeWordProg`),
   fuel monotonicity (`evalWP_fuel_mono`), uniform length bounds (`evalWP_val_length_le`),
   oracle-free invariance (`evalWP_oracleFree`), scope invariance (`evalWP_closedAt`),
   compositional evaluation algebra (`EvalAt`), and nondeterministic verifiers `NDProg`.

## Scope Notes

- All complexity classes and polynomial-time reducibilities in downstream modules are defined
  natively over the concrete step- and bit-charged syntactic program algebra `WordProg`.
  Equivalence with multitape Turing machines is not mechanized.
- No custom axioms are used; all proofs rest strictly on Lean's standard logical foundation.
-/

set_option autoImplicit false

namespace PNP.BHT91

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Word Lists, and Binary Naturals -/

/-- Binary word over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- Decision language over binary words. -/
abbrev Lang : Type := Word → Bool

/-- Complement of a decision language. -/
def complLang (A : Lang) : Lang := fun x => !A x

/-- Leading bit of a binary word, defaulting to `false` on the empty word. -/
def headBool (w : Word) : Bool := w.headD false

/-- `headBool` of a cons cell is its head bit. -/
@[simp] theorem headBool_cons (b : Bool) (w : Word) : headBool (b :: w) = b := rfl

/-- `headBool` of the empty word is `false`. -/
@[simp] theorem headBool_nil : headBool [] = false := rfl

/-- Self-delimiting unary encoding of `n`: `n` `true` bits terminated by a single `false`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading `unary n` prefix, returning `some (n, rest)` when well-formed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law: `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate k true ++ [false] ++ rest = unary k ++ rest from rfl, ih]; rfl

/-- Soundness of `parseUnary`: any word parsing to `some (n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false => simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hmk⟩; injection hmk with hn hr; subst hn hr
          rw [ih hm]; simp [unary, List.replicate_succ]

/-- Self-delimiting binary word pairing `pairWord x y = unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by simp [pairWord]; omega

/-- Partial inverse of `pairWord`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Round-trip law: `unpairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_append]; simp

/-- Soundness of `unpairWord`: any word unpairing to `some (x, y)` equals `pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩; simp only [hp] at h
      split_ifs at h with hle
      · injection h with hpair; injection hpair with hx hy; subst hx hy
        have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
        rw [parseUnary_sound hp, pairWord, htake, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- First projection of a self-delimiting pair, defaulting to `[]` if malformed. -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with | none => [] | some p => p.1

/-- Second projection of a self-delimiting pair, defaulting to `[]` if malformed. -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with | none => [] | some p => p.2

/-- Left inverse law for `fstWord`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by simp [fstWord]

/-- Left inverse law for `sndWord`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord; cases hu : unpairWord xs with
  | none => simp | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord; cases hu : unpairWord xs with
  | none => simp | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` strictly decreases length on any validly paired word. -/
theorem sndWord_length_lt_of_unpair {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    y.length < xs.length := by rw [unpairWord_sound h, pairWord_length]; omega

/-- Encode a finite list of words as nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Encoding of the empty list is `[]`. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- Encoding of a cons list is `pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- List length is at most the bit-length of its encoding. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with | nil => simp | cons w ws ih => simp [encodeWordList]; omega

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
      match unpairWord xs with | none => [] | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical total decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word := decodeWordListAux xs.length xs

private theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat), ws.length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => by simp [decodeWordListAux, unpairWord, parseUnary]
  | w :: ws, fuel + 1, hle => by
      simp only [encodeWordList, decodeWordListAux, unpairWord_pairWord]
      rw [decodeWordListAux_encodeWordList ws fuel (by simp at hle; omega)]

/-- Round-trip law: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws _ (list_length_le_encodeWordList ws)

/-- Every word decoded by `decodeWordListAux` is strictly shorter than the encoded word. -/
theorem decodeWordListAux_mem_length_lt :
    ∀ (fuel : Nat) (xs q : Word), q ∈ decodeWordListAux fuel xs → q.length < xs.length
  | 0, _, _, h => by cases h
  | fuel + 1, xs, q, h => by
      unfold decodeWordListAux at h
      cases hu : unpairWord xs with
      | none => simp [hu] at h
      | some p =>
          rcases p with ⟨w, rest⟩; simp only [hu, List.mem_cons] at h
          have hs := unpairWord_sound hu
          rcases h with rfl | hrest
          · rw [hs, pairWord_length]; omega
          · have := decodeWordListAux_mem_length_lt fuel rest q hrest
            rw [hs, pairWord_length]; omega

/-- Every word in `decodeWordList xs` has length strictly less than `xs.length`. -/
theorem decodeWordList_mem_length_lt {xs q : Word} (hq : q ∈ decodeWordList xs) :
    q.length < xs.length := decodeWordListAux_mem_length_lt xs.length xs q hq

/-- Number of words in `decodeWordListAux fuel xs` is at most `xs.length`. -/
theorem decodeWordListAux_length_le :
    ∀ (fuel : Nat) (xs : Word), (decodeWordListAux fuel xs).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | fuel + 1, xs => by
      unfold decodeWordListAux
      cases hu : unpairWord xs with
      | none => simp
      | some p =>
          rcases p with ⟨w, rest⟩
          have hlt := sndWord_length_lt_of_unpair hu
          have ih := decodeWordListAux_length_le fuel rest
          simp; omega

/-- Number of words in `decodeWordList xs` is at most `xs.length`. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  decodeWordListAux_length_le xs.length xs

/-- LSB-first binary decoding of a word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- LSB-first binary encoding of a natural number (`0 ↦ []`). -/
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
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> (simp [h]; omega)

/-- Injectivity of `natToBits`. -/
theorem natToBits_inj {a b : Nat} (h : natToBits a = natToBits b) : a = b := by
  simpa using congrArg bitsToNat h

/-- Linear length bound `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide)); omega

/-- Exact upper bound `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

/-- Length bound `n < 2 ^ m → (natToBits n).length ≤ m`. -/
theorem natToBits_length_le_of_lt_pow {n m : Nat} (h : n < 2 ^ m) :
    (natToBits n).length ≤ m := by
  induction m generalizing n with
  | zero => have : n = 0 := by simp at h; omega
            subst this; simp [natToBits]
  | succ m ih =>
      cases n with
      | zero => simp [natToBits]
      | succ k =>
          rw [natToBits, List.length_cons]
          have := ih (show (k + 1) / 2 < 2 ^ m by rw [Nat.pow_succ] at h; omega); omega

/-- Binary encoding of `2 ^ n` as `n` `false` bits followed by a single `true` bit. -/
def pow2Word (n : Nat) : Word := List.replicate n false ++ [true]

/-- Length of `pow2Word n` is `n + 1`. -/
@[simp] theorem pow2Word_length (n : Nat) : (pow2Word n).length = n + 1 := by simp [pow2Word]

/-- `bitsToNat (pow2Word n) = 2 ^ n`. -/
@[simp] theorem bitsToNat_pow2Word (n : Nat) : bitsToNat (pow2Word n) = 2 ^ n := by
  induction n with
  | zero => simp [pow2Word, bitsToNat]
  | succ k ih =>
      simp only [pow2Word, List.replicate_succ, List.cons_append, bitsToNat, Nat.pow_succ,
        Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [show List.replicate k false ++ [true] = pow2Word k from rfl, ih]; omega

/-- Lexicographic successor on fixed-length binary words (LSB-first increment mod `2 ^ |w|`). -/
def nextWord : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: nextWord bs

/-- `nextWord` preserves exact word length. -/
@[simp] theorem nextWord_length (w : Word) : (nextWord w).length = w.length := by
  induction w with | nil => rfl | cons b bs ih => cases b <;> simp [nextWord, ih]

/-- Computable enumeration of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `w ∈ wordsOfLen n ↔ w.length = n`. -/
@[simp] theorem mem_wordsOfLen (n : Nat) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOfLen]
  | succ k ih => cases w with | nil => simp [wordsOfLen] | cons b bs => cases b <;> simp [wordsOfLen, ih]

/-- Computable enumeration of all binary words of length `≤ n`. -/
def wordsLe : Nat → List Word
  | 0 => [[]]
  | n + 1 => wordsOfLen (n + 1) ++ wordsLe n

/-- `w ∈ wordsLe n ↔ w.length ≤ n`. -/
@[simp] theorem mem_wordsLe (n : Nat) (w : Word) : w ∈ wordsLe n ↔ w.length ≤ n := by
  induction n with
  | zero => cases w <;> simp [wordsLe]
  | succ k ih => simp only [wordsLe, List.mem_append, mem_wordsOfLen, ih]; omega

/-- Computable bounded existential quantifier over all words of exact length `n`. -/
def existsWordOfLen : Nat → (Word → Bool) → Bool
  | 0, P => P []
  | k + 1, P => existsWordOfLen k (fun w => P (false :: w)) ||
                existsWordOfLen k (fun w => P (true :: w))

/-- Soundness of `existsWordOfLen`. -/
theorem existsWordOfLen_eq_true_iff (n : Nat) (P : Word → Bool) :
    existsWordOfLen n P = true ↔ ∃ w : Word, w.length = n ∧ P w = true := by
  induction n generalizing P with
  | zero =>
      exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨w, hl, hp⟩ => by
        cases w with | nil => exact hp | cons _ _ => simp at hl⟩
  | succ k ih =>
      simp only [existsWordOfLen, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨w, hl, hp⟩ | ⟨w, hl, hp⟩)
        · exact ⟨false :: w, by simp [hl], hp⟩
        · exact ⟨true :: w, by simp [hl], hp⟩
      · rintro ⟨w, hl, hp⟩
        cases w with
        | nil => simp at hl
        | cons b bs => cases b <;> [left; right] <;> exact ⟨bs, by simpa using hl, hp⟩

/-- Computable bounded existential quantifier over all words of length `≤ n`. -/
def existsWordLe : Nat → (Word → Bool) → Bool
  | 0, P => P []
  | k + 1, P => existsWordOfLen (k + 1) P || existsWordLe k P

/-- Soundness of `existsWordLe`. -/
theorem existsWordLe_eq_true_iff (n : Nat) (P : Word → Bool) :
    existsWordLe n P = true ↔ ∃ w : Word, w.length ≤ n ∧ P w = true := by
  induction n with
  | zero =>
      exact ⟨fun h => ⟨[], le_rfl, h⟩, fun ⟨w, hl, hp⟩ => by
        cases w with | nil => exact hp | cons _ _ => simp at hl⟩
  | succ k ih =>
      simp only [existsWordLe, Bool.or_eq_true, existsWordOfLen_eq_true_iff, ih]
      constructor
      · rintro (⟨w, hl, hp⟩ | ⟨w, hl, hp⟩) <;> exact ⟨w, by omega, hp⟩
      · rintro ⟨w, hl, hp⟩
        by_cases heq : w.length = k + 1
        · left; exact ⟨w, heq, hp⟩
        · right; exact ⟨w, by omega, hp⟩

/-- Bijective `Nat` encoding of a binary word for Gödel numbering of syntax trees. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Left inverse of `encodeWordNat`. -/
def decodeWordNat : Nat → Word
  | 0 => []
  | n + 1 => let p := Nat.unpair n; (p.1 != 0) :: decodeWordNat p.2
termination_by n => n
decreasing_by
  have := Nat.unpair_right_le n; omega

/-- Round-trip law: `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) :
    decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => simp [encodeWordNat, decodeWordNat]
  | cons b bs ih =>
      rw [encodeWordNat, decodeWordNat]; simp only [Nat.unpair_pair]; cases b <;> simp [ih]

/-! ## Section 2: Polynomial Bounds and Exponential Domination -/

/-- Explicit polynomial bound `eval n = c * (n + 1) ^ d`, with multiplier `c` and degree `d`. -/
structure PolyBound where
  -- Leading multiplier `c`.
  c : Nat
  -- Degree exponent `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.c * (n + 1) ^ p.d

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m :=
  Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.d)

/-- Positive constant bound (`eval n = c`). -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Simplification of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Linear bound `eval n = c * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Simplification of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) :
    (PolyBound.linear c).eval n = c * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]

/-- Pointwise sum upper bound of two polynomials. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.d q.d⟩

/-- `PolyBound.add` dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left p.c (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
    (Nat.mul_le_mul_left q.c (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))

/-- Pointwise product of two polynomials. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.c * q.c, p.d + q.d⟩

/-- `PolyBound.mul` equals the product of evaluations. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, Nat.pow_add]; ring

/-- Composition upper bound for `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound := ⟨p.c * (q.c + 1) ^ p.d, p.d * q.d⟩

/-- `PolyBound.comp` dominates `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have hpow : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow q.d (n + 1) (Nat.succ_pos n)
  have h1 : q.c * (n + 1) ^ q.d + 1 ≤ (q.c + 1) * (n + 1) ^ q.d := by nlinarith
  have h2 : (q.c * (n + 1) ^ q.d + 1) ^ p.d ≤ ((q.c + 1) * (n + 1) ^ q.d) ^ p.d :=
    Nat.pow_le_pow_left h1 p.d
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm q.d p.d] at h2
  calc p.c * (q.c * (n + 1) ^ q.d + 1) ^ p.d
      ≤ p.c * ((q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := Nat.mul_le_mul_left p.c h2
    _ = p.c * (q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) := by ring

/-- Elementary inequality `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
theorem sq_le_two_pow {n : Nat} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hk : 4 ≤ k
      · rw [Nat.pow_succ]
        exact le_trans (by nlinarith : (k + 1) ^ 2 ≤ k ^ 2 * 2) (Nat.mul_le_mul_right 2 (ih hk))
      · have : k + 1 = 4 := by omega
        rw [this]; decide

/-- Elementary inequality `n ≤ 2 ^ n` for all `n`. -/
theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega

/-- Computable threshold `kBeatPow2 k c d` above which `c * ((k + 1) * m + 1) ^ d ≤ 2 ^ m`. -/
def kBeatPow2 (k c d : Nat) : Nat := (d + 1) * (max c ((k + 2) * (d + 1)) + 4)

/-- For all `m ≥ kBeatPow2 k c d`, `2 ^ m` dominates `c * ((k + 1) * m + 1) ^ d`. -/
theorem poly_le_two_pow_of_ge_kBeatPow2 {k c d m : Nat} (hm : kBeatPow2 k c d ≤ m) :
    c * ((k + 1) * m + 1) ^ d ≤ 2 ^ m := by
  let A := max c ((k + 2) * (d + 1))
  let q := m / (d + 1)
  have hdpos : 0 < d + 1 := Nat.succ_pos d
  have hq : A + 4 ≤ q := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact hm)
  have hq2 : q ^ 2 ≤ 2 ^ q := sq_le_two_pow (by omega)
  have hc : c ≤ 2 ^ q := by
    have hcA : c ≤ A := le_max_left _ _
    have hqle : q ≤ q ^ 2 := by nlinarith
    omega
  have hbase : (k + 1) * m + 1 ≤ 2 ^ q := by
    have hdiv : (d + 1) * q + m % (d + 1) = m := Nat.div_add_mod m (d + 1)
    have hmod : m % (d + 1) < d + 1 := Nat.mod_lt m hdpos
    have hmlt : m ≤ (d + 1) * (q + 1) := by nlinarith
    have hstep1 : (k + 1) * m + 1 ≤ (k + 2) * (d + 1) * (q + 1) := by
      have h1 := Nat.mul_le_mul_left (k + 1) hmlt
      have h2 : 1 ≤ (d + 1) * (q + 1) := by nlinarith
      nlinarith
    have hstep2 : (k + 2) * (d + 1) ≤ A := le_max_right _ _
    have hstep3 : A * (q + 1) ≤ q ^ 2 := by nlinarith
    exact le_trans hstep1 (le_trans (Nat.mul_le_mul_right (q + 1) hstep2) (le_trans hstep3 hq2))
  calc c * ((k + 1) * m + 1) ^ d
      ≤ 2 ^ q * (2 ^ q) ^ d := Nat.mul_le_mul hc (Nat.pow_le_pow_left hbase d)
    _ = 2 ^ ((d + 1) * q) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le m (d + 1))

/-- Computable threshold `polyBeatPow2 p` above which `p.eval n ≤ 2 ^ n`. -/
def polyBeatPow2 (p : PolyBound) : Nat := kBeatPow2 0 p.c p.d

/-- For every `n ≥ polyBeatPow2 p`, `p.eval n ≤ 2 ^ n`. -/
theorem polyBound_le_two_pow {p : PolyBound} {n : Nat} (hn : polyBeatPow2 p ≤ n) :
    p.eval n ≤ 2 ^ n := by
  simpa [PolyBound.eval] using poly_le_two_pow_of_ge_kBeatPow2 (k := 0) (c := p.c) (d := p.d) hn

/-- Linear-exponential domination: for every `PolyBound p`, there exists `c` such that
`p.eval n ≤ 2 ^ (c * (n + 1))` for all `n`. -/
theorem polyBound_le_lin_exp (p : PolyBound) :
    ∃ c : Nat, ∀ n : Nat, p.eval n ≤ 2 ^ (c * (n + 1)) := by
  refine ⟨p.c + p.d + 2, fun n => ?_⟩
  have h1 : p.c * (n + 1) ^ p.d ≤ 2 ^ p.c * (2 ^ (n + 1)) ^ p.d :=
    Nat.mul_le_mul (le_two_pow p.c) (Nat.pow_le_pow_left (le_two_pow (n + 1)) p.d)
  rw [← Nat.pow_mul, ← Nat.pow_add] at h1
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by nlinarith))

/-- Uniform linear-exponential absorption for polynomials of exponential inputs:
if `m ≤ 2 ^ E`, then `B.eval m ≤ 2 ^ (B.c + B.d * (E + 1))`. -/
theorem polyBound_eval_le_two_pow_of_le_pow (B : PolyBound) {m E : Nat} (hm : m ≤ 2 ^ E) :
    B.eval m ≤ 2 ^ (B.c + B.d * (E + 1)) := by
  have hm1 : m + 1 ≤ 2 ^ (E + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos E; omega
  have h2 : (m + 1) ^ B.d ≤ (2 ^ (E + 1)) ^ B.d := Nat.pow_le_pow_left hm1 B.d
  rw [← Nat.pow_mul, mul_comm (E + 1) B.d] at h2
  calc B.eval m = B.c * (m + 1) ^ B.d := rfl
    _ ≤ 2 ^ B.c * 2 ^ (B.d * (E + 1)) := Nat.mul_le_mul (le_two_pow B.c) h2
    _ = 2 ^ (B.c + B.d * (E + 1)) := by rw [← Nat.pow_add]

/-- Sum of two powers of two: `2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1)`. -/
theorem two_pow_add_le (a b : Nat) : 2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_left a b)
  have h2 : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_right a b)
  rw [Nat.pow_succ]; omega

/-! ## Section 3: Concrete Step- and Bit-Charged Syntactic Program Model (`WordProg`) -/

/-- Unary primitive word and binary-natural operations of `WordProg`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool) | headBit | tailW | isNil | fstW | sndW
  | lenNat | pow2Bits | unpairL | unpairR | nextW | repFalse | repTrue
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
  | .lenNat, v => natToBits v.length
  | .pow2Bits, v => pow2Word v.length
  | .unpairL, v => natToBits (Nat.unpair (bitsToNat v)).1
  | .unpairR, v => natToBits (Nat.unpair (bitsToNat v)).2
  | .nextW, v => nextWord v
  | .repFalse, v => List.replicate (bitsToNat v) false
  | .repTrue, v => List.replicate (bitsToNat v) true

/-- Explicit step-and-bit cost of each unary primitive (always `≥ 1`). -/
def unaryOpCost : UnaryOp → Word → Nat
  | .consBit _, _ | .headBit, _ | .tailW, _ | .isNil, _ | .fstW, _ | .sndW, _ => 1
  | .lenNat, v | .unpairL, v | .unpairR, v | .nextW, v => v.length + 1
  | .pow2Bits, v => v.length + 2
  | .repFalse, v | .repTrue, v => bitsToNat v + 1

/-- Output length of any unary primitive is at most `v.length + unaryOpCost op v`. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + unaryOpCost op v := by
  cases op with
  | consBit _ | isNil | pow2Bits | nextW => simp [evalUnaryOp, unaryOpCost]
  | headBit => cases v <;> simp [evalUnaryOp, unaryOpCost]
  | tailW => cases v with | nil => simp [evalUnaryOp, unaryOpCost] | cons _ _ => simp [evalUnaryOp, unaryOpCost]; omega
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp, unaryOpCost]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp, unaryOpCost]; omega
  | lenNat => have := natToBits_length_le v.length; simp [evalUnaryOp, unaryOpCost]; omega
  | unpairL =>
      have := natToBits_length_le_of_lt_pow
        (lt_of_le_of_lt (Nat.unpair_left_le _) (bitsToNat_lt_two_pow v))
      simp [evalUnaryOp, unaryOpCost]; omega
  | unpairR =>
      have := natToBits_length_le_of_lt_pow
        (lt_of_le_of_lt (Nat.unpair_right_le _) (bitsToNat_lt_two_pow v))
      simp [evalUnaryOp, unaryOpCost]; omega
  | repFalse | repTrue => simp [evalUnaryOp, unaryOpCost]; omega

/-- Binary primitive word and binary-natural operations of `WordProg`. -/
inductive BinOp : Type where
  | eqWord | appendW | pairW | addNat | subNat | mulNat | ltNat | leNat | maxNat
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .addNat, v₁, v₂ => natToBits (bitsToNat v₁ + bitsToNat v₂)
  | .subNat, v₁, v₂ => natToBits (bitsToNat v₁ - bitsToNat v₂)
  | .mulNat, v₁, v₂ => natToBits (bitsToNat v₁ * bitsToNat v₂)
  | .ltNat, v₁, v₂ => [decide (bitsToNat v₁ < bitsToNat v₂)]
  | .leNat, v₁, v₂ => [decide (bitsToNat v₁ ≤ bitsToNat v₂)]
  | .maxNat, v₁, v₂ => natToBits (max (bitsToNat v₁) (bitsToNat v₂))

/-- Explicit step-and-bit cost of each binary primitive (always `≥ 1`). -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, _, _ => 1
  | .appendW, v₁, v₂ | .subNat, v₁, v₂ | .ltNat, v₁, v₂ | .leNat, v₁, v₂ | .maxNat, v₁, v₂ =>
      v₁.length + v₂.length + 1
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length + 1
  | .addNat, v₁, v₂ => v₁.length + v₂.length + 2
  | .mulNat, v₁, v₂ => (v₁.length + 1) * (v₂.length + 1)

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ := by
  cases op with
  | eqWord | appendW | ltNat | leNat => simp [evalBinOp, binOpCost]
  | pairW => simp [evalBinOp, binOpCost]; omega
  | addNat =>
      have h1 := bitsToNat_lt_two_pow v₁; have h2 := bitsToNat_lt_two_pow v₂
      have hm1 : 2 ^ v₁.length ≤ 2 ^ max v₁.length v₂.length :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hm2 : 2 ^ v₂.length ≤ 2 ^ max v₁.length v₂.length :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hlen := natToBits_length_le_of_lt_pow
        (show bitsToNat v₁ + bitsToNat v₂ < 2 ^ (max v₁.length v₂.length + 1) by
          rw [Nat.pow_succ]; omega)
      simp only [evalBinOp, binOpCost]; omega
  | subNat =>
      have hlen := natToBits_length_le_of_lt_pow
        (lt_of_le_of_lt (Nat.sub_le (bitsToNat v₁) (bitsToNat v₂)) (bitsToNat_lt_two_pow v₁))
      simp only [evalBinOp, binOpCost]; omega
  | mulNat =>
      have hprod : bitsToNat v₁ * bitsToNat v₂ < 2 ^ (v₁.length + v₂.length) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (bitsToNat_lt_two_pow v₁)
          (bitsToNat_lt_two_pow v₂)
      have hlen := natToBits_length_le_of_lt_pow hprod
      simp only [evalBinOp, binOpCost]; nlinarith
  | maxNat =>
      have h1 := bitsToNat_lt_two_pow v₁; have h2 := bitsToNat_lt_two_pow v₂
      have hm1 : 2 ^ v₁.length ≤ 2 ^ max v₁.length v₂.length :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hm2 : 2 ^ v₂.length ≤ 2 ^ max v₁.length v₂.length :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hlen := natToBits_length_le_of_lt_pow
        (show max (bitsToNat v₁) (bitsToNat v₂) < 2 ^ max v₁.length v₂.length by omega)
      simp only [evalBinOp, binOpCost]; omega

/-- Concrete countable syntactic word-machine program over binary strings.
Every instruction is step- and bit-charged in `evalWP`, `oracleQuery` queries an external
oracle language, and `simProg` performs step-charged oracle-free universal simulation. -/
inductive WordProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : WordProg)
  | binary (op : BinOp) (e₁ e₂ : WordProg)
  | ite (c t f : WordProg)
  | letE (v body : WordProg)
  | loopNat (countE init step : WordProg)
  | oracleQuery (q : WordProg)
  | simProg (codeE argE budE : WordProg)
  deriving DecidableEq, Repr

/-- Convenience constructor for `consBit`. -/
abbrev WordProg.consBit (b : Bool) (e : WordProg) : WordProg := .unary (.consBit b) e
/-- Convenience constructor for `headBit`. -/
abbrev WordProg.headBit (e : WordProg) : WordProg := .unary .headBit e
/-- Convenience constructor for `tailW`. -/
abbrev WordProg.tailW (e : WordProg) : WordProg := .unary .tailW e
/-- Convenience constructor for `isNil`. -/
abbrev WordProg.isNil (e : WordProg) : WordProg := .unary .isNil e
/-- Convenience constructor for `fstE`. -/
abbrev WordProg.fstE (e : WordProg) : WordProg := .unary .fstW e
/-- Convenience constructor for `sndE`. -/
abbrev WordProg.sndE (e : WordProg) : WordProg := .unary .sndW e
/-- Convenience constructor for `lenNat`. -/
abbrev WordProg.lenE (e : WordProg) : WordProg := .unary .lenNat e
/-- Convenience constructor for `pow2Bits`. -/
abbrev WordProg.pow2E (e : WordProg) : WordProg := .unary .pow2Bits e
/-- Convenience constructor for `unpairL`. -/
abbrev WordProg.unpairLE (e : WordProg) : WordProg := .unary .unpairL e
/-- Convenience constructor for `unpairR`. -/
abbrev WordProg.unpairRE (e : WordProg) : WordProg := .unary .unpairR e
/-- Convenience constructor for `repTrue`. -/
abbrev WordProg.repTrueE (e : WordProg) : WordProg := .unary .repTrue e
/-- Convenience constructor for `repFalse`. -/
abbrev WordProg.repFalseE (e : WordProg) : WordProg := .unary .repFalse e
/-- Convenience constructor for `nextW`. -/
abbrev WordProg.nextE (e : WordProg) : WordProg := .unary .nextW e
/-- Convenience constructor for `eqWord`. -/
abbrev WordProg.eqE (e₁ e₂ : WordProg) : WordProg := .binary .eqWord e₁ e₂
/-- Convenience constructor for `appendW`. -/
abbrev WordProg.appendE (e₁ e₂ : WordProg) : WordProg := .binary .appendW e₁ e₂
/-- Convenience constructor for `pairW`. -/
abbrev WordProg.pairE (e₁ e₂ : WordProg) : WordProg := .binary .pairW e₁ e₂
/-- Convenience constructor for `addNat`. -/
abbrev WordProg.addE (e₁ e₂ : WordProg) : WordProg := .binary .addNat e₁ e₂
/-- Convenience constructor for `subNat`. -/
abbrev WordProg.subE (e₁ e₂ : WordProg) : WordProg := .binary .subNat e₁ e₂
/-- Convenience constructor for `mulNat`. -/
abbrev WordProg.mulE (e₁ e₂ : WordProg) : WordProg := .binary .mulNat e₁ e₂
/-- Convenience constructor for `ltNat`. -/
abbrev WordProg.ltE (e₁ e₂ : WordProg) : WordProg := .binary .ltNat e₁ e₂
/-- Convenience constructor for `leNat`. -/
abbrev WordProg.leE (e₁ e₂ : WordProg) : WordProg := .binary .leNat e₁ e₂
/-- Convenience constructor for `maxNat`. -/
abbrev WordProg.maxE (e₁ e₂ : WordProg) : WordProg := .binary .maxNat e₁ e₂

/-- Numeric encoding of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0 | .consBit true => 1 | .headBit => 2 | .tailW => 3 | .isNil => 4
  | .fstW => 5 | .sndW => 6 | .lenNat => 7 | .pow2Bits => 8 | .unpairL => 9
  | .unpairR => 10 | .nextW => 11 | .repFalse => 12 | .repTrue => 13

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false | 1 => .consBit true | 2 => .headBit | 3 => .tailW | 4 => .isNil
  | 5 => .fstW | 6 => .sndW | 7 => .lenNat | 8 => .pow2Bits | 9 => .unpairL
  | 10 => .unpairR | 11 => .nextW | 12 => .repFalse | _ => .repTrue

/-- Round-trip law for `UnaryOp`. -/
@[simp] theorem decodeUnaryOp_encode (op : UnaryOp) : decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with | consBit b => cases b <;> rfl | _ => rfl

/-- Numeric encoding of `BinOp`. -/
def encodeBinOp : BinOp → Nat
  | .eqWord => 0 | .appendW => 1 | .pairW => 2 | .addNat => 3 | .subNat => 4
  | .mulNat => 5 | .ltNat => 6 | .leNat => 7 | .maxNat => 8

/-- Left inverse of `encodeBinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqWord | 1 => .appendW | 2 => .pairW | 3 => .addNat | 4 => .subNat
  | 5 => .mulNat | 6 => .ltNat | 7 => .leNat | _ => .maxNat

/-- Round-trip law for `BinOp`. -/
@[simp] theorem decodeBinOp_encode (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Effective Gödel numbering `encodeWordProg : WordProg → Nat` via Cantor pairing. -/
def encodeWordProg : WordProg → Nat
  | .var idx => Nat.pair 0 idx
  | .const w => Nat.pair 1 (encodeWordNat w)
  | .unary op e => Nat.pair 2 (Nat.pair (encodeUnaryOp op) (encodeWordProg e))
  | .binary op e₁ e₂ =>
      Nat.pair 3 (Nat.pair (encodeBinOp op) (Nat.pair (encodeWordProg e₁) (encodeWordProg e₂)))
  | .ite c t f =>
      Nat.pair 4 (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg f)))
  | .letE v body => Nat.pair 5 (Nat.pair (encodeWordProg v) (encodeWordProg body))
  | .loopNat c init step =>
      Nat.pair 6 (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg init) (encodeWordProg step)))
  | .oracleQuery q => Nat.pair 7 (encodeWordProg q)
  | .simProg c a b =>
      Nat.pair 8 (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg a) (encodeWordProg b)))

private theorem unpair_right_lt_of_left_pos {n : Nat} (h : 0 < (Nat.unpair n).1) :
    (Nat.unpair n).2 < n := by
  have heq : Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 = n := Nat.pair_unpair n
  rcases hpair : Nat.unpair n with ⟨a, b⟩
  rw [hpair] at h heq; dsimp only at h heq ⊢
  rw [← heq]; unfold Nat.pair
  split_ifs with hlt
  · have : 2 ≤ b := by omega
    nlinarith
  · have : 1 ≤ a := h; nlinarith

/-- Total effective decoder inverting `encodeWordProg` on every `n : Nat`. -/
def decodeWordProg (n : Nat) : WordProg :=
  if h0 : (Nat.unpair n).1 = 0 then .var (Nat.unpair n).2
  else if h1 : (Nat.unpair n).1 = 1 then .const (decodeWordNat (Nat.unpair n).2)
  else
    have hpay : (Nat.unpair n).2 < n := unpair_right_lt_of_left_pos (by omega)
    let pay := (Nat.unpair n).2
    if (Nat.unpair n).1 = 2 then
      have _ : (Nat.unpair pay).2 < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      .unary (decodeUnaryOp (Nat.unpair pay).1) (decodeWordProg (Nat.unpair pay).2)
    else if (Nat.unpair n).1 = 3 then
      let r := (Nat.unpair pay).2
      have hr : r < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      have _ : (Nat.unpair r).1 < n := lt_of_le_of_lt (Nat.unpair_left_le r) hr
      have _ : (Nat.unpair r).2 < n := lt_of_le_of_lt (Nat.unpair_right_le r) hr
      .binary (decodeBinOp (Nat.unpair pay).1)
        (decodeWordProg (Nat.unpair r).1) (decodeWordProg (Nat.unpair r).2)
    else if (Nat.unpair n).1 = 4 then
      let r := (Nat.unpair pay).2
      have hr : r < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      have _ : (Nat.unpair pay).1 < n := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _ : (Nat.unpair r).1 < n := lt_of_le_of_lt (Nat.unpair_left_le r) hr
      have _ : (Nat.unpair r).2 < n := lt_of_le_of_lt (Nat.unpair_right_le r) hr
      .ite (decodeWordProg (Nat.unpair pay).1)
        (decodeWordProg (Nat.unpair r).1) (decodeWordProg (Nat.unpair r).2)
    else if (Nat.unpair n).1 = 5 then
      have _ : (Nat.unpair pay).1 < n := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _ : (Nat.unpair pay).2 < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      .letE (decodeWordProg (Nat.unpair pay).1) (decodeWordProg (Nat.unpair pay).2)
    else if (Nat.unpair n).1 = 6 then
      let r := (Nat.unpair pay).2
      have hr : r < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      have _ : (Nat.unpair pay).1 < n := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _ : (Nat.unpair r).1 < n := lt_of_le_of_lt (Nat.unpair_left_le r) hr
      have _ : (Nat.unpair r).2 < n := lt_of_le_of_lt (Nat.unpair_right_le r) hr
      .loopNat (decodeWordProg (Nat.unpair pay).1)
        (decodeWordProg (Nat.unpair r).1) (decodeWordProg (Nat.unpair r).2)
    else if (Nat.unpair n).1 = 7 then .oracleQuery (decodeWordProg pay)
    else
      let r := (Nat.unpair pay).2
      have hr : r < n := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      have _ : (Nat.unpair pay).1 < n := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _ : (Nat.unpair r).1 < n := lt_of_le_of_lt (Nat.unpair_left_le r) hr
      have _ : (Nat.unpair r).2 < n := lt_of_le_of_lt (Nat.unpair_right_le r) hr
      .simProg (decodeWordProg (Nat.unpair pay).1)
        (decodeWordProg (Nat.unpair r).1) (decodeWordProg (Nat.unpair r).2)
termination_by n

/-- Round-trip law: `decodeWordProg (encodeWordProg p) = p`. -/
@[simp] theorem decodeWordProg_encodeWordProg (p : WordProg) :
    decodeWordProg (encodeWordProg p) = p := by
  induction p with
  | var _ | const _ => rw [encodeWordProg, decodeWordProg]; simp
  | unary _ _ ih => rw [encodeWordProg, decodeWordProg]; simp [ih]
  | binary _ _ _ ih₁ ih₂ => rw [encodeWordProg, decodeWordProg]; simp [ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => rw [encodeWordProg, decodeWordProg]; simp [ihc, iht, ihf]
  | letE _ _ ihv ihb => rw [encodeWordProg, decodeWordProg]; simp [ihv, ihb]
  | loopNat _ _ _ ihc ihi ihs => rw [encodeWordProg, decodeWordProg]; simp [ihc, ihi, ihs]
  | oracleQuery _ ihq => rw [encodeWordProg, decodeWordProg]; simp [ihq]
  | simProg _ _ _ ihc iha ihb => rw [encodeWordProg, decodeWordProg]; simp [ihc, iha, ihb]

/-- Predicate asserting that a `WordProg` contains no `oracleQuery` instructions. -/
def WordProg.OracleFree : WordProg → Prop
  | .var _ | .const _ => True
  | .unary _ e => e.OracleFree
  | .binary _ e₁ e₂ => e₁.OracleFree ∧ e₂.OracleFree
  | .ite c t f => c.OracleFree ∧ t.OracleFree ∧ f.OracleFree
  | .letE v body => v.OracleFree ∧ body.OracleFree
  | .loopNat c init step => c.OracleFree ∧ init.OracleFree ∧ step.OracleFree
  | .oracleQuery _ => False
  | .simProg c a b => c.OracleFree ∧ a.OracleFree ∧ b.OracleFree

/-- Scope-closedness predicate: every free variable index is strictly less than `depth`. -/
def WordProg.ClosedAt (depth : Nat) : WordProg → Prop
  | .var idx => idx < depth
  | .const _ => True
  | .unary _ e => e.ClosedAt depth
  | .binary _ e₁ e₂ => e₁.ClosedAt depth ∧ e₂.ClosedAt depth
  | .ite c t f => c.ClosedAt depth ∧ t.ClosedAt depth ∧ f.ClosedAt depth
  | .letE v body => v.ClosedAt depth ∧ body.ClosedAt (depth + 1)
  | .loopNat c init step => c.ClosedAt depth ∧ init.ClosedAt depth ∧ step.ClosedAt (depth + 2)
  | .oracleQuery q => q.ClosedAt depth
  | .simProg c a b => c.ClosedAt depth ∧ a.ClosedAt depth ∧ b.ClosedAt depth

/-- Everywhere-false oracle used for deterministic oracle-free execution. -/
def emptyOracle : Lang := fun _ => false

/-- Maximum bit-length of any word in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Lookup in `env` has length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen (env : List Word) (idx : Nat) :
    (env.getD idx []).length ≤ maxEnvLen env := by
  induction env generalizing idx with
  | nil => simp [maxEnvLen]
  | cons w ws ih =>
      cases idx with
      | zero => simp [maxEnvLen]
      | succ k => have := ih k; simp only [List.getD_cons_succ, maxEnvLen]; omega

/-- Result of a terminating step-bounded `WordProg` evaluation: output word `val`, exact
step-and-bit cost `used` (`≤ fuel`), and recorded oracle `queries`. -/
structure EvalRes where
  -- Output binary word.
  val : Word
  -- Exact step-and-bit cost consumed (`≤ fuel`).
  used : Nat
  -- List of oracle queries made during evaluation.
  queries : List Word
  deriving DecidableEq, Repr

mutual
  /-- Step- and bit-charged evaluator for `WordProg` with explicit `fuel`, oracle `O`, and
  de Bruijn environment `env`. Returns `none` on timeout. -/
  def evalWP : Nat → Lang → WordProg → List Word → Option EvalRes
    | 0, _, _, _ => none
    | fuel + 1, O, p, env =>
        match p with
        | .var idx => some ⟨env.getD idx [], 1, []⟩
        | .const w => if w.length + 1 ≤ fuel + 1 then some ⟨w, w.length + 1, []⟩ else none
        | .unary op e =>
            match evalWP fuel O e env with
            | none => none
            | some r =>
                let c := unaryOpCost op r.val
                if r.used + c ≤ fuel then
                  some ⟨evalUnaryOp op r.val, r.used + c + 1, r.queries⟩
                else none
        | .binary op e₁ e₂ =>
            match evalWP fuel O e₁ env with
            | none => none
            | some r₁ =>
                match evalWP (fuel - r₁.used) O e₂ env with
                | none => none
                | some r₂ =>
                    let c := binOpCost op r₁.val r₂.val
                    if r₁.used + r₂.used + c ≤ fuel then
                      some ⟨evalBinOp op r₁.val r₂.val, r₁.used + r₂.used + c + 1,
                        r₁.queries ++ r₂.queries⟩
                    else none
        | .ite c t f =>
            match evalWP fuel O c env with
            | none => none
            | some rc =>
                match evalWP (fuel - rc.used) O (if headBool rc.val then t else f) env with
                | none => none
                | some rb => some ⟨rb.val, rc.used + rb.used + 1, rc.queries ++ rb.queries⟩
        | .letE v body =>
            match evalWP fuel O v env with
            | none => none
            | some rv =>
                match evalWP (fuel - rv.used) O body (rv.val :: env) with
                | none => none
                | some rb => some ⟨rb.val, rv.used + rb.used + 1, rv.queries ++ rb.queries⟩
        | .loopNat cE initE stepE =>
            match evalWP fuel O cE env with
            | none => none
            | some rc =>
                match evalWP (fuel - rc.used) O initE env with
                | none => none
                | some ri =>
                    match evalLoop (fuel - rc.used - ri.used) O stepE env
                        (bitsToNat rc.val) 0 ri.val with
                    | none => none
                    | some rl =>
                        some ⟨rl.val, rc.used + ri.used + rl.used + 1,
                          rc.queries ++ ri.queries ++ rl.queries⟩
        | .oracleQuery q =>
            match evalWP fuel O q env with
            | none => none
            | some rq => some ⟨[O rq.val], rq.used + 1, rq.queries ++ [rq.val]⟩
        | .simProg codeE argE budE =>
            match evalWP fuel O codeE env with
            | none => none
            | some rc =>
                match evalWP (fuel - rc.used) O argE env with
                | none => none
                | some ra =>
                    match evalWP (fuel - rc.used - ra.used) O budE env with
                    | none => none
                    | some rb =>
                        let bud := bitsToNat rb.val
                        let rem := fuel - rc.used - ra.used - rb.used
                        if bud + 4 ≤ rem then
                          let code := decodeWordProg (bitsToNat rc.val)
                          let out :=
                            match evalWP bud emptyOracle code [ra.val] with
                            | some rs => pairWord [true] rs.val
                            | none => pairWord [false] []
                          some ⟨out, rc.used + ra.used + rb.used + bud + 4 + 1,
                            rc.queries ++ ra.queries ++ rb.queries⟩
                        else none

  /-- Counted loop helper for `WordProg.loopNat`, running `remIter` iterations starting at
  index `idx` with accumulator `acc`. -/
  def evalLoop : Nat → Lang → WordProg → List Word → Nat → Nat → Word → Option EvalRes
    | _, _, _, _, 0, _, acc => some ⟨acc, 0, []⟩
    | 0, _, _, _, _ + 1, _, _ => none
    | fuel + 1, O, stepE, env, remIter + 1, idx, acc =>
        match evalWP fuel O stepE (acc :: natToBits idx :: env) with
        | none => none
        | some rs =>
            match evalLoop (fuel - rs.used) O stepE env remIter (idx + 1) rs.val with
            | none => none
            | some rl => some ⟨rl.val, rs.used + rl.used + 1, rs.queries ++ rl.queries⟩
end

/-- Convenience oracle-free evaluation on a single input word `x`. -/
def evalWPFree (fuel : Nat) (p : WordProg) (x : Word) : Option EvalRes :=
  evalWP fuel emptyOracle p [x]

private theorem evalWP_core_bounds :
    ∀ n : Nat,
      (∀ (fuel : Nat) (O : Lang) (p : WordProg) (env : List Word) (r : EvalRes),
        fuel ≤ n → evalWP fuel O p env = some r →
        r.used ≤ fuel ∧ r.val.length ≤ r.used + maxEnvLen env) ∧
      (∀ (fuel : Nat) (O : Lang) (stepE : WordProg) (env : List Word)
          (remIter idx maxIdxLen : Nat) (acc : Word) (r : EvalRes),
        fuel ≤ n →
        (∀ j, idx ≤ j → j < idx + remIter → (natToBits j).length ≤ maxIdxLen) →
        evalLoop fuel O stepE env remIter idx acc = some r →
        r.used ≤ fuel ∧ r.val.length ≤ r.used + max acc.length (max maxIdxLen (maxEnvLen env))) := by
  intro n; induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro f _ _ _ _ hle h
        have h0 : f = 0 := by omega
        subst h0; simp [evalWP] at h
      · intro f _ _ _ m _ _ _ _ hle _ h
        have h0 : f = 0 := by omega
        subst h0
        cases m with
        | zero => simp only [evalLoop, Option.some.injEq] at h; subst h; exact ⟨by simp, by simp⟩
        | succ _ => simp [evalLoop] at h
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro fuel O p env r hle h
        cases fuel with
        | zero => simp [evalWP] at h
        | succ f =>
            have hfn : f ≤ n := by omega
            cases p with
            | var idx =>
                simp only [evalWP, Option.some.injEq] at h; subst h
                have := getD_length_le_maxEnvLen env idx; exact ⟨by simp, by dsimp only; omega⟩
            | const w =>
                simp only [evalWP] at h; split_ifs at h with hw
                · injection h with hr; subst hr; exact ⟨hw, by dsimp only; omega⟩
            | unary op e =>
                simp only [evalWP] at h
                cases he : evalWP f O e env with
                | none => simp [he] at h
                | some re =>
                    simp only [he] at h; split_ifs at h with hc
                    · injection h with hr; subst hr
                      obtain ⟨_, hl⟩ := ih.1 f O e env re hfn he
                      have hu := evalUnaryOp_length_le op re.val; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            | binary op e₁ e₂ =>
                simp only [evalWP] at h
                cases h1 : evalWP f O e₁ env with
                | none => simp [h1] at h
                | some r₁ =>
                    simp only [h1] at h
                    cases h2 : evalWP (f - r₁.used) O e₂ env with
                    | none => simp [h2] at h
                    | some r₂ =>
                        simp only [h2] at h; split_ifs at h with hc
                        · injection h with hr; subst hr
                          have hb := evalBinOp_length_le op r₁.val r₂.val
                          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            | ite c t f'' =>
                simp only [evalWP] at h
                cases hc : evalWP f O c env with
                | none => simp [hc] at h
                | some rc =>
                    simp only [hc] at h
                    cases hb : evalWP (f - rc.used) O (if headBool rc.val then t else f'') env with
                    | none => simp [hb] at h
                    | some rb =>
                        simp only [hb, Option.some.injEq] at h; subst h
                        obtain ⟨hu1, _⟩ := ih.1 f O c env rc hfn hc
                        obtain ⟨hu2, hl2⟩ := ih.1 (f - rc.used) O _ env rb (by omega) hb
                        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            | letE v body =>
                simp only [evalWP] at h
                cases hv : evalWP f O v env with
                | none => simp [hv] at h
                | some rv =>
                    simp only [hv] at h
                    cases hb : evalWP (f - rv.used) O body (rv.val :: env) with
                    | none => simp [hb] at h
                    | some rb =>
                        simp only [hb, Option.some.injEq] at h; subst h
                        obtain ⟨hu1, hl1⟩ := ih.1 f O v env rv hfn hv
                        obtain ⟨hu2, hl2⟩ := ih.1 (f - rv.used) O body (rv.val :: env) rb (by omega) hb
                        have hme : maxEnvLen (rv.val :: env) ≤ rv.used + maxEnvLen env := by
                          simp only [maxEnvLen]; omega
                        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            | loopNat cE initE stepE =>
                simp only [evalWP] at h
                cases hc : evalWP f O cE env with
                | none => simp [hc] at h
                | some rc =>
                    simp only [hc] at h
                    cases hi : evalWP (f - rc.used) O initE env with
                    | none => simp [hi] at h
                    | some ri =>
                        simp only [hi] at h
                        cases hl : evalLoop (f - rc.used - ri.used) O stepE env
                            (bitsToNat rc.val) 0 ri.val with
                        | none => simp [hl] at h
                        | some rl =>
                            simp only [hl, Option.some.injEq] at h; subst h
                            obtain ⟨hu1, hl1⟩ := ih.1 f O cE env rc hfn hc
                            obtain ⟨hu2, hl2⟩ := ih.1 (f - rc.used) O initE env ri (by omega) hi
                            have hidx : ∀ j, 0 ≤ j → j < 0 + bitsToNat rc.val →
                                (natToBits j).length ≤ rc.val.length := fun j _ hj =>
                              natToBits_length_le_of_lt_pow
                                (lt_trans (by omega) (bitsToNat_lt_two_pow rc.val))
                            obtain ⟨hu3, hl3⟩ := ih.2 (f - rc.used - ri.used) O stepE env
                              (bitsToNat rc.val) 0 rc.val.length ri.val rl (by omega) hidx hl
                            have hmax : max ri.val.length (max rc.val.length (maxEnvLen env)) ≤
                                rc.used + ri.used + maxEnvLen env :=
                              max_le (by omega) (max_le (by omega) (by omega))
                            exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            | oracleQuery q =>
                simp only [evalWP] at h
                cases hq : evalWP f O q env with
                | none => simp [hq] at h
                | some rq =>
                    simp only [hq, Option.some.injEq] at h; subst h
                    obtain ⟨hu1, _⟩ := ih.1 f O q env rq hfn hq
                    exact ⟨by dsimp only; omega, by simp; omega⟩
            | simProg cE aE bE =>
                simp only [evalWP] at h
                cases hc : evalWP f O cE env with
                | none => simp [hc] at h
                | some rc =>
                    simp only [hc] at h
                    cases ha : evalWP (f - rc.used) O aE env with
                    | none => simp [ha] at h
                    | some ra =>
                        simp only [ha] at h
                        cases hb : evalWP (f - rc.used - ra.used) O bE env with
                        | none => simp [hb] at h
                        | some rb =>
                            simp only [hb] at h; split_ifs at h with hrem
                            · injection h with hr; subst hr
                              obtain ⟨hu1, _⟩ := ih.1 f O cE env rc hfn hc
                              obtain ⟨hu2, hl2⟩ := ih.1 (f - rc.used) O aE env ra (by omega) ha
                              obtain ⟨hu3, _⟩ :=
                                ih.1 (f - rc.used - ra.used) O bE env rb (by omega) hb
                              have hout : (match evalWP (bitsToNat rb.val) emptyOracle
                                    (decodeWordProg (bitsToNat rc.val)) [ra.val] with
                                  | some rs => pairWord [true] rs.val
                                  | none => pairWord [false] []).length ≤
                                  ra.used + bitsToNat rb.val + 4 + maxEnvLen env := by
                                cases hs : evalWP (bitsToNat rb.val) emptyOracle
                                    (decodeWordProg (bitsToNat rc.val)) [ra.val] with
                                | none => simp [pairWord_length]; omega
                                | some rs =>
                                    obtain ⟨hus, hls⟩ := ih.1 (bitsToNat rb.val) emptyOracle
                                      _ [ra.val] rs (by omega) hs
                                    have hme : maxEnvLen [ra.val] = ra.val.length := by
                                      simp [maxEnvLen]
                                    rw [hme] at hls
                                    simp only [pairWord_length, List.length_singleton]; omega
                              exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro fuel O stepE env remIter idx maxIdxLen acc r hle hidx h
        cases remIter with
        | zero => simp only [evalLoop, Option.some.injEq] at h; subst h; exact ⟨by simp, by simp⟩
        | succ m =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ f =>
                simp only [evalLoop] at h
                cases hs : evalWP f O stepE (acc :: natToBits idx :: env) with
                | none => simp [hs] at h
                | some rs =>
                    simp only [hs] at h
                    cases hl : evalLoop (f - rs.used) O stepE env m (idx + 1) rs.val with
                    | none => simp [hl] at h
                    | some rl =>
                        simp only [hl, Option.some.injEq] at h; subst h
                        obtain ⟨hu1, hl1⟩ :=
                          ih.1 f O stepE (acc :: natToBits idx :: env) rs (by omega) hs
                        obtain ⟨hu2, hl2⟩ := ih.2 (f - rs.used) O stepE env m (idx + 1) maxIdxLen
                          rs.val rl (by omega) (fun j h1 h2 => hidx j (by omega) (by omega)) hl
                        have hnb : (natToBits idx).length ≤ maxIdxLen := hidx idx le_rfl (by omega)
                        have hme : maxEnvLen (acc :: natToBits idx :: env) ≤
                            max acc.length (max maxIdxLen (maxEnvLen env)) := by
                          simp only [maxEnvLen]
                          exact max_le (le_max_left _ _)
                            (max_le (le_trans hnb (le_trans (le_max_left _ _) (le_max_right _ _)))
                              (le_trans (le_max_right _ _) (le_max_right _ _)))
                        have hme2 : max rs.val.length (max maxIdxLen (maxEnvLen env)) ≤
                            rs.used + max acc.length (max maxIdxLen (maxEnvLen env)) :=
                          max_le (by omega) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
                        exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Every terminating `evalWP` consumes at most its given `fuel`. -/
theorem evalWP_used_le {fuel : Nat} {O : Lang} {p : WordProg} {env : List Word} {r : EvalRes}
    (h : evalWP fuel O p env = some r) : r.used ≤ fuel :=
  ((evalWP_core_bounds fuel).1 fuel O p env r le_rfl h).1

/-- Uniform output-length bound for `evalWP`: `r.val.length ≤ r.used + maxEnvLen env`. -/
theorem evalWP_val_length_le {fuel : Nat} {O : Lang} {p : WordProg} {env : List Word}
    {r : EvalRes} (h : evalWP fuel O p env = some r) :
    r.val.length ≤ r.used + maxEnvLen env :=
  ((evalWP_core_bounds fuel).1 fuel O p env r le_rfl h).2

private theorem evalWP_and_loop_fuel_mono :
    ∀ n : Nat,
      (∀ (fuel fuel' : Nat) (O : Lang) (p : WordProg) (env : List Word) (r : EvalRes),
        fuel ≤ n → fuel ≤ fuel' → evalWP fuel O p env = some r → evalWP fuel' O p env = some r) ∧
      (∀ (fuel fuel' : Nat) (O : Lang) (stepE : WordProg) (env : List Word)
          (remIter idx : Nat) (acc : Word) (r : EvalRes),
        fuel ≤ n → fuel ≤ fuel' →
        evalLoop fuel O stepE env remIter idx acc = some r →
        evalLoop fuel' O stepE env remIter idx acc = some r) := by
  intro n; induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro fuel _ _ _ _ _ hle _ h
        have h0 : fuel = 0 := by omega
        subst h0; simp [evalWP] at h
      · intro fuel fuel' _ _ _ remIter _ _ _ hle _ h
        have h0 : fuel = 0 := by omega
        subst h0
        cases remIter with
        | zero => simp [evalLoop] at h ⊢; exact h
        | succ _ => simp [evalLoop] at h
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro fuel fuel' O p env r hle hff' h
        cases fuel with
        | zero => simp [evalWP] at h
        | succ f =>
            cases fuel' with
            | zero => omega
            | succ f' =>
                have hff : f ≤ f' := by omega
                have hfn : f ≤ n := by omega
                cases p with
                | var _ => simpa [evalWP] using h
                | const w =>
                    simp only [evalWP] at h ⊢; split_ifs at h with hw
                    · have hw' : w.length + 1 ≤ f' + 1 := by omega
                      simpa [hw'] using h
                | unary op e =>
                    simp only [evalWP] at h ⊢
                    cases he : evalWP f O e env with
                    | none => simp [he] at h
                    | some re =>
                        have he' := ih.1 f f' O e env re hfn hff he
                        simp only [he] at h; simp only [he']; split_ifs at h with hc
                        · have hc' : re.used + unaryOpCost op re.val ≤ f' := by omega
                          simpa [hc'] using h
                | binary op e₁ e₂ =>
                    simp only [evalWP] at h ⊢
                    cases h1 : evalWP f O e₁ env with
                    | none => simp [h1] at h
                    | some r₁ =>
                        have h1' := ih.1 f f' O e₁ env r₁ hfn hff h1
                        simp only [h1] at h; simp only [h1']
                        cases h2 : evalWP (f - r₁.used) O e₂ env with
                        | none => simp [h2] at h
                        | some r₂ =>
                            have h2' := ih.1 (f - r₁.used) (f' - r₁.used) O e₂ env r₂ (by omega) (by omega) h2
                            simp only [h2] at h; simp only [h2']; split_ifs at h with hc
                            · have hc' : r₁.used + r₂.used + binOpCost op r₁.val r₂.val ≤ f' := by omega
                              simpa [hc'] using h
                | ite c t f'' =>
                    simp only [evalWP] at h ⊢
                    cases hc : evalWP f O c env with
                    | none => simp [hc] at h
                    | some rc =>
                        have hc' := ih.1 f f' O c env rc hfn hff hc
                        simp only [hc] at h; simp only [hc']
                        cases hb : evalWP (f - rc.used) O (if headBool rc.val then t else f'') env with
                        | none => simp [hb] at h
                        | some rb =>
                            have hb' := ih.1 (f - rc.used) (f' - rc.used) O _ env rb (by omega) (by omega) hb
                            simp only [hb] at h; simp only [hb']; exact h
                | letE v body =>
                    simp only [evalWP] at h ⊢
                    cases hv : evalWP f O v env with
                    | none => simp [hv] at h
                    | some rv =>
                        have hv' := ih.1 f f' O v env rv hfn hff hv
                        simp only [hv] at h; simp only [hv']
                        cases hb : evalWP (f - rv.used) O body (rv.val :: env) with
                        | none => simp [hb] at h
                        | some rb =>
                            have hb' := ih.1 (f - rv.used) (f' - rv.used) O body _ rb (by omega) (by omega) hb
                            simp only [hb] at h; simp only [hb']; exact h
                | loopNat cE initE stepE =>
                    simp only [evalWP] at h ⊢
                    cases hc : evalWP f O cE env with
                    | none => simp [hc] at h
                    | some rc =>
                        have hc' := ih.1 f f' O cE env rc hfn hff hc
                        simp only [hc] at h; simp only [hc']
                        cases hi : evalWP (f - rc.used) O initE env with
                        | none => simp [hi] at h
                        | some ri =>
                            have hi' := ih.1 (f - rc.used) (f' - rc.used) O initE env ri (by omega) (by omega) hi
                            simp only [hi] at h; simp only [hi']
                            cases hl : evalLoop (f - rc.used - ri.used) O stepE env (bitsToNat rc.val) 0 ri.val with
                            | none => simp [hl] at h
                            | some rl =>
                                have hl' := ih.2 (f - rc.used - ri.used) (f' - rc.used - ri.used)
                                  O stepE env (bitsToNat rc.val) 0 ri.val rl (by omega) (by omega) hl
                                simp only [hl] at h; simp only [hl']; exact h
                | oracleQuery q =>
                    simp only [evalWP] at h ⊢
                    cases hq : evalWP f O q env with
                    | none => simp [hq] at h
                    | some rq =>
                        have hq' := ih.1 f f' O q env rq hfn hff hq
                        simp only [hq] at h; simp only [hq']; exact h
                | simProg cE aE bE =>
                    simp only [evalWP] at h ⊢
                    cases hc : evalWP f O cE env with
                    | none => simp [hc] at h
                    | some rc =>
                        have hc' := ih.1 f f' O cE env rc hfn hff hc
                        simp only [hc] at h; simp only [hc']
                        cases ha : evalWP (f - rc.used) O aE env with
                        | none => simp [ha] at h
                        | some ra =>
                            have ha' := ih.1 (f - rc.used) (f' - rc.used) O aE env ra (by omega) (by omega) ha
                            simp only [ha] at h; simp only [ha']
                            cases hb : evalWP (f - rc.used - ra.used) O bE env with
                            | none => simp [hb] at h
                            | some rb =>
                                have hb' := ih.1 (f - rc.used - ra.used) (f' - rc.used - ra.used)
                                  O bE env rb (by omega) (by omega) hb
                                simp only [hb] at h; simp only [hb']; split_ifs at h with hrem
                                · have hrem' : bitsToNat rb.val + 4 ≤ f' - rc.used - ra.used - rb.used := by omega
                                  simpa [hrem'] using h
      · intro fuel fuel' O stepE env remIter idx acc r hle hff' h
        cases remIter with
        | zero => simp [evalLoop] at h ⊢; exact h
        | succ m =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ f =>
                cases fuel' with
                | zero => omega
                | succ f' =>
                    simp only [evalLoop] at h ⊢
                    cases hs : evalWP f O stepE (acc :: natToBits idx :: env) with
                    | none => simp [hs] at h
                    | some rs =>
                        have hs' := ih.1 f f' O stepE _ rs (by omega) (by omega) hs
                        simp only [hs] at h; simp only [hs']
                        cases hl : evalLoop (f - rs.used) O stepE env m (idx + 1) rs.val with
                        | none => simp [hl] at h
                        | some rl =>
                            have hl' := ih.2 (f - rs.used) (f' - rs.used) O stepE env m
                              (idx + 1) rs.val rl (by omega) (by omega) hl
                            simp only [hl] at h; simp only [hl']; exact h

/-- Fuel monotonicity for `evalWP`. -/
theorem evalWP_fuel_mono {fuel fuel' : Nat} {O : Lang} {p : WordProg} {env : List Word}
    {r : EvalRes} (hle : fuel ≤ fuel') (h : evalWP fuel O p env = some r) :
    evalWP fuel' O p env = some r :=
  (evalWP_and_loop_fuel_mono fuel).1 fuel fuel' O p env r le_rfl hle h

/-- Oracle-free programs produce identical results under any two oracles. -/
theorem evalWP_oracleFree :
    ∀ (fuel : Nat) (O₁ O₂ : Lang) (p : WordProg) (env : List Word),
      p.OracleFree → evalWP fuel O₁ p env = evalWP fuel O₂ p env := by
  have hmut : ∀ n : Nat,
      (∀ (fuel : Nat) (O₁ O₂ : Lang) (p : WordProg) (env : List Word),
        fuel ≤ n → p.OracleFree → evalWP fuel O₁ p env = evalWP fuel O₂ p env) ∧
      (∀ (fuel : Nat) (O₁ O₂ : Lang) (stepE : WordProg) (env : List Word)
          (remIter idx : Nat) (acc : Word),
        fuel ≤ n → stepE.OracleFree →
        evalLoop fuel O₁ stepE env remIter idx acc = evalLoop fuel O₂ stepE env remIter idx acc) := by
    intro n; induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · intro f _ _ _ _ hle _
          have h0 : f = 0 := by omega
          subst h0; simp [evalWP]
        · intro f _ _ _ _ m _ _ hle _
          have h0 : f = 0 := by omega
          subst h0; cases m <;> simp [evalLoop]
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · intro fuel O₁ O₂ p env hle hof
          cases fuel with
          | zero => simp [evalWP]
          | succ f =>
              have hfn : f ≤ n := by omega
              cases p with
              | var _ | const _ => simp [evalWP]
              | unary _ e => simp only [evalWP, ih.1 f O₁ O₂ e env hfn hof]
              | binary _ e₁ e₂ =>
                  simp only [evalWP, ih.1 f O₁ O₂ e₁ env hfn hof.1]
                  cases h1 : evalWP f O₂ e₁ env with
                  | none => rfl
                  | some r₁ => simp only [ih.1 (f - r₁.used) O₁ O₂ e₂ env (by omega) hof.2]
              | ite c t f'' =>
                  simp only [evalWP, ih.1 f O₁ O₂ c env hfn hof.1]
                  cases hc : evalWP f O₂ c env with
                  | none => rfl
                  | some rc =>
                      have hofb : (if headBool rc.val then t else f'').OracleFree := by
                        split_ifs <;> [exact hof.2.1; exact hof.2.2]
                      simp only [ih.1 (f - rc.used) O₁ O₂ _ env (by omega) hofb]
              | letE v body =>
                  simp only [evalWP, ih.1 f O₁ O₂ v env hfn hof.1]
                  cases hv : evalWP f O₂ v env with
                  | none => rfl
                  | some rv => simp only [ih.1 (f - rv.used) O₁ O₂ body (rv.val :: env) (by omega) hof.2]
              | loopNat cE initE stepE =>
                  simp only [evalWP, ih.1 f O₁ O₂ cE env hfn hof.1]
                  cases hc : evalWP f O₂ cE env with
                  | none => rfl
                  | some rc =>
                      simp only [ih.1 (f - rc.used) O₁ O₂ initE env (by omega) hof.2.1]
                      cases hi : evalWP (f - rc.used) O₂ initE env with
                      | none => rfl
                      | some ri =>
                          simp only [ih.2 (f - rc.used - ri.used) O₁ O₂ stepE env
                            (bitsToNat rc.val) 0 ri.val (by omega) hof.2.2]
              | oracleQuery _ => exact False.elim hof
              | simProg cE aE bE =>
                  simp only [evalWP, ih.1 f O₁ O₂ cE env hfn hof.1]
                  cases hc : evalWP f O₂ cE env with
                  | none => rfl
                  | some rc =>
                      simp only [ih.1 (f - rc.used) O₁ O₂ aE env (by omega) hof.2.1]
                      cases ha : evalWP (f - rc.used) O₂ aE env with
                      | none => rfl
                      | some ra => simp only [ih.1 (f - rc.used - ra.used) O₁ O₂ bE env (by omega) hof.2.2]
        · intro fuel O₁ O₂ stepE env remIter idx acc hle hof
          cases remIter with
          | zero => simp [evalLoop]
          | succ m =>
              cases fuel with
              | zero => simp [evalLoop]
              | succ f =>
                  simp only [evalLoop, ih.1 f O₁ O₂ stepE (acc :: natToBits idx :: env) (by omega) hof]
                  cases hs : evalWP f O₂ stepE (acc :: natToBits idx :: env) with
                  | none => rfl
                  | some rs =>
                      simp only [ih.2 (f - rs.used) O₁ O₂ stepE env m (idx + 1) rs.val (by omega) hof]
  exact fun f O₁ O₂ p env hof => (hmut f).1 f O₁ O₂ p env le_rfl hof

/-- Scope invariance: if `p.ClosedAt env.length`, appending `extra` to `env` does not change
`evalWP`. -/
theorem evalWP_closedAt :
    ∀ (fuel : Nat) (O : Lang) (p : WordProg) (env extra : List Word),
      p.ClosedAt env.length → evalWP fuel O p (env ++ extra) = evalWP fuel O p env := by
  have hmut : ∀ n : Nat,
      (∀ (fuel : Nat) (O : Lang) (p : WordProg) (env extra : List Word),
        fuel ≤ n → p.ClosedAt env.length →
        evalWP fuel O p (env ++ extra) = evalWP fuel O p env) ∧
      (∀ (fuel : Nat) (O : Lang) (stepE : WordProg) (env extra : List Word)
          (remIter idx : Nat) (acc : Word),
        fuel ≤ n → stepE.ClosedAt (env.length + 2) →
        evalLoop fuel O stepE (env ++ extra) remIter idx acc =
        evalLoop fuel O stepE env remIter idx acc) := by
    intro n; induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · intro f _ _ _ _ hle _
          have h0 : f = 0 := by omega
          subst h0; simp [evalWP]
        · intro f _ _ _ _ m _ _ hle _
          have h0 : f = 0 := by omega
          subst h0; cases m <;> simp [evalLoop]
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · intro fuel O p env extra hle hcl
          cases fuel with
          | zero => simp [evalWP]
          | succ f =>
              have hfn : f ≤ n := by omega
              cases p with
              | var idx =>
                  simp only [evalWP, WordProg.ClosedAt] at hcl ⊢
                  have hget : (env ++ extra).getD idx [] = env.getD idx [] := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hcl]
                  rw [hget]
              | const _ => simp [evalWP]
              | unary _ e => simp only [evalWP, ih.1 f O e env extra hfn hcl]
              | binary _ e₁ e₂ =>
                  simp only [evalWP, ih.1 f O e₁ env extra hfn hcl.1]
                  cases h1 : evalWP f O e₁ env with
                  | none => rfl
                  | some r₁ => simp only [ih.1 (f - r₁.used) O e₂ env extra (by omega) hcl.2]
              | ite c t f'' =>
                  simp only [evalWP, ih.1 f O c env extra hfn hcl.1]
                  cases hc : evalWP f O c env with
                  | none => rfl
                  | some rc =>
                      have hclb : (if headBool rc.val then t else f'').ClosedAt env.length := by
                        split_ifs <;> [exact hcl.2.1; exact hcl.2.2]
                      simp only [ih.1 (f - rc.used) O _ env extra (by omega) hclb]
              | letE v body =>
                  simp only [evalWP, ih.1 f O v env extra hfn hcl.1]
                  cases hv : evalWP f O v env with
                  | none => rfl
                  | some rv =>
                      have heq := ih.1 (f - rv.used) O body (rv.val :: env) extra (by omega) hcl.2
                      simp only [List.cons_append] at heq; simp only [heq]
              | loopNat cE initE stepE =>
                  simp only [evalWP, ih.1 f O cE env extra hfn hcl.1]
                  cases hc : evalWP f O cE env with
                  | none => rfl
                  | some rc =>
                      simp only [ih.1 (f - rc.used) O initE env extra (by omega) hcl.2.1]
                      cases hi : evalWP (f - rc.used) O initE env with
                      | none => rfl
                      | some ri =>
                          simp only [ih.2 (f - rc.used - ri.used) O stepE env extra
                            (bitsToNat rc.val) 0 ri.val (by omega) hcl.2.2]
              | oracleQuery q => simp only [evalWP, ih.1 f O q env extra hfn hcl]
              | simProg cE aE bE =>
                  simp only [evalWP, ih.1 f O cE env extra hfn hcl.1]
                  cases hc : evalWP f O cE env with
                  | none => rfl
                  | some rc =>
                      simp only [ih.1 (f - rc.used) O aE env extra (by omega) hcl.2.1]
                      cases ha : evalWP (f - rc.used) O aE env with
                      | none => rfl
                      | some ra => simp only [ih.1 (f - rc.used - ra.used) O bE env extra (by omega) hcl.2.2]
        · intro fuel O stepE env extra remIter idx acc hle hcl
          cases remIter with
          | zero => simp [evalLoop]
          | succ m =>
              cases fuel with
              | zero => simp [evalLoop]
              | succ f =>
                  simp only [evalLoop]
                  have heqs := ih.1 f O stepE (acc :: natToBits idx :: env) extra (by omega)
                    (by simpa using hcl)
                  simp only [List.cons_append] at heqs; simp only [heqs]
                  cases hs : evalWP f O stepE (acc :: natToBits idx :: env) with
                  | none => rfl
                  | some rs =>
                      simp only [ih.2 (f - rs.used) O stepE env extra m (idx + 1) rs.val (by omega) hcl]
  exact fun f O p env extra hcl => (hmut f).1 f O p env extra le_rfl hcl

/-- Compositional evaluation predicate: `p` halts on `env` under oracle `O` within `cost`
steps returning `val`. -/
def EvalAt (O : Lang) (p : WordProg) (env : List Word) (val : Word) (cost : Nat) : Prop :=
  ∃ r : EvalRes, evalWP cost O p env = some r ∧ r.val = val

/-- Monotonicity of `EvalAt` in the step budget. -/
theorem EvalAt.mono {O : Lang} {p : WordProg} {env : List Word} {val : Word} {c c' : Nat}
    (h : EvalAt O p env val c) (hle : c ≤ c') : EvalAt O p env val c' := by
  rcases h with ⟨r, he, hv⟩; exact ⟨r, evalWP_fuel_mono hle he, hv⟩

/-- `EvalAt` rule for variables. -/
theorem evalAt_var (O : Lang) (idx : Nat) (env : List Word) :
    EvalAt O (.var idx) env (env.getD idx []) 1 :=
  ⟨⟨env.getD idx [], 1, []⟩, by simp [evalWP], rfl⟩

/-- `EvalAt` rule for constants. -/
theorem evalAt_const (O : Lang) (w : Word) (env : List Word) :
    EvalAt O (.const w) env w (w.length + 1) :=
  ⟨⟨w, w.length + 1, []⟩, by simp [evalWP], rfl⟩

/-- `EvalAt` rule for unary primitives. -/
theorem evalAt_unary {O : Lang} {op : UnaryOp} {e : WordProg} {env : List Word}
    {v : Word} {c : Nat} (he : EvalAt O e env v c) :
    EvalAt O (.unary op e) env (evalUnaryOp op v) (c + unaryOpCost op v + 1) := by
  rcases he with ⟨r, hr, rfl⟩; have hu := evalWP_used_le hr
  have hr' := evalWP_fuel_mono (by omega : c ≤ c + unaryOpCost op r.val) hr
  refine ⟨⟨evalUnaryOp op r.val, r.used + unaryOpCost op r.val + 1, r.queries⟩, ?_, rfl⟩
  simp only [evalWP, hr', show r.used + unaryOpCost op r.val ≤ c + unaryOpCost op r.val by omega, ↓reduceIte]

/-- `EvalAt` rule for binary primitives. -/
theorem evalAt_binary {O : Lang} {op : BinOp} {e₁ e₂ : WordProg} {env : List Word}
    {v₁ v₂ : Word} {c₁ c₂ : Nat} (h1 : EvalAt O e₁ env v₁ c₁) (h2 : EvalAt O e₂ env v₂ c₂) :
    EvalAt O (.binary op e₁ e₂) env (evalBinOp op v₁ v₂)
      (c₁ + c₂ + binOpCost op v₁ v₂ + 1) := by
  rcases h1 with ⟨r₁, hr₁, rfl⟩; rcases h2 with ⟨r₂, hr₂, rfl⟩
  have hu1 := evalWP_used_le hr₁; have hu2 := evalWP_used_le hr₂
  have hr₁' := evalWP_fuel_mono (by omega : c₁ ≤ c₁ + c₂ + binOpCost op r₁.val r₂.val) hr₁
  have hr₂' := evalWP_fuel_mono (by omega : c₂ ≤ c₁ + c₂ + binOpCost op r₁.val r₂.val - r₁.used) hr₂
  refine ⟨⟨evalBinOp op r₁.val r₂.val, r₁.used + r₂.used + binOpCost op r₁.val r₂.val + 1,
    r₁.queries ++ r₂.queries⟩, ?_, rfl⟩
  simp only [evalWP, hr₁', hr₂',
    show r₁.used + r₂.used + binOpCost op r₁.val r₂.val ≤
      c₁ + c₂ + binOpCost op r₁.val r₂.val by omega, ↓reduceIte]

/-- `EvalAt` rule for conditionals. -/
theorem evalAt_ite {O : Lang} {cE t fE : WordProg} {env : List Word}
    {vc vb : Word} {cc cb : Nat}
    (hc : EvalAt O cE env vc cc) (hb : EvalAt O (if headBool vc then t else fE) env vb cb) :
    EvalAt O (.ite cE t fE) env vb (cc + cb + 1) := by
  rcases hc with ⟨rc, hrc, rfl⟩; rcases hb with ⟨rb, hrb, rfl⟩
  have hu1 := evalWP_used_le hrc
  have hrc' := evalWP_fuel_mono (by omega : cc ≤ cc + cb) hrc
  have hrb' := evalWP_fuel_mono (by omega : cb ≤ cc + cb - rc.used) hrb
  refine ⟨⟨rb.val, rc.used + rb.used + 1, rc.queries ++ rb.queries⟩, ?_, rfl⟩
  simp only [evalWP, hrc', hrb']

/-- `EvalAt` rule for `letE`. -/
theorem evalAt_letE {O : Lang} {vE body : WordProg} {env : List Word}
    {vv vb : Word} {cv cb : Nat}
    (hv : EvalAt O vE env vv cv) (hb : EvalAt O body (vv :: env) vb cb) :
    EvalAt O (.letE vE body) env vb (cv + cb + 1) := by
  rcases hv with ⟨rv, hrv, rfl⟩; rcases hb with ⟨rb, hrb, rfl⟩
  have hu1 := evalWP_used_le hrv
  have hrv' := evalWP_fuel_mono (by omega : cv ≤ cv + cb) hrv
  have hrb' := evalWP_fuel_mono (by omega : cb ≤ cv + cb - rv.used) hrb
  refine ⟨⟨rb.val, rv.used + rb.used + 1, rv.queries ++ rb.queries⟩, ?_, rfl⟩
  simp only [evalWP, hrv', hrb']

/-- `EvalAt` helper for `evalLoop` under a uniform per-iteration cost bound `cStep`. -/
theorem evalLoop_of_step {O : Lang} {stepE : WordProg} {env : List Word}
    (state : Nat → Word) (cStep : Nat) :
    ∀ (remIter idx : Nat),
      (∀ j, idx ≤ j → j < idx + remIter →
        EvalAt O stepE (state j :: natToBits j :: env) (state (j + 1)) cStep) →
      ∃ r : EvalRes,
        evalLoop (remIter * (cStep + 1)) O stepE env remIter idx (state idx) = some r ∧
        r.val = state (idx + remIter)
  | 0, idx, _ => ⟨⟨state idx, 0, []⟩, by simp [evalLoop], by simp⟩
  | m + 1, idx, hstep => by
      obtain ⟨rs, hrs, hvs⟩ := hstep idx le_rfl (by omega)
      have hus := evalWP_used_le hrs
      obtain ⟨rl, hrl, hvl⟩ :=
        evalLoop_of_step state cStep m (idx + 1) (fun j h1 h2 => hstep j (by omega) (by omega))
      have htot : (m + 1) * (cStep + 1) = (cStep + m * (cStep + 1)) + 1 := by ring
      rw [htot]
      have hrs' := evalWP_fuel_mono (by omega : cStep ≤ cStep + m * (cStep + 1)) hrs
      have hrl' := (evalWP_and_loop_fuel_mono _).2 _ _ _ _ _ _ _ _ _ le_rfl
        (by omega : m * (cStep + 1) ≤ cStep + m * (cStep + 1) - rs.used) hrl
      refine ⟨⟨rl.val, rs.used + rl.used + 1, rs.queries ++ rl.queries⟩, ?_, ?_⟩
      · simp only [evalLoop, hrs', hvs, hrl']
      · rw [hvl]; congr 1; omega

/-- `EvalAt` rule for `loopNat`. -/
theorem evalAt_loopNat {O : Lang} {cE initE stepE : WordProg} {env : List Word}
    {vc : Word} {cc c0 cStep : Nat} (state : Nat → Word)
    (hc : EvalAt O cE env vc cc) (hi : EvalAt O initE env (state 0) c0)
    (hs : ∀ j < bitsToNat vc,
      EvalAt O stepE (state j :: natToBits j :: env) (state (j + 1)) cStep) :
    EvalAt O (.loopNat cE initE stepE) env (state (bitsToNat vc))
      (cc + c0 + bitsToNat vc * (cStep + 1) + 1) := by
  rcases hc with ⟨rc, hrc, rfl⟩; rcases hi with ⟨ri, hri, hvi⟩
  have hu1 := evalWP_used_le hrc; have hu2 := evalWP_used_le hri
  obtain ⟨rl, hrl, hvl⟩ := evalLoop_of_step state cStep (bitsToNat rc.val) 0
    (fun j _ hj => hs j (by omega))
  have hrc' := evalWP_fuel_mono (by omega : cc ≤ cc + c0 + bitsToNat rc.val * (cStep + 1)) hrc
  have hri' :=
    evalWP_fuel_mono (by omega : c0 ≤ cc + c0 + bitsToNat rc.val * (cStep + 1) - rc.used) hri
  have hrl' := (evalWP_and_loop_fuel_mono _).2 _ _ _ _ _ _ _ _ _ le_rfl
    (by omega : bitsToNat rc.val * (cStep + 1) ≤
      cc + c0 + bitsToNat rc.val * (cStep + 1) - rc.used - ri.used) hrl
  refine ⟨⟨rl.val, rc.used + ri.used + rl.used + 1, rc.queries ++ ri.queries ++ rl.queries⟩,
    ?_, by simpa using hvl⟩
  simp only [evalWP, hrc', hri', hvi, hrl']

/-- `EvalAt` rule for `oracleQuery`. -/
theorem evalAt_oracleQuery {O : Lang} {q : WordProg} {env : List Word} {vq : Word} {cq : Nat}
    (hq : EvalAt O q env vq cq) : EvalAt O (.oracleQuery q) env [O vq] (cq + 1) := by
  rcases hq with ⟨rq, hrq, rfl⟩
  exact ⟨⟨[O rq.val], rq.used + 1, rq.queries ++ [rq.val]⟩, by simp [evalWP, hrq], rfl⟩

/-- `EvalAt` rule for `simProg` (unified for both halting and timeout outcomes). -/
theorem evalAt_simProg {O : Lang} {cE aE bE : WordProg} {env : List Word}
    {vc va vb : Word} {cc ca cb : Nat}
    (hc : EvalAt O cE env vc cc) (ha : EvalAt O aE env va ca) (hb : EvalAt O bE env vb cb) :
    EvalAt O (.simProg cE aE bE) env
      (match evalWP (bitsToNat vb) emptyOracle (decodeWordProg (bitsToNat vc)) [va] with
       | some rs => pairWord [true] rs.val
       | none => pairWord [false] [])
      (cc + ca + cb + bitsToNat vb + 5) := by
  rcases hc with ⟨rc, hrc, rfl⟩; rcases ha with ⟨ra, hra, rfl⟩; rcases hb with ⟨rb, hrb, rfl⟩
  have hu1 := evalWP_used_le hrc; have hu2 := evalWP_used_le hra; have hu3 := evalWP_used_le hrb
  have hrc' := evalWP_fuel_mono (by omega : cc ≤ cc + ca + cb + bitsToNat rb.val + 4) hrc
  have hra' := evalWP_fuel_mono (by omega : ca ≤ cc + ca + cb + bitsToNat rb.val + 4 - rc.used) hra
  have hrb' :=
    evalWP_fuel_mono (by omega : cb ≤ cc + ca + cb + bitsToNat rb.val + 4 - rc.used - ra.used) hrb
  have hrem : bitsToNat rb.val + 4 ≤
      cc + ca + cb + bitsToNat rb.val + 4 - rc.used - ra.used - rb.used := by omega
  refine ⟨⟨_, rc.used + ra.used + rb.used + bitsToNat rb.val + 4 + 1,
    rc.queries ++ ra.queries ++ rb.queries⟩, ?_, rfl⟩
  simp only [evalWP, hrc', hra', hrb', hrem, ↓reduceIte]

/-- Helper expression extracting the value of a `simProg`, defaulting to `defaultW` on timeout. -/
def simOrDefault (codeE argE budE : WordProg) (defaultW : Word) : WordProg :=
  .letE (.simProg codeE argE budE)
    (.ite (.fstE (.var 0)) (.sndE (.var 0)) (.const defaultW))

/-- Evaluation rule for `simOrDefault`. -/
theorem evalAt_simOrDefault {O : Lang} {cE aE bE : WordProg} {env : List Word}
    {vc va vb : Word} {cc ca cb : Nat} (defaultW : Word)
    (hc : EvalAt O cE env vc cc) (ha : EvalAt O aE env va ca) (hb : EvalAt O bE env vb cb) :
    EvalAt O (simOrDefault cE aE bE defaultW) env
      (match evalWP (bitsToNat vb) emptyOracle (decodeWordProg (bitsToNat vc)) [va] with
       | some rs => rs.val
       | none => defaultW)
      (cc + ca + cb + bitsToNat vb + defaultW.length + 14) := by
  have hsim := evalAt_simProg hc ha hb
  cases hrun : evalWP (bitsToNat vb) emptyOracle (decodeWordProg (bitsToNat vc)) [va] with
  | none =>
      rw [hrun] at hsim
      have hfst : EvalAt O (.fstE (.var 0)) (pairWord [false] [] :: env) [false] 3 := by
        simpa [evalUnaryOp, unaryOpCost] using
          evalAt_unary (op := .fstW) (evalAt_var O 0 (pairWord [false] [] :: env))
      have hbr := evalAt_ite (t := .sndE (.var 0)) (fE := .const defaultW) hfst
        (by simpa using evalAt_const O defaultW (pairWord [false] [] :: env))
      exact (evalAt_letE hsim hbr).mono (by omega)
  | some rs =>
      rw [hrun] at hsim
      have hfst : EvalAt O (.fstE (.var 0)) (pairWord [true] rs.val :: env) [true] 3 := by
        simpa [evalUnaryOp, unaryOpCost] using
          evalAt_unary (op := .fstW) (evalAt_var O 0 (pairWord [true] rs.val :: env))
      have hsnd : EvalAt O (.sndE (.var 0)) (pairWord [true] rs.val :: env) rs.val 3 := by
        simpa [evalUnaryOp, unaryOpCost] using
          evalAt_unary (op := .sndW) (evalAt_var O 0 (pairWord [true] rs.val :: env))
      have hbr := evalAt_ite (t := .sndE (.var 0)) (fE := .const defaultW) hfst (by simpa using hsnd)
      exact (evalAt_letE hsim hbr).mono (by omega)

/-- Concrete syntactic nondeterministic verifier program: an oracle-free `WordProg` `verifier`
evaluated on `pairWord x witness` at `var 0`. -/
structure NDProg where
  -- Underlying deterministic verifier program taking `pairWord x witness` at `var 0`.
  verifier : WordProg
  -- The verifier makes no oracle queries.
  oracleFree : verifier.OracleFree

/-- Acceptance predicate for an `NDProg` with witness length bound `witBound` and verifier
time bound `timeBound`. -/
def NDProg.acceptsIn (V : NDProg) (witBound timeBound : Nat → Nat) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ witBound x.length ∧
    ∃ r : EvalRes, evalWPFree (timeBound x.length) V.verifier (pairWord x w) = some r ∧
      headBool r.val = true

end PNP.BHT91
