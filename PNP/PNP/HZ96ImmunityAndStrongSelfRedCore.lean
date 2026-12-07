/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Immunity, Bi-Immunity, Strong Bi-Immunity, and Strong Self-Reducibility Core

This module establishes the concrete clocked oracle-machine foundation and core immunity
characterizations underlying Lane A. Hemaspaandra and Marius Zimand, *"Strong Self-Reducibility
Precludes Strong Immunity"*, *Mathematical Systems Theory* **29**(5):535–548 (1996,
`doi:10.1007/bf01184814`), together with the classical many-one collision characterizations of
José L. Balcázar and Uwe Schöning, *"Bi-immune sets for complexity classes"*, *Mathematical
Systems Theory* **18**(1):1–10 (1985).

## Architecture

1. **Binary Words, Self-Delimiting Pairing, Bijective Dyadic Enumeration, and Growth Bounds:**
   - Binary words `Word := List Bool`, languages `Lang := Word → Bool`, and self-delimiting
     pairing `pairWord` / `unpairWord` with exact length and injectivity laws.
   - Bijective length-monotone dyadic indexing `dyadicIdx` / `ofDyadicIdx` paired with ripple-carry
     successors `incDyadic` and fixed-width `incFixed`, mapping `{w | w.length ≤ m}` bijectively
     onto `{0, …, 2 ^ (m + 1) - 2}`.
   - Concrete polynomial bounds `PolyBound` closed under addition, scaling, multiplication, and
     composition, together with eventual exponential dominance (`exp_dominates_poly`).
2. **Clocked Syntactic Oracle Program Machine (`HZProg`) and Gödel Numbering:**
   - Finite syntactic word-program AST `HZProg` with explicit bit-level step costs, oracle query
     logging (`oracleQuery`), and step-charged oracle-free universal simulation (`simProg`).
   - Effective injective Gödel numbering `encodeProg` / `decodeProg` (`decodeProg_encodeProg`).
   - Fuel-monotone, oracle-extensional big-step evaluator `evalHZ` / `evalLoop` and compositional
     `EvalTo` judgment, plus syntactic `HZProg` combinators for `PolyFn`, `InP`, and `InEXP`.
3. **Immunity, Bi-Immunity, Strong `P`-Bi-Immunity, and Paddable Cylinders:**
   - Defines `IsInfiniteLang`, `IsPImmune`, `IsPBiImmune`, `HasInfinitePEquivPairs`,
     `FiniteToOne`, `AlmostOneToOne`, and `IsStronglyPBiImmune`.
   - Proves the Balcázar–Schöning finite-to-one characterization of `P`-bi-immunity
     (`bs85_p_bi_immune_iff_every_m_red_finite_to_one`), shows almost-1-to-1 many-one reductions
     imply `P`-bi-immunity (`bs85_almost_one_to_one_implies_bi_immune`), and proves strong
     `P`-bi-immunity blocks infinite `P`-computable many-one collision relations
     (`bs85_strong_bi_immunity_blocks_m_collisions`).
   - Proves no paddable cylinder (instantiated for concrete binary-encoded `SAT` and `QBF`) is
     `P`-immune or strongly `P`-bi-immune.
4. **Strong Self-Reducibility Interfaces (`IsAdaptiveStrongSelfRed`, `IsBTTLogSelfRed`):**
   - Formulates both adaptive ultra-short-query strong self-reducibility and non-adaptive bounded
     truth-table (`k-tt`) logarithmic-shrinkage self-reducibility over `HZProg`.
-/

set_option autoImplicit false

namespace PNP.HZ96ImmunityAndStrongSelfRedCore

/-! ## Section 1: Binary Words, Pairing, Dyadic Indexing, and Growth Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Oracle answering membership queries on binary words. -/
abbrev Oracle := Word → Bool

/-- Complement of a binary language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement of a language is the original language. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Boolean interpretation of a binary word: `true` iff the leading bit is `true`. -/
def headBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Evaluating `headBool` on a singleton bit word `[b]` returns `b`. -/
@[simp] theorem headBool_singleton (b : Bool) : headBool [b] = b := by
  cases b <;> rfl

/-- Evaluating `headBool` on `[]` returns `false`. -/
@[simp] theorem headBool_nil : headBool [] = false := rfl

/-- Self-delimiting unary prefix: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]
      rfl

/-- Any word parsed by `parseUnary` has canonical form `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- Inverse of `pairWord`, returning `none` on malformed encodings. -/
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

/-- Soundness of `unpairWord`: every validly unpaired word equals `pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hp] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
      rw [parseUnary_sound hp, pairWord, htake, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- First projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with
  | none => []
  | some p => p.1

/-- Second projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with
  | none => []
  | some p => p.2

/-- First projection on `pairWord x y`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- Second projection on `pairWord x y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- Encode a finite list of binary words as nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
      match unpairWord xs with
      | none => []
      | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical total decoder inverting `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word :=
  decodeWordListAux xs.length xs

/-- Length of `ws` is bounded by the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih => simp [encodeWordList]; omega

private theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat), ws.length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => by simp [encodeWordList, decodeWordListAux, unpairWord, parseUnary]
  | w :: ws, fuel + 1, hle => by
      simp only [encodeWordList, decodeWordListAux, unpairWord_pairWord]
      rw [decodeWordListAux_encodeWordList ws fuel (by simp at hle; omega)]

/-- Round-trip law: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws _ (list_length_le_encodeWordList ws)

/-- Bijective base-2 (dyadic) index of a binary word, ordered strictly by length. -/
def dyadicIdx : Word → Nat
  | [] => 0
  | b :: bs => 2 * dyadicIdx bs + (if b then 2 else 1)

/-- Inverse of `dyadicIdx`, recovering the unique binary word with dyadic index `n`. -/
def ofDyadicIdx : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: ofDyadicIdx (n / 2)
termination_by n => n

/-- Round-trip law: `ofDyadicIdx (dyadicIdx w) = w`. -/
@[simp] theorem ofDyadicIdx_dyadicIdx (w : Word) : ofDyadicIdx (dyadicIdx w) = w := by
  induction w with
  | nil => simp [dyadicIdx, ofDyadicIdx]
  | cons b bs ih =>
      cases b with
      | false =>
          have h1 : dyadicIdx (false :: bs) = (2 * dyadicIdx bs) + 1 := rfl
          rw [h1, ofDyadicIdx]
          have hmod : (2 * dyadicIdx bs) % 2 = 0 := by omega
          have hdiv : (2 * dyadicIdx bs) / 2 = dyadicIdx bs := by omega
          simp [hmod, hdiv, ih]
      | true =>
          have h1 : dyadicIdx (true :: bs) = (2 * dyadicIdx bs + 1) + 1 := by
            simp [dyadicIdx]
          rw [h1, ofDyadicIdx]
          have hmod : (2 * dyadicIdx bs + 1) % 2 = 1 := by omega
          have hdiv : (2 * dyadicIdx bs + 1) / 2 = dyadicIdx bs := by omega
          simp [hmod, hdiv, ih]

/-- Round-trip law: `dyadicIdx (ofDyadicIdx n) = n`. -/
@[simp] theorem dyadicIdx_ofDyadicIdx (n : Nat) : dyadicIdx (ofDyadicIdx n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [ofDyadicIdx, dyadicIdx]
      | succ m =>
          rw [ofDyadicIdx, dyadicIdx, ih (m / 2) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Injectivity of `dyadicIdx`. -/
theorem dyadicIdx_inj {w₁ w₂ : Word} (h : dyadicIdx w₁ = dyadicIdx w₂) : w₁ = w₂ := by
  have := congrArg ofDyadicIdx h
  simpa using this

/-- Injectivity of `ofDyadicIdx`. -/
theorem ofDyadicIdx_inj {n₁ n₂ : Nat} (h : ofDyadicIdx n₁ = ofDyadicIdx n₂) : n₁ = n₂ := by
  have := congrArg dyadicIdx h
  simpa using this

/-- Exact dyadic index range for a word of length `w.length`:
`2 ^ w.length - 1 ≤ dyadicIdx w ∧ dyadicIdx w < 2 ^ (w.length + 1) - 1`. -/
theorem dyadicIdx_bounds (w : Word) :
    2 ^ w.length - 1 ≤ dyadicIdx w ∧ dyadicIdx w < 2 ^ (w.length + 1) - 1 := by
  induction w with
  | nil => simp [dyadicIdx]
  | cons b bs ih =>
      rcases ih with ⟨hlo, hhi⟩
      have hp1 : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
      have hp2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ]; omega
      have hp3 : 2 ^ (bs.length + 2) = 2 * 2 ^ (bs.length + 1) := by rw [Nat.pow_succ]; omega
      simp only [List.length_cons, dyadicIdx]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Exact characterization of short words via dyadic indices:
`w.length ≤ m ↔ dyadicIdx w < 2 ^ (m + 1) - 1`. -/
theorem length_le_iff_dyadicIdx_lt (w : Word) (m : Nat) :
    w.length ≤ m ↔ dyadicIdx w < 2 ^ (m + 1) - 1 := by
  rcases dyadicIdx_bounds w with ⟨hlo, hhi⟩
  constructor
  · intro hle
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro hlt
    by_contra hgt
    have hge : m + 1 ≤ w.length := by omega
    have hpow : 2 ^ (m + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
    omega

/-- Monotonicity of word length with respect to `dyadicIdx`:
`dyadicIdx w₁ ≤ dyadicIdx w₂ → w₁.length ≤ w₂.length`. -/
theorem length_le_of_dyadicIdx_le {w₁ w₂ : Word} (h : dyadicIdx w₁ ≤ dyadicIdx w₂) :
    w₁.length ≤ w₂.length := by
  rw [length_le_iff_dyadicIdx_lt]
  have h2 := (dyadicIdx_bounds w₂).2
  omega

/-- Strict length inequality implies strict dyadic index inequality. -/
theorem dyadicIdx_lt_of_length_lt {w₁ w₂ : Word} (h : w₁.length < w₂.length) :
    dyadicIdx w₁ < dyadicIdx w₂ := by
  have h1 := (dyadicIdx_bounds w₁).2
  have h2 := (dyadicIdx_bounds w₂).1
  have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length := Nat.pow_le_pow_right (by omega) h
  omega

/-- Word length upper bound in terms of dyadic index: `(ofDyadicIdx n).length ≤ n`. -/
theorem ofDyadicIdx_length_le (n : Nat) : (ofDyadicIdx n).length ≤ n := by
  have h := (dyadicIdx_bounds (ofDyadicIdx n)).1
  rw [dyadicIdx_ofDyadicIdx] at h
  have hpow : (ofDyadicIdx n).length < 2 ^ (ofDyadicIdx n).length := Nat.lt_two_pow_self
  omega

/-- Ripple-carry successor in bijective base 2 (`incDyadic`). -/
def incDyadic : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: incDyadic bs

/-- `incDyadic` increments `dyadicIdx` by exactly `1`. -/
@[simp] theorem dyadicIdx_incDyadic (w : Word) : dyadicIdx (incDyadic w) = dyadicIdx w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [incDyadic, dyadicIdx]
      | true => simp [incDyadic, dyadicIdx, ih]; omega

/-- `incDyadic (ofDyadicIdx n) = ofDyadicIdx (n + 1)`. -/
@[simp] theorem incDyadic_ofDyadicIdx (n : Nat) :
    incDyadic (ofDyadicIdx n) = ofDyadicIdx (n + 1) := by
  apply dyadicIdx_inj
  simp

/-- `incDyadic` increases word length by at most `1`. -/
theorem incDyadic_length_le (w : Word) : (incDyadic w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incDyadic]
  | cons b bs ih =>
      cases b with
      | false => simp [incDyadic]
      | true => simp [incDyadic]; omega

/-- LSB-first binary decoding of a word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Every word `w` satisfies `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Fixed-width LSB-first binary encoding of `n` in exactly `len` bits. -/
def natToFixedBits : Nat → Nat → Word
  | 0, _ => []
  | len + 1, n => (n % 2 == 1) :: natToFixedBits len (n / 2)

/-- `natToFixedBits len n` always has exact length `len`. -/
@[simp] theorem natToFixedBits_length (len n : Nat) : (natToFixedBits len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToFixedBits, ih]

/-- `bitsToNat (natToFixedBits len n) = n % 2 ^ len`. -/
@[simp] theorem bitsToNat_natToFixedBits (len n : Nat) :
    bitsToNat (natToFixedBits len n) = n % 2 ^ len := by
  induction len generalizing n with
  | zero => simp [natToFixedBits, bitsToNat, Nat.mod_one]
  | succ len ih =>
      simp only [natToFixedBits, bitsToNat, ih]
      have hdiv : n % (2 ^ (len + 1)) = n % 2 + 2 * ((n / 2) % 2 ^ len) := by
        have hpos : 0 < 2 ^ len := Nat.pos_of_ne_zero (by positivity)
        have hq := Nat.div_add_mod (n / 2) (2 ^ len)
        have hm := Nat.div_add_mod n 2
        have hlt1 : n % 2 < 2 := Nat.mod_lt n (by omega)
        have hlt2 : (n / 2) % 2 ^ len < 2 ^ len := Nat.mod_lt _ hpos
        have hpow : 2 ^ (len + 1) = 2 * 2 ^ len := by rw [Nat.pow_succ]; omega
        have heq : n = 2 ^ (len + 1) * ((n / 2) / 2 ^ len) + (n % 2 + 2 * ((n / 2) % 2 ^ len)) := by
          rw [hpow]; nlinarith
        have hlt : n % 2 + 2 * ((n / 2) % 2 ^ len) < 2 ^ (len + 1) := by rw [hpow]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0, hdiv]
      · simp [h1, hdiv]

/-- Exact round-trip: `natToFixedBits w.length (bitsToNat w) = w`. -/
@[simp] theorem natToFixedBits_bitsToNat (w : Word) :
    natToFixedBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, bitsToNat, natToFixedBits]
      cases b with
      | false => simp [ih]
      | true =>
          have hm : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
          have hd : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp [hm, hd, ih]

/-- Injectivity of `natToFixedBits len` on `{0, …, 2 ^ len - 1}`. -/
theorem natToFixedBits_inj {len i j : Nat} (hi : i < 2 ^ len) (hj : j < 2 ^ len)
    (heq : natToFixedBits len i = natToFixedBits len j) : i = j := by
  have h := congrArg bitsToNat heq
  simp only [bitsToNat_natToFixedBits, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact h

/-- `natToFixedBits len 0` is `List.replicate len false`. -/
@[simp] theorem natToFixedBits_zero (len : Nat) :
    natToFixedBits len 0 = List.replicate len false := by
  induction len with
  | zero => rfl
  | succ len ih => simp [natToFixedBits, List.replicate_succ, ih]

/-- Fixed-width ripple-carry increment modulo `2 ^ w.length`. -/
def incFixed : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incFixed bs

/-- `incFixed` preserves word length identically. -/
@[simp] theorem incFixed_length (w : Word) : (incFixed w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incFixed, ih]

/-- `incFixed` advances `natToFixedBits len i` to `natToFixedBits len (i + 1)`. -/
@[simp] theorem incFixed_natToFixedBits (len i : Nat) :
    incFixed (natToFixedBits len i) = natToFixedBits len (i + 1) := by
  induction len generalizing i with
  | zero => rfl
  | succ len ih =>
      simp only [natToFixedBits]
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · have h0' : (i + 1) % 2 = 1 := by omega
        have hd : (i + 1) / 2 = i / 2 := by omega
        simp [h0, h0', hd, incFixed]
      · have h1' : (i + 1) % 2 = 0 := by omega
        have hd : (i + 1) / 2 = i / 2 + 1 := by omega
        simp [h1, h1', hd, incFixed, ih]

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
      rw [encodeWordNat, decodeWordNat]
      simp only [Nat.unpair_pair]
      cases b <;> simp [ih]

/-- Concrete polynomial bound `m ↦ coeff * (m + 1) ^ deg + coeff`. -/
structure PolyBound where
  -- Leading multiplicative and additive constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a polynomial bound at input length `m`. -/
def PolyBound.eval (p : PolyBound) (m : Nat) : Nat :=
  p.coeff * (m + 1) ^ p.deg + p.coeff

/-- Constant polynomial bound `m ↦ 2 * c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `m ↦ c * (m + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Pointwise upper-bound sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Scale a polynomial bound by a constant factor `k`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg⟩

/-- Pointwise upper-bound product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨2 * p.coeff * q.coeff + p.coeff + q.coeff, p.deg + q.deg⟩

/-- Composition upper bound for polynomial bounds: `p.eval (q.eval m) ≤ (p.comp q).eval m`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in its argument. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  have hp : (a + 1) ^ p.deg ≤ (b + 1) ^ p.deg := Nat.pow_le_pow_left (by omega) p.deg
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.coeff hp) p.coeff

/-- Every constant `c` is bounded by `(PolyBound.const c).eval m`. -/
theorem PolyBound.le_const (c m : Nat) : c ≤ (PolyBound.const c).eval m := by
  simp [PolyBound.const, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the sum of two polynomial bounds. -/
theorem PolyBound.add_le (p q : PolyBound) (m : Nat) :
    p.eval m + q.eval m ≤ (p.add q).eval m := by
  unfold PolyBound.eval PolyBound.add
  dsimp only
  have h1 : (m + 1) ^ p.deg ≤ (m + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (m + 1) ^ q.deg ≤ (m + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hm1 := Nat.mul_le_mul_left p.coeff h1
  have hm2 := Nat.mul_le_mul_left q.coeff h2
  rw [Nat.add_mul]
  omega

/-- `PolyBound.scale` equals scalar multiplication of `PolyBound.eval`. -/
theorem PolyBound.scale_eval (k : Nat) (p : PolyBound) (m : Nat) :
    k * p.eval m = (p.scale k).eval m := by
  simp [PolyBound.scale, PolyBound.eval, Nat.mul_add, Nat.mul_assoc]

/-- `PolyBound.mul` upper-bounds the product of two polynomial bounds. -/
theorem PolyBound.mul_le (p q : PolyBound) (m : Nat) :
    p.eval m * q.eval m ≤ (p.mul q).eval m := by
  unfold PolyBound.eval PolyBound.mul
  dsimp only
  set A := (m + 1) ^ p.deg
  set B := (m + 1) ^ q.deg
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hAB : (m + 1) ^ (p.deg + q.deg) = A * B := by simp [A, B, Nat.pow_add]
  rw [hAB]
  have h1 : A + B ≤ A * B + 1 := by nlinarith
  have h2 : (p.coeff * A + p.coeff) * (q.coeff * B + q.coeff) =
      p.coeff * q.coeff * (A * B + A + B + 1) := by ring
  rw [h2]
  have h3 : p.coeff * q.coeff * (A * B + A + B + 1) ≤
      p.coeff * q.coeff * (2 * (A * B) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : p.coeff * q.coeff * (2 * (A * B) + 2) =
      2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff := by ring
  rw [h4] at h3
  have h5 : 2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff ≤
      (2 * p.coeff * q.coeff + p.coeff + q.coeff) * (A * B) +
        (2 * p.coeff * q.coeff + p.coeff + q.coeff) := by nlinarith
  omega

/-- `PolyBound.comp` upper-bounds composition `p.eval (q.eval m)`. -/
theorem PolyBound.comp_le (p q : PolyBound) (m : Nat) :
    p.eval (q.eval m) ≤ (p.comp q).eval m := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have hq : q.eval m + 1 ≤ (2 * q.coeff + 1) * (m + 1) ^ q.deg := by
    unfold PolyBound.eval
    have h1 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hp : (q.eval m + 1) ^ p.deg ≤ ((2 * q.coeff + 1) * (m + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hq p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hp
  have hmul := Nat.mul_le_mul_left p.coeff hp
  rw [← Nat.mul_assoc] at hmul
  have hpow1 : 1 ≤ (m + 1) ^ (p.deg * q.deg) := Nat.one_le_pow _ _ (by omega)
  have hadd : p.coeff ≤ p.coeff * (m + 1) ^ (p.deg * q.deg) := by nlinarith
  have hle1 : p.coeff * (2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg) + p.coeff ≤
      (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) * (m + 1) ^ (p.deg * q.deg) := by
    rw [Nat.add_mul]; omega
  have hmul' : p.coeff * (q.coeff * (m + 1) ^ q.deg + q.coeff + 1) ^ p.deg ≤
      p.coeff * (2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg) := by
    simpa [PolyBound.eval] using hmul
  omega

/-- Helper: `m + 1 ≤ 2 ^ m` for every `m : Nat`. -/
theorem add_one_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Helper: for any `k : Nat`, `(m + 1) ^ k ≤ 2 ^ (k * m)`. -/
theorem pow_le_two_pow_mul (k m : Nat) : (m + 1) ^ k ≤ 2 ^ (k * m) := by
  calc (m + 1) ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left (add_one_le_two_pow m) k
    _ = 2 ^ (m * k) := (Nat.pow_mul 2 m k).symm
    _ = 2 ^ (k * m) := by rw [Nat.mul_comm]

/-- Helper: every `PolyBound` is bounded by `2 ^ (c * (m + 1) + c)` for a constant `c`. -/
theorem PolyBound.le_exp (p : PolyBound) :
    ∃ c : Nat, ∀ m : Nat, p.eval m ≤ 2 ^ (c * (m + 1) + c) := by
  refine ⟨p.coeff + p.deg + 2, fun m => ?_⟩
  unfold PolyBound.eval
  have h1 : p.coeff ≤ 2 ^ p.coeff := le_trans (Nat.le_succ _) (add_one_le_two_pow p.coeff)
  have h2 : (m + 1) ^ p.deg ≤ 2 ^ (p.deg * m) := pow_le_two_pow_mul p.deg m
  have h3 : p.coeff * (m + 1) ^ p.deg ≤ 2 ^ p.coeff * 2 ^ (p.deg * m) :=
    Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add] at h3
  have hexp1 : p.coeff + p.deg * m + 1 ≤ (p.coeff + p.deg + 2) * (m + 1) + (p.coeff + p.deg + 2) := by
    nlinarith
  have h4 : 2 ^ (p.coeff + p.deg * m) + 2 ^ (p.coeff + p.deg * m) = 2 ^ (p.coeff + p.deg * m + 1) := by
    rw [Nat.pow_succ]; omega
  have h5 : p.coeff ≤ 2 ^ (p.coeff + p.deg * m) :=
    le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  calc p.coeff * (m + 1) ^ p.deg + p.coeff
      ≤ 2 ^ (p.coeff + p.deg * m) + 2 ^ (p.coeff + p.deg * m) := Nat.add_le_add h3 h5
    _ = 2 ^ (p.coeff + p.deg * m + 1) := h4
    _ ≤ 2 ^ ((p.coeff + p.deg + 2) * (m + 1) + (p.coeff + p.deg + 2)) :=
        Nat.pow_le_pow_right (by omega) hexp1

/-- Helper: for any `r ≥ 1`, `2 ^ m` eventually dominates `m ^ r` — concretely,
`k * (m + 1) ^ d ≤ 2 ^ m` for all sufficiently large `m`. -/
private theorem two_pow_dominates_pow (d : Nat) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → (m + 1) ^ d ≤ 2 ^ (m / 2) := by
  cases d with
  | zero => exact ⟨0, fun m _ => Nat.one_le_pow _ _ (by omega)⟩
  | succ d =>
      let K := 2 * (d + 1)
      have hlin : ∀ c : Nat, ∃ M : Nat, ∀ t : Nat, M ≤ t → c * (t + 1) ≤ 2 ^ t := by
        intro c
        refine ⟨2 * c + 4, fun t ht => ?_⟩
        have hsq : ∀ u : Nat, 4 ≤ u → u * u ≤ 2 ^ u := by
          intro u hu
          induction u with
          | zero => omega
          | succ u ihu =>
              by_cases h4 : u < 4
              · have hu4 : u = 3 := by omega
                subst hu4; decide
              · have ih4 := ihu (by omega)
                rw [Nat.pow_succ]
                nlinarith
        have htsq := hsq t (by omega)
        nlinarith
      rcases hlin (2 * K) with ⟨M, hM⟩
      refine ⟨max (2 * K * M) (4 * K), fun m hm => ?_⟩
      let t := m / K
      have hMt : M ≤ t := by
        have h1 : 2 * K * M ≤ m := le_trans (le_max_left _ _) hm
        have hKpos : 0 < K := by dsimp [K]; omega
        have h2 : M * K ≤ m := by nlinarith
        exact (Nat.le_div_iff_mul_le hKpos).mpr h2
      have htlin : 2 * K * (t + 1) ≤ 2 ^ t := hM t hMt
      have hmle : m + 1 ≤ 2 * K * (t + 1) := by
        have hKpos : 0 < K := by dsimp [K]; omega
        have hdiv := Nat.div_add_mod m K
        have hmod := Nat.mod_lt m hKpos
        have : m < K * (t + 1) := by dsimp [t]; nlinarith
        nlinarith
      have hbase : m + 1 ≤ 2 ^ t := le_trans hmle htlin
      have hpow : (m + 1) ^ (d + 1) ≤ (2 ^ t) ^ (d + 1) := Nat.pow_le_pow_left hbase (d + 1)
      rw [← Nat.pow_mul] at hpow
      have hexp : t * (d + 1) ≤ m / 2 := by
        have h1 : 2 * (t * (d + 1)) = K * t := by dsimp [K]; ring
        have h2 : K * t ≤ m := Nat.mul_div_le m K
        omega
      exact le_trans hpow (Nat.pow_le_pow_right (by omega) hexp)

/-- Eventual exponential dominance: for every polynomial bound `p : PolyBound`, there exists a
threshold `N₀` such that `p.eval m < 2 ^ m` for all `m ≥ N₀`. -/
theorem exp_dominates_poly (p : PolyBound) :
    ∃ N₀ : Nat, ∀ m : Nat, N₀ ≤ m → p.eval m < 2 ^ m := by
  rcases two_pow_dominates_pow p.deg with ⟨N₁, hN₁⟩
  refine ⟨max N₁ (2 * (p.coeff + 2) + 4), fun m hm => ?_⟩
  have h1 : (m + 1) ^ p.deg ≤ 2 ^ (m / 2) := hN₁ m (le_trans (le_max_left _ _) hm)
  have h2 : p.coeff + 1 ≤ m / 2 := by
    have : 2 * (p.coeff + 2) + 4 ≤ m := le_trans (le_max_right _ _) hm
    omega
  have h3 : 2 * p.coeff + 1 ≤ 2 ^ (m / 2) := by
    have ha : m / 2 + 1 ≤ 2 ^ (m / 2) := add_one_le_two_pow (m / 2)
    have h4 : p.coeff + 2 ≤ m / 2 := by
      have : 2 * (p.coeff + 2) + 4 ≤ m := le_trans (le_max_right _ _) hm
      omega
    -- `2 * (p.coeff + 1) ≤ 2 ^ (p.coeff + 2) ≤ 2 ^ (m / 2)`
    have hpow : 2 * p.coeff + 1 < 2 ^ (p.coeff + 2) := by
      have hlin := add_one_le_two_pow (p.coeff + 1)
      rw [Nat.pow_succ]; omega
    exact le_trans (Nat.le_of_lt hpow) (Nat.pow_le_pow_right (by omega) h4)
  unfold PolyBound.eval
  have hpow1 : 1 ≤ (m + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
  have hmul : p.coeff * (m + 1) ^ p.deg + p.coeff < (2 * p.coeff + 1) * (m + 1) ^ p.deg := by
    nlinarith
  have hprod : (2 * p.coeff + 1) * (m + 1) ^ p.deg ≤ 2 ^ (m / 2) * 2 ^ (m / 2) :=
    Nat.mul_le_mul h3 h1
  rw [← Nat.pow_add] at hprod
  have hhalf : m / 2 + m / 2 ≤ m := by omega
  exact lt_of_lt_of_le hmul (le_trans hprod (Nat.pow_le_pow_right (by omega) hhalf))

/-! ## Section 2: Clocked Syntactic Oracle Program Machine (`HZProg`) -/

/-- Unary bit-word primitives of `HZProg`. -/
inductive UnaryOp : Type where
  -- Prepend a constant bit `b`.
  | consBit (b : Bool)
  -- Extract the leading bit as a singleton word (or `[]` on empty input).
  | headBit
  -- Drop the leading bit.
  | tailW
  -- Return `[true]` iff the word is empty, else `[false]`.
  | isNil
  -- First component of a self-delimiting `pairWord`.
  | fstW
  -- Second component of a self-delimiting `pairWord`.
  | sndW
  -- Bijective base-2 ripple-carry successor.
  | incDyadic
  -- Fixed-width ripple-carry successor.
  | incFixed
  -- Boolean negation of `headBool`.
  | notBit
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
  | .incDyadic, v => incDyadic v
  | .incFixed, v => incFixed v
  | .notBit, v => [!headBool v]

/-- Explicit linear bit-scan step cost of unary primitives beyond the `1`-step dispatch charge. -/
def unaryOpCost : UnaryOp → Word → Nat
  | .consBit _, _ => 0
  | .headBit, _ => 0
  | .tailW, _ => 0
  | .isNil, _ => 0
  | .fstW, v => v.length
  | .sndW, v => v.length
  | .incDyadic, v => v.length
  | .incFixed, v => v.length
  | .notBit, _ => 0

/-- Output length bound for unary primitives. -/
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
  | incDyadic => exact incDyadic_length_le v
  | incFixed => simp [evalUnaryOp]
  | notBit => simp [evalUnaryOp]

/-- Binary bit-word primitives of `HZProg`. -/
inductive BinOp : Type where
  -- Exact binary word equality test returning `[v₁ == v₂]`.
  | eqWord
  -- Word concatenation `v₁ ++ v₂`.
  | appendW
  -- Self-delimiting pairing `pairWord v₁ v₂`.
  | pairW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂

/-- Explicit bit-write step cost of binary primitives beyond the `1`-step dispatch charge. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is bounded by `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete syntactic clocked oracle word-machine program. -/
inductive HZProg : Type where
  -- De Bruijn environment variable lookup.
  | var (idx : Nat)
  -- Constant binary word literal.
  | const (w : Word)
  -- Unary bit-word operation.
  | unary (op : UnaryOp) (e : HZProg)
  -- Binary bit-word operation.
  | binary (op : BinOp) (e₁ e₂ : HZProg)
  -- Conditional branch testing `headBool` of `c`.
  | ite (c t f : HZProg)
  -- Local lexical binding pushing `v` onto index `0`.
  | letE (v body : HZProg)
  -- Bounded fold over the bits of `xs`, updating accumulator `acc` via `step` in `[b] :: acc :: env`.
  | loopBits (xs init step : HZProg)
  -- Adaptive oracle query logging `q` and returning `[O q]`.
  | oracleQuery (q : HZProg)
  -- Step-charged oracle-free universal simulation of `decodeProg (dyadicIdx code)` on `arg`
  -- with fuel `bud.length`.
  | simProg (codeE argE budE : HZProg)
  deriving DecidableEq, Repr

/-- Predicate asserting a program contains no `oracleQuery` instructions. -/
def OracleFree : HZProg → Prop
  | .var _ => True
  | .const _ => True
  | .unary _ e => OracleFree e
  | .binary _ e₁ e₂ => OracleFree e₁ ∧ OracleFree e₂
  | .ite c t f => OracleFree c ∧ OracleFree t ∧ OracleFree f
  | .letE v body => OracleFree v ∧ OracleFree body
  | .loopBits xs init step => OracleFree xs ∧ OracleFree init ∧ OracleFree step
  | .oracleQuery _ => False
  | .simProg c a b => OracleFree c ∧ OracleFree a ∧ OracleFree b

/-- Numeric encoding of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6
  | .incDyadic => 7
  | .incFixed => 8
  | .notBit => 9

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false
  | 1 => .consBit true
  | 2 => .headBit
  | 3 => .tailW
  | 4 => .isNil
  | 5 => .fstW
  | 6 => .sndW
  | 7 => .incDyadic
  | 8 => .incFixed
  | _ => .notBit

/-- Round-trip law for `UnaryOp`. -/
@[simp] theorem decodeUnaryOp_encode (op : UnaryOp) : decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with
  | consBit b => cases b <;> rfl
  | _ => rfl

/-- Numeric encoding of `BinOp`. -/
def encodeBinOp : BinOp → Nat
  | .eqWord => 0
  | .appendW => 1
  | .pairW => 2

/-- Left inverse of `encodeBinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqWord
  | 1 => .appendW
  | _ => .pairW

/-- Round-trip law for `BinOp`. -/
@[simp] theorem decodeBinOp_encode (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Effective Gödel numbering `encodeProg : HZProg → Nat` via Cantor pairing. -/
def encodeProg : HZProg → Nat
  | .var idx => Nat.pair 0 idx
  | .const w => Nat.pair 1 (encodeWordNat w)
  | .unary op e => Nat.pair 2 (Nat.pair (encodeUnaryOp op) (encodeProg e))
  | .binary op e₁ e₂ =>
      Nat.pair 3 (Nat.pair (encodeBinOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)))
  | .ite c t f => Nat.pair 4 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)))
  | .letE v body => Nat.pair 5 (Nat.pair (encodeProg v) (encodeProg body))
  | .loopBits xs init step =>
      Nat.pair 6 (Nat.pair (encodeProg xs) (Nat.pair (encodeProg init) (encodeProg step)))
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

/-- Total effective Gödel decoder inverting `encodeProg` on every `n : Nat`. -/
def decodeProg (n : Nat) : HZProg :=
  let tag := (Nat.unpair n).1
  let pay := (Nat.unpair n).2
  if h0 : tag = 0 then .var pay
  else if h1 : tag = 1 then .const (decodeWordNat pay)
  else if h2 : tag = 2 then
    have _ : (Nat.unpair pay).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; omega
    .unary (decodeUnaryOp (Nat.unpair pay).1) (decodeProg (Nat.unpair pay).2)
  else if h3 : tag = 3 then
    let r := (Nat.unpair pay).2
    have _ : (Nat.unpair r).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_left_le r; omega
    have _ : (Nat.unpair r).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_right_le r; omega
    .binary (decodeBinOp (Nat.unpair pay).1)
      (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if h4 : tag = 4 then
    let r := (Nat.unpair pay).2
    have _ : (Nat.unpair pay).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_left_le pay; omega
    have _ : (Nat.unpair r).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_left_le r; omega
    have _ : (Nat.unpair r).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_right_le r; omega
    .ite (decodeProg (Nat.unpair pay).1)
      (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if h5 : tag = 5 then
    have _ : (Nat.unpair pay).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_left_le pay; omega
    have _ : (Nat.unpair pay).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; omega
    .letE (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair pay).2)
  else if h6 : tag = 6 then
    let r := (Nat.unpair pay).2
    have _ : (Nat.unpair pay).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_left_le pay; omega
    have _ : (Nat.unpair r).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_left_le r; omega
    have _ : (Nat.unpair r).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) (by omega)
      have := Nat.unpair_right_le pay; have := Nat.unpair_right_le r; omega
    .loopBits (decodeProg (Nat.unpair pay).1)
      (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if h7 : tag = 7 then
    have _ : pay < n := unpair_right_lt_of_left_pos (n := n) (by omega)
    .oracleQuery (decodeProg pay)
  else
    let r := (Nat.unpair pay).2
    have hpos : 0 < tag := by omega
    have _ : (Nat.unpair pay).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) hpos
      have := Nat.unpair_left_le pay; omega
    have _ : (Nat.unpair r).1 < n := by
      have := unpair_right_lt_of_left_pos (n := n) hpos
      have := Nat.unpair_right_le pay; have := Nat.unpair_left_le r; omega
    have _ : (Nat.unpair r).2 < n := by
      have := unpair_right_lt_of_left_pos (n := n) hpos
      have := Nat.unpair_right_le pay; have := Nat.unpair_right_le r; omega
    .simProg (decodeProg (Nat.unpair pay).1)
      (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
termination_by n

/-- Round-trip Gödel decoding theorem: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : HZProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | var idx => rw [encodeProg, decodeProg]; simp
  | const w => rw [encodeProg, decodeProg]; simp
  | unary op e ih => rw [encodeProg, decodeProg]; simp [ih]
  | binary op e₁ e₂ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [ih₁, ih₂]
  | ite c t f ihc iht ihf => rw [encodeProg, decodeProg]; simp [ihc, iht, ihf]
  | letE v body ihv ihb => rw [encodeProg, decodeProg]; simp [ihv, ihb]
  | loopBits xs init step ihx ihi ihs => rw [encodeProg, decodeProg]; simp [ihx, ihi, ihs]
  | oracleQuery q ihq => rw [encodeProg, decodeProg]; simp [ihq]
  | simProg c a b ihc iha ihb => rw [encodeProg, decodeProg]; simp [ihc, iha, ihb]

/-- Maximum word length occurring in an environment list. -/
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
      | succ i =>
          have := ih i
          simp only [List.getD_cons_succ, maxEnvLen]
          omega

mutual
/-- Fuel-indexed big-step evaluator for `HZProg`, returning `(value, stepsUsed, loggedQueries)`.
Every primitive charges explicit bit-level step cost, `oracleQuery` logs its argument, and
`simProg` performs step-charged oracle-free universal simulation. -/
def evalHZ (O : Oracle) (p : HZProg) (env : List Word) (fuel : Nat) :
    Option (Word × Nat × List Word) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match p with
      | .var idx => some (env.getD idx [], 1, [])
      | .const w =>
          if w.length + 1 ≤ fuel' + 1 then some (w, w.length + 1, []) else none
      | .unary op e =>
          match evalHZ O e env fuel' with
          | none => none
          | some (v, s, qs) =>
              let cost := unaryOpCost op v
              if s + cost + 1 ≤ fuel' + 1 then
                some (evalUnaryOp op v, s + cost + 1, qs)
              else none
      | .binary op e₁ e₂ =>
          match evalHZ O e₁ env fuel' with
          | none => none
          | some (v₁, s₁, qs₁) =>
              match evalHZ O e₂ env (fuel' - s₁) with
              | none => none
              | some (v₂, s₂, qs₂) =>
                  let cost := binOpCost op v₁ v₂
                  if s₁ + s₂ + cost + 1 ≤ fuel' + 1 then
                    some (evalBinOp op v₁ v₂, s₁ + s₂ + cost + 1, qs₁ ++ qs₂)
                  else none
      | .ite c t f =>
          match evalHZ O c env fuel' with
          | none => none
          | some (vc, sc, qsc) =>
              let branch := if headBool vc then t else f
              match evalHZ O branch env (fuel' - sc) with
              | none => none
              | some (vr, sr, qsr) =>
                  if sc + sr + 1 ≤ fuel' + 1 then
                    some (vr, sc + sr + 1, qsc ++ qsr)
                  else none
      | .letE v body =>
          match evalHZ O v env fuel' with
          | none => none
          | some (vv, sv, qsv) =>
              match evalHZ O body (vv :: env) (fuel' - sv) with
              | none => none
              | some (vb, sb, qsb) =>
                  if sv + sb + 1 ≤ fuel' + 1 then
                    some (vb, sv + sb + 1, qsv ++ qsb)
                  else none
      | .loopBits xs init step =>
          match evalHZ O xs env fuel' with
          | none => none
          | some (ws, s₁, qs₁) =>
              match evalHZ O init env (fuel' - s₁) with
              | none => none
              | some (acc₀, s₂, qs₂) =>
                  match evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                  | none => none
                  | some (accF, s₃, qs₃) =>
                      if s₁ + s₂ + s₃ + 1 ≤ fuel' + 1 then
                        some (accF, s₁ + s₂ + s₃ + 1, qs₁ ++ qs₂ ++ qs₃)
                      else none
      | .oracleQuery q =>
          match evalHZ O q env fuel' with
          | none => none
          | some (vq, sq, qsq) =>
              if sq + 1 ≤ fuel' + 1 then
                some ([O vq], sq + 1, qsq ++ [vq])
              else none
      | .simProg codeE argE budE =>
          match evalHZ O codeE env fuel' with
          | none => none
          | some (vc, sc, qsc) =>
              match evalHZ O argE env (fuel' - sc) with
              | none => none
              | some (va, sa, qsa) =>
                  match evalHZ O budE env (fuel' - sc - sa) with
                  | none => none
                  | some (vb, sb, qsb) =>
                      let rem := fuel' - sc - sa - sb
                      if vb.length + va.length + 1 ≤ rem then
                        let charge := vb.length + va.length + 1
                        let outW :=
                          match evalHZ (fun _ => false) (decodeProg (dyadicIdx vc)) [va] vb.length with
                          | none => []
                          | some (vr, _, _) => true :: vr
                        if sc + sa + sb + charge + 1 ≤ fuel' + 1 then
                          some (outW, sc + sa + sb + charge + 1, qsc ++ qsa ++ qsb)
                        else none
                      else none
termination_by 2 * fuel
decreasing_by all_goals omega

/-- Auxiliary bit-fold evaluator for `HZProg.loopBits`. -/
def evalLoop (O : Oracle) (step : HZProg) (env : List Word)
    (ws : List Bool) (acc : Word) (rem : Nat) : Option (Word × Nat × List Word) :=
  match ws with
  | [] => some (acc, 0, [])
  | b :: bs =>
      match evalHZ O step ([b] :: acc :: env) rem with
      | none => none
      | some (acc', st, qs') =>
          if 1 ≤ st ∧ st ≤ rem then
            match evalLoop O step env bs acc' (rem - st) with
            | none => none
            | some (accF, sRest, qsRest) =>
                if st + sRest ≤ rem then
                  some (accF, st + sRest, qs' ++ qsRest)
                else none
          else none
termination_by 2 * rem + 1
decreasing_by all_goals omega
end

/-- Step-count bounds for `evalHZ` and `evalLoop`: every terminating `evalHZ` run uses between
`1` and `fuel` steps, and every terminating `evalLoop` run uses at most `rem` steps. -/
theorem evalHZ_evalLoop_steps_bounds (O : Oracle) :
    ∀ k : Nat,
      (∀ (p : HZProg) (env : List Word) (fuel : Nat) (v : Word) (s : Nat) (qs : List Word),
        2 * fuel ≤ k → evalHZ O p env fuel = some (v, s, qs) → 1 ≤ s ∧ s ≤ fuel) ∧
      (∀ (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (rem : Nat)
          (v : Word) (s : Nat) (qs : List Word),
        2 * rem + 1 ≤ k → evalLoop O step env ws acc rem = some (v, s, qs) → s ≤ rem) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun p env fuel v s qs hk hev => ?_, fun _ _ _ _ rem _ _ _ hk _ => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k _ =>
      refine ⟨fun p env fuel v s qs _ hev => ?_, fun step env ws acc rem v s qs _ hev => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ] at hev
        | succ fuel' =>
            cases p with
            | var idx => simp [evalHZ] at hev; rcases hev with ⟨_, rfl, _⟩; omega
            | const w =>
                simp only [evalHZ] at hev; split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨_, rfl, _⟩; omega
            | unary op e =>
                simp only [evalHZ] at hev
                cases he : evalHZ O e env fuel' with
                | none => simp [he] at hev
                | some r =>
                    rcases r with ⟨v', s', qs'⟩; simp only [he] at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨_, rfl, _⟩; omega
            | binary op e₁ e₂ =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O e₁ env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O e₂ env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, rfl, _⟩; omega
            | ite c t f =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hb : evalHZ O (if headBool vc then t else f) env (fuel' - sc) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, rfl, _⟩; omega
            | letE e body =>
                simp only [evalHZ] at hev
                cases hv : evalHZ O e env fuel' with
                | none => simp [hv] at hev
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalHZ O body (vv :: env) (fuel' - sv) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, rfl, _⟩; omega
            | loopBits xs init step =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O xs env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O init env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev
                            split_ifs at hev with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨_, rfl, _⟩; omega
            | oracleQuery q =>
                simp only [evalHZ] at hev
                cases hq : evalHZ O q env fuel' with
                | none => simp [hq] at hev
                | some rq =>
                    rcases rq with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨_, rfl, _⟩; omega
            | simProg c a b =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalHZ O a env (fuel' - sc) with
                    | none => simp [ha] at hev
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                        cases hb : evalHZ O b env (fuel' - sc - sa) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                            split_ifs at hev with _ hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨_, rfl, _⟩; omega
      · cases ws with
        | nil => simp [evalLoop] at hev; rcases hev with ⟨_, rfl, _⟩; omega
        | cons b bs =>
            simp only [evalLoop] at hev
            cases hst : evalHZ O step ([b] :: acc :: env) rem with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev; split_ifs at hev
                cases hrest : evalLoop O step env bs acc' (rem - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨_, rfl, _⟩; exact hle

/-- Step bounds for `evalHZ`: every terminating run uses between `1` and `fuel` steps. -/
theorem evalHZ_steps_bounds {O : Oracle} {p : HZProg} {env : List Word} {fuel : Nat}
    {v : Word} {s : Nat} {qs : List Word}
    (h : evalHZ O p env fuel = some (v, s, qs)) : 1 ≤ s ∧ s ≤ fuel :=
  (evalHZ_evalLoop_steps_bounds O (2 * fuel)).1 p env fuel v s qs (le_refl _) h

/-- Step bound for `evalLoop`: every terminating loop uses at most `rem` steps. -/
theorem evalLoop_steps_le {O : Oracle} {step : HZProg} {env : List Word}
    {ws : List Bool} {acc : Word} {rem : Nat} {v : Word} {s : Nat} {qs : List Word}
    (h : evalLoop O step env ws acc rem = some (v, s, qs)) : s ≤ rem :=
  (evalHZ_evalLoop_steps_bounds O (2 * rem + 1)).2 step env ws acc rem v s qs (le_refl _) h

/-- Fuel monotonicity for `evalHZ` and `evalLoop`: increasing fuel preserves any terminating result
identically. -/
theorem evalHZ_evalLoop_fuel_mono (O : Oracle) :
    ∀ k : Nat,
      (∀ (p : HZProg) (env : List Word) (f₁ f₂ : Nat) (r : Word × Nat × List Word),
        2 * f₁ ≤ k → f₁ ≤ f₂ → evalHZ O p env f₁ = some r → evalHZ O p env f₂ = some r) ∧
      (∀ (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (f₁ f₂ : Nat)
          (r : Word × Nat × List Word),
        2 * f₁ + 1 ≤ k → f₁ ≤ f₂ →
        evalLoop O step env ws acc f₁ = some r → evalLoop O step env ws acc f₂ = some r) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun p env f₁ _ _ hk _ hev => ?_, fun _ _ _ _ f₁ _ _ hk _ _ => by omega⟩
      have hf : f₁ = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k ih =>
      refine ⟨fun p env f₁ f₂ r hk hle hev => ?_, fun step env ws acc f₁ f₂ r hk hle hev => ?_⟩
      · cases f₁ with
        | zero => simp [evalHZ] at hev
        | succ f₁' =>
            cases f₂ with
            | zero => omega
            | succ f₂' =>
                have hf' : f₁' ≤ f₂' := by omega
                have h2f : 2 * f₁' ≤ k := by omega
                cases p with
                | var idx => simpa [evalHZ] using hev
                | const w =>
                    simp only [evalHZ] at hev ⊢; split_ifs at hev with h1
                    have h2 : w.length + 1 ≤ f₂' + 1 := by omega
                    simp only [h2, ↓reduceIte]; exact hev
                | unary op e =>
                    simp only [evalHZ] at hev ⊢
                    cases he : evalHZ O e env f₁' with
                    | none => simp [he] at hev
                    | some r1 =>
                        rcases r1 with ⟨v₁, s₁, qs₁⟩
                        simp only [ih.1 e env f₁' f₂' (v₁, s₁, qs₁) h2f hf' he]
                        simp only [he] at hev; split_ifs at hev with h1
                        have h2 : s₁ + unaryOpCost op v₁ + 1 ≤ f₂' + 1 := by omega
                        simp only [h2, ↓reduceIte]; exact hev
                | binary op e₁ e₂ =>
                    simp only [evalHZ] at hev ⊢
                    cases h1 : evalHZ O e₁ env f₁' with
                    | none => simp [h1] at hev
                    | some r1 =>
                        rcases r1 with ⟨v₁, s₁, qs₁⟩
                        simp only [ih.1 e₁ env f₁' f₂' (v₁, s₁, qs₁) h2f hf' h1]
                        simp only [h1] at hev
                        cases h2 : evalHZ O e₂ env (f₁' - s₁) with
                        | none => simp [h2] at hev
                        | some r2 =>
                            rcases r2 with ⟨v₂, s₂, qs₂⟩
                            simp only [ih.1 e₂ env (f₁' - s₁) (f₂' - s₁) (v₂, s₂, qs₂)
                              (by omega) (by omega) h2]
                            simp only [h2] at hev; split_ifs at hev with hb
                            have hb2 : s₁ + s₂ + binOpCost op v₁ v₂ + 1 ≤ f₂' + 1 := by omega
                            simp only [hb2, ↓reduceIte]; exact hev
                | ite c t f =>
                    simp only [evalHZ] at hev ⊢
                    cases hc : evalHZ O c env f₁' with
                    | none => simp [hc] at hev
                    | some rc =>
                        rcases rc with ⟨vc, sc, qsc⟩
                        simp only [ih.1 c env f₁' f₂' (vc, sc, qsc) h2f hf' hc]
                        simp only [hc] at hev
                        cases hb : evalHZ O (if headBool vc then t else f) env (f₁' - sc) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vr, sr, qsr⟩
                            simp only [ih.1 (if headBool vc then t else f) env (f₁' - sc)
                              (f₂' - sc) (vr, sr, qsr) (by omega) (by omega) hb]
                            simp only [hb] at hev; split_ifs at hev with h1
                            have h2 : sc + sr + 1 ≤ f₂' + 1 := by omega
                            simp only [h2, ↓reduceIte]; exact hev
                | letE v body =>
                    simp only [evalHZ] at hev ⊢
                    cases hv : evalHZ O v env f₁' with
                    | none => simp [hv] at hev
                    | some rv =>
                        rcases rv with ⟨vv, sv, qsv⟩
                        simp only [ih.1 v env f₁' f₂' (vv, sv, qsv) h2f hf' hv]
                        simp only [hv] at hev
                        cases hb : evalHZ O body (vv :: env) (f₁' - sv) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩
                            simp only [ih.1 body (vv :: env) (f₁' - sv) (f₂' - sv)
                              (vb, sb, qsb) (by omega) (by omega) hb]
                            simp only [hb] at hev; split_ifs at hev with h1
                            have h2 : sv + sb + 1 ≤ f₂' + 1 := by omega
                            simp only [h2, ↓reduceIte]; exact hev
                | loopBits xs init step =>
                    simp only [evalHZ] at hev ⊢
                    cases h1 : evalHZ O xs env f₁' with
                    | none => simp [h1] at hev
                    | some r1 =>
                        rcases r1 with ⟨ws, s₁, qs₁⟩
                        simp only [ih.1 xs env f₁' f₂' (ws, s₁, qs₁) h2f hf' h1]
                        simp only [h1] at hev
                        cases h2 : evalHZ O init env (f₁' - s₁) with
                        | none => simp [h2] at hev
                        | some r2 =>
                            rcases r2 with ⟨acc₀, s₂, qs₂⟩
                            simp only [ih.1 init env (f₁' - s₁) (f₂' - s₁) (acc₀, s₂, qs₂)
                              (by omega) (by omega) h2]
                            simp only [h2] at hev
                            cases h3 : evalLoop O step env ws acc₀ (f₁' - s₁ - s₂) with
                            | none => simp [h3] at hev
                            | some r3 =>
                                rcases r3 with ⟨accF, s₃, qs₃⟩
                                simp only [ih.2 step env ws acc₀ (f₁' - s₁ - s₂) (f₂' - s₁ - s₂)
                                  (accF, s₃, qs₃) (by omega) (by omega) h3]
                                simp only [h3] at hev; split_ifs at hev with hb
                                have hb2 : s₁ + s₂ + s₃ + 1 ≤ f₂' + 1 := by omega
                                simp only [hb2, ↓reduceIte]; exact hev
                | oracleQuery q =>
                    simp only [evalHZ] at hev ⊢
                    cases hq : evalHZ O q env f₁' with
                    | none => simp [hq] at hev
                    | some rq =>
                        rcases rq with ⟨vq, sq, qsq⟩
                        simp only [ih.1 q env f₁' f₂' (vq, sq, qsq) h2f hf' hq]
                        simp only [hq] at hev; split_ifs at hev with h1
                        have h2 : sq + 1 ≤ f₂' + 1 := by omega
                        simp only [h2, ↓reduceIte]; exact hev
                | simProg c a b =>
                    simp only [evalHZ] at hev ⊢
                    cases hc : evalHZ O c env f₁' with
                    | none => simp [hc] at hev
                    | some rc =>
                        rcases rc with ⟨vc, sc, qsc⟩
                        simp only [ih.1 c env f₁' f₂' (vc, sc, qsc) h2f hf' hc]
                        simp only [hc] at hev
                        cases ha : evalHZ O a env (f₁' - sc) with
                        | none => simp [ha] at hev
                        | some ra =>
                            rcases ra with ⟨va, sa, qsa⟩
                            simp only [ih.1 a env (f₁' - sc) (f₂' - sc) (va, sa, qsa)
                              (by omega) (by omega) ha]
                            simp only [ha] at hev
                            cases hb : evalHZ O b env (f₁' - sc - sa) with
                            | none => simp [hb] at hev
                            | some rb =>
                                rcases rb with ⟨vb, sb, qsb⟩
                                simp only [ih.1 b env (f₁' - sc - sa) (f₂' - sc - sa) (vb, sb, qsb)
                                  (by omega) (by omega) hb]
                                simp only [hb] at hev; split_ifs at hev with hbud1 htot1
                                have hbud2 : vb.length + va.length + 1 ≤ f₂' - sc - sa - sb := by
                                  omega
                                have htot2 : sc + sa + sb + (vb.length + va.length + 1) + 1 ≤
                                    f₂' + 1 := by omega
                                simp only [hbud2, htot2, ↓reduceIte]; exact hev
      · cases ws with
        | nil => simpa [evalLoop] using hev
        | cons b bs =>
            simp only [evalLoop] at hev ⊢
            cases hst : evalHZ O step ([b] :: acc :: env) f₁ with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩
                simp only [ih.1 step ([b] :: acc :: env) f₁ f₂ (acc', st, qs') (by omega) hle hst]
                simp only [hst] at hev; split_ifs at hev with hok1
                have hok2 : 1 ≤ st ∧ st ≤ f₂ := ⟨hok1.1, le_trans hok1.2 hle⟩
                simp only [hok2]
                cases hrest : evalLoop O step env bs acc' (f₁ - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩
                    simp only [ih.2 step env bs acc' (f₁ - st) (f₂ - st) (accF, sRest, qsRest)
                      (by omega) (by omega) hrest]
                    simp only [hrest] at hev; split_ifs at hev with h1
                    have h2 : st + sRest ≤ f₂ := by omega
                    simp only [h2, ↓reduceIte]; exact hev

/-- Fuel monotonicity for `evalHZ`. -/
theorem evalHZ_fuel_mono {O : Oracle} {p : HZProg} {env : List Word} {f₁ f₂ : Nat}
    {r : Word × Nat × List Word} (hle : f₁ ≤ f₂) (h : evalHZ O p env f₁ = some r) :
    evalHZ O p env f₂ = some r :=
  (evalHZ_evalLoop_fuel_mono O (2 * f₁)).1 p env f₁ f₂ r (le_refl _) hle h

/-- Fuel monotonicity for `evalLoop`. -/
theorem evalLoop_fuel_mono {O : Oracle} {step : HZProg} {env : List Word} {ws : List Bool}
    {acc : Word} {f₁ f₂ : Nat} {r : Word × Nat × List Word}
    (hle : f₁ ≤ f₂) (h : evalLoop O step env ws acc f₁ = some r) :
    evalLoop O step env ws acc f₂ = some r :=
  (evalHZ_evalLoop_fuel_mono O (2 * f₁ + 1)).2 step env ws acc f₁ f₂ r (le_refl _) hle h

/-- Determinism of `evalHZ` across arbitrary fuel budgets: any two terminating evaluations on the
same oracle, program, and environment return the exact same `(value, steps, queries)`. -/
theorem evalHZ_unique {O : Oracle} {p : HZProg} {env : List Word} {f₁ f₂ : Nat}
    {r₁ r₂ : Word × Nat × List Word}
    (h₁ : evalHZ O p env f₁ = some r₁) (h₂ : evalHZ O p env f₂ = some r₂) : r₁ = r₂ := by
  have hm₁ := evalHZ_fuel_mono (le_max_left f₁ f₂) h₁
  have hm₂ := evalHZ_fuel_mono (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- Oracle extensionality for `evalHZ` and `evalLoop`: if two oracles agree on every logged query,
both oracles produce the identical result, step count, and query list. -/
theorem evalHZ_evalLoop_oracle_ext (O₁ O₂ : Oracle) :
    ∀ k : Nat,
      (∀ (p : HZProg) (env : List Word) (fuel : Nat) (v : Word) (s : Nat) (qs : List Word),
        2 * fuel ≤ k → evalHZ O₁ p env fuel = some (v, s, qs) →
        (∀ q ∈ qs, O₁ q = O₂ q) → evalHZ O₂ p env fuel = some (v, s, qs)) ∧
      (∀ (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (rem : Nat)
          (v : Word) (s : Nat) (qs : List Word),
        2 * rem + 1 ≤ k → evalLoop O₁ step env ws acc rem = some (v, s, qs) →
        (∀ q ∈ qs, O₁ q = O₂ q) → evalLoop O₂ step env ws acc rem = some (v, s, qs)) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun p env fuel v s qs hk hev _ => ?_, fun _ _ _ _ rem _ _ _ hk _ _ => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k ih =>
      refine ⟨fun p env fuel v s qs hk hev hag => ?_, fun step env ws acc rem v s qs hk hev hag => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ] at hev
        | succ fuel' =>
            have h2f : 2 * fuel' ≤ k := by omega
            cases p with
            | var idx => simpa [evalHZ] using hev
            | const w => simpa [evalHZ] using hev
            | unary op e =>
                simp only [evalHZ] at hev ⊢
                cases he : evalHZ O₁ e env fuel' with
                | none => simp [he] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [he] at hev; split_ifs at hev with h1
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    simp [ih.1 e env fuel' v₁ s₁ qs₁ h2f he hag, h1]
            | binary op e₁ e₂ =>
                simp only [evalHZ] at hev ⊢
                cases h1 : evalHZ O₁ e₁ env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O₁ e₂ env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hb
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        simp [ih.1 e₁ env fuel' v₁ s₁ qs₁ h2f h1
                            (fun q hq => hag q (List.mem_append_left _ hq)),
                          ih.1 e₂ env (fuel' - s₁) v₂ s₂ qs₂ (by omega) h2
                            (fun q hq => hag q (List.mem_append_right _ hq)), hb]
            | ite c t f =>
                simp only [evalHZ] at hev ⊢
                cases hc : evalHZ O₁ c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hb : evalHZ O₁ (if headBool vc then t else f) env (fuel' - sc) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev
                        split_ifs at hev with h1
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        simp [ih.1 c env fuel' vc sc qsc h2f hc
                            (fun q hq => hag q (List.mem_append_left _ hq)),
                          ih.1 (if headBool vc then t else f) env (fuel' - sc) vr sr qsr
                            (by omega) hb (fun q hq => hag q (List.mem_append_right _ hq)), h1]
            | letE e body =>
                simp only [evalHZ] at hev ⊢
                cases hv : evalHZ O₁ e env fuel' with
                | none => simp [hv] at hev
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalHZ O₁ body (vv :: env) (fuel' - sv) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                        split_ifs at hev with h1
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        simp [ih.1 e env fuel' vv sv qsv h2f hv
                            (fun q hq => hag q (List.mem_append_left _ hq)),
                          ih.1 body (vv :: env) (fuel' - sv) vb sb qsb
                            (by omega) hb (fun q hq => hag q (List.mem_append_right _ hq)), h1]
            | loopBits xs init step =>
                simp only [evalHZ] at hev ⊢
                cases h1 : evalHZ O₁ xs env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O₁ init env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalLoop O₁ step env ws acc₀ (fuel' - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev
                            split_ifs at hev with hb
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            simp [ih.1 xs env fuel' ws s₁ qs₁ h2f h1
                                (fun q hq => hag q (List.mem_append_left _
                                  (List.mem_append_left _ hq))),
                              ih.1 init env (fuel' - s₁) acc₀ s₂ qs₂ (by omega) h2
                                (fun q hq => hag q (List.mem_append_left _
                                  (List.mem_append_right _ hq))),
                              ih.2 step env ws acc₀ (fuel' - s₁ - s₂) accF s₃ qs₃ (by omega) h3
                                (fun q hq => hag q (List.mem_append_right _ hq)), hb]
            | oracleQuery q =>
                simp only [evalHZ] at hev ⊢
                cases hq : evalHZ O₁ q env fuel' with
                | none => simp [hq] at hev
                | some rq =>
                    rcases rq with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev with h1
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hqv : O₁ vq = O₂ vq := hag vq (by simp)
                    simp [ih.1 q env fuel' vq sq qsq h2f hq
                      (fun w hw => hag w (List.mem_append_left _ hw)), h1, hqv]
            | simProg c a b =>
                simp only [evalHZ] at hev ⊢
                cases hc : evalHZ O₁ c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalHZ O₁ a env (fuel' - sc) with
                    | none => simp [ha] at hev
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                        cases hb : evalHZ O₁ b env (fuel' - sc - sa) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                            split_ifs at hev with hbud htot
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            simp [ih.1 c env fuel' vc sc qsc h2f hc
                                (fun q hq => hag q (List.mem_append_left _
                                  (List.mem_append_left _ hq))),
                              ih.1 a env (fuel' - sc) va sa qsa (by omega) ha
                                (fun q hq => hag q (List.mem_append_left _
                                  (List.mem_append_right _ hq))),
                              ih.1 b env (fuel' - sc - sa) vb sb qsb (by omega) hb
                                (fun q hq => hag q (List.mem_append_right _ hq)), hbud, htot]
      · cases ws with
        | nil => simpa [evalLoop] using hev
        | cons b bs =>
            simp only [evalLoop] at hev ⊢
            cases hst : evalHZ O₁ step ([b] :: acc :: env) rem with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev; split_ifs at hev with hok
                cases hrest : evalLoop O₁ step env bs acc' (rem - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    simp [ih.1 step ([b] :: acc :: env) rem acc' st qs' (by omega) hst
                        (fun q hq => hag q (List.mem_append_left _ hq)),
                      hok,
                      ih.2 step env bs acc' (rem - st) accF sRest qsRest (by omega) hrest
                        (fun q hq => hag q (List.mem_append_right _ hq)), hle]

/-- Oracle extensionality for `evalHZ`. -/
theorem evalHZ_oracle_ext {O₁ O₂ : Oracle} {p : HZProg} {env : List Word} {fuel : Nat}
    {v : Word} {s : Nat} {qs : List Word}
    (h : evalHZ O₁ p env fuel = some (v, s, qs)) (hag : ∀ q ∈ qs, O₁ q = O₂ q) :
    evalHZ O₂ p env fuel = some (v, s, qs) :=
  (evalHZ_evalLoop_oracle_ext O₁ O₂ (2 * fuel)).1 p env fuel v s qs (le_refl _) h hag

/-- Oracle-free programs emit no oracle queries during `evalHZ` or `evalLoop`. -/
theorem evalHZ_evalLoop_oracleFree_queries (O : Oracle) :
    ∀ k : Nat,
      (∀ (p : HZProg) (env : List Word) (fuel : Nat) (v : Word) (s : Nat) (qs : List Word),
        2 * fuel ≤ k → OracleFree p → evalHZ O p env fuel = some (v, s, qs) → qs = []) ∧
      (∀ (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (rem : Nat)
          (v : Word) (s : Nat) (qs : List Word),
        2 * rem + 1 ≤ k → OracleFree step → evalLoop O step env ws acc rem = some (v, s, qs) →
        qs = []) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun p env fuel v s qs hk _ hev => ?_, fun _ _ _ _ rem _ _ _ hk _ _ => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k ih =>
      refine ⟨fun p env fuel v s qs hk hof hev => ?_, fun step env ws acc rem v s qs hk hof hev => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ] at hev
        | succ fuel' =>
            have h2f : 2 * fuel' ≤ k := by omega
            cases p with
            | var idx => simp [evalHZ] at hev; exact hev.2.2
            | const w =>
                simp only [evalHZ] at hev; split_ifs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; exact hev.2.2.symm
            | unary op e =>
                simp only [evalHZ] at hev
                cases he : evalHZ O e env fuel' with
                | none => simp [he] at hev
                | some r =>
                    rcases r with ⟨v', s', qs'⟩; simp only [he] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨_, _, rfl⟩
                    exact ih.1 e env fuel' v' s' qs' h2f hof he
            | binary op e₁ e₂ =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O e₁ env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O e₂ env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, _, rfl⟩
                        rw [ih.1 e₁ env fuel' v₁ s₁ qs₁ h2f hof.1 h1,
                          ih.1 e₂ env (fuel' - s₁) v₂ s₂ qs₂ (by omega) hof.2 h2]; rfl
            | ite c t f =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hb : evalHZ O (if headBool vc then t else f) env (fuel' - sc) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, _, rfl⟩
                        have hofb : OracleFree (if headBool vc then t else f) := by
                          split_ifs <;> [exact hof.2.1; exact hof.2.2]
                        rw [ih.1 c env fuel' vc sc qsc h2f hof.1 hc,
                          ih.1 _ env (fuel' - sc) vr sr qsr (by omega) hofb hb]; rfl
            | letE e body =>
                simp only [evalHZ] at hev
                cases hv : evalHZ O e env fuel' with
                | none => simp [hv] at hev
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalHZ O body (vv :: env) (fuel' - sv) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨_, _, rfl⟩
                        rw [ih.1 e env fuel' vv sv qsv h2f hof.1 hv,
                          ih.1 body (vv :: env) (fuel' - sv) vb sb qsb (by omega) hof.2 hb]; rfl
            | loopBits xs init step =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O xs env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O init env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev; split_ifs at hev
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨_, _, rfl⟩
                            rw [ih.1 xs env fuel' ws s₁ qs₁ h2f hof.1 h1,
                              ih.1 init env (fuel' - s₁) acc₀ s₂ qs₂ (by omega) hof.2.1 h2,
                              ih.2 step env ws acc₀ (fuel' - s₁ - s₂) accF s₃ qs₃
                                (by omega) hof.2.2 h3]; rfl
            | oracleQuery _ => exact False.elim hof
            | simProg c a b =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalHZ O a env (fuel' - sc) with
                    | none => simp [ha] at hev
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                        cases hb : evalHZ O b env (fuel' - sc - sa) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                            split_ifs at hev
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨_, _, rfl⟩
                            rw [ih.1 c env fuel' vc sc qsc h2f hof.1 hc,
                              ih.1 a env (fuel' - sc) va sa qsa (by omega) hof.2.1 ha,
                              ih.1 b env (fuel' - sc - sa) vb sb qsb (by omega) hof.2.2 hb]; rfl
      · cases ws with
        | nil => simp [evalLoop] at hev; exact hev.2.2
        | cons b bs =>
            simp only [evalLoop] at hev
            cases hst : evalHZ O step ([b] :: acc :: env) rem with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev; split_ifs at hev
                cases hrest : evalLoop O step env bs acc' (rem - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨_, _, rfl⟩
                    rw [ih.1 step ([b] :: acc :: env) rem acc' st qs' (by omega) hof hst,
                      ih.2 step env bs acc' (rem - st) accF sRest qsRest (by omega) hof hrest]; rfl

/-- Oracle-free `evalHZ` independence: an `OracleFree` program produces empty query lists and
identical outputs under every oracle `O₂`. -/
theorem evalHZ_oracleFree {O₁ O₂ : Oracle} {p : HZProg} {env : List Word} {fuel : Nat}
    {v : Word} {s : Nat} {qs : List Word}
    (hof : OracleFree p) (h : evalHZ O₁ p env fuel = some (v, s, qs)) :
    qs = [] ∧ evalHZ O₂ p env fuel = some (v, s, []) := by
  have hq : qs = [] :=
    (evalHZ_evalLoop_oracleFree_queries O₁ (2 * fuel)).1 p env fuel v s qs (le_refl _) hof h
  subst hq
  exact ⟨rfl, evalHZ_oracle_ext h (fun _ hmem => by cases hmem)⟩

/-- Compositional big-step evaluation judgment: `EvalTo O p env v s qs` holds iff `evalHZ` reaches
`(v, s, qs)` at fuel budget `s` (and hence at every fuel `≥ s`). -/
def EvalTo (O : Oracle) (p : HZProg) (env : List Word) (v : Word) (s : Nat) (qs : List Word) :
    Prop :=
  evalHZ O p env s = some (v, s, qs)

/-- `EvalTo` implies `evalHZ` at every fuel budget `≥ s`. -/
theorem EvalTo.eval_ge {O : Oracle} {p : HZProg} {env : List Word} {v : Word} {s fuel : Nat}
    {qs : List Word} (h : EvalTo O p env v s qs) (hf : s ≤ fuel) :
    evalHZ O p env fuel = some (v, s, qs) :=
  evalHZ_fuel_mono hf h

/-- Construct `EvalTo` from any `evalHZ` witness at any fuel budget. -/
theorem EvalTo.of_eval {O : Oracle} {p : HZProg} {env : List Word} {fuel : Nat}
    {v : Word} {s : Nat} {qs : List Word} (h : evalHZ O p env fuel = some (v, s, qs)) :
    EvalTo O p env v s qs := by
  have hmain :
      ∀ k : Nat,
        (∀ (p : HZProg) (env : List Word) (fuel : Nat) (v : Word) (s : Nat) (qs : List Word),
          2 * fuel ≤ k → evalHZ O p env fuel = some (v, s, qs) →
          evalHZ O p env s = some (v, s, qs)) ∧
        (∀ (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (rem : Nat)
            (v : Word) (s : Nat) (qs : List Word),
          2 * rem + 1 ≤ k → evalLoop O step env ws acc rem = some (v, s, qs) →
          evalLoop O step env ws acc s = some (v, s, qs)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun p env fuel v s qs hk hev => ?_, fun _ _ _ _ rem _ _ _ hk _ => by omega⟩
        have hf : fuel = 0 := by omega
        subst hf; simp [evalHZ] at hev
    | succ k ih =>
        refine ⟨fun p env fuel v s qs hk hev => ?_, fun step env ws acc rem v s qs hk hev => ?_⟩
        · cases fuel with
          | zero => simp [evalHZ] at hev
          | succ fuel' =>
              have h2f : 2 * fuel' ≤ k := by omega
              cases p with
              | var idx =>
                  simp [evalHZ] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalHZ]
              | const w =>
                  simp only [evalHZ] at hev; split_ifs at hev
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalHZ]
              | unary op e =>
                  simp only [evalHZ] at hev
                  cases he : evalHZ O e env fuel' with
                  | none => simp [he] at hev
                  | some r =>
                      rcases r with ⟨v', s', qs'⟩; simp only [he] at hev; split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      have hsub := ih.1 e env fuel' v' s' qs' h2f he
                      have hmon := evalHZ_fuel_mono (f₂ := s' + unaryOpCost op v') (by omega) hsub
                      simp [evalHZ, hmon]
              | binary op e₁ e₂ =>
                  simp only [evalHZ] at hev
                  cases h1 : evalHZ O e₁ env fuel' with
                  | none => simp [h1] at hev
                  | some r1 =>
                      rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                      cases h2 : evalHZ O e₂ env (fuel' - s₁) with
                      | none => simp [h2] at hev
                      | some r2 =>
                          rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev
                          simp only [Option.some.injEq, Prod.mk.injEq] at hev
                          rcases hev with ⟨rfl, rfl, rfl⟩
                          have hsub1 := ih.1 e₁ env fuel' v₁ s₁ qs₁ h2f h1
                          have hsub2 := ih.1 e₂ env (fuel' - s₁) v₂ s₂ qs₂ (by omega) h2
                          have hm1 := evalHZ_fuel_mono (f₂ := s₁ + s₂ + binOpCost op v₁ v₂)
                            (by omega) hsub1
                          have hm2 := evalHZ_fuel_mono
                            (f₂ := s₂ + binOpCost op v₁ v₂) (by omega) hsub2
                          have hsubEq : s₁ + s₂ + binOpCost op v₁ v₂ - s₁ =
                              s₂ + binOpCost op v₁ v₂ := by omega
                          simp [evalHZ, hm1, hsubEq, hm2]
              | ite c t f =>
                  simp only [evalHZ] at hev
                  cases hc : evalHZ O c env fuel' with
                  | none => simp [hc] at hev
                  | some rc =>
                      rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                      cases hb : evalHZ O (if headBool vc then t else f) env (fuel' - sc) with
                      | none => simp [hb] at hev
                      | some rb =>
                          rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev; split_ifs at hev
                          simp only [Option.some.injEq, Prod.mk.injEq] at hev
                          rcases hev with ⟨rfl, rfl, rfl⟩
                          have hsc := ih.1 c env fuel' vc sc qsc h2f hc
                          have hsb := ih.1 _ env (fuel' - sc) vr sr qsr (by omega) hb
                          have hm1 := evalHZ_fuel_mono (f₂ := sc + sr) (by omega) hsc
                          simp [evalHZ, hm1, hsb]
              | letE e body =>
                  simp only [evalHZ] at hev
                  cases hv : evalHZ O e env fuel' with
                  | none => simp [hv] at hev
                  | some rv =>
                      rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                      cases hb : evalHZ O body (vv :: env) (fuel' - sv) with
                      | none => simp [hb] at hev
                      | some rb =>
                          rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev
                          simp only [Option.some.injEq, Prod.mk.injEq] at hev
                          rcases hev with ⟨rfl, rfl, rfl⟩
                          have hsv := ih.1 e env fuel' vv sv qsv h2f hv
                          have hsb := ih.1 body (vv :: env) (fuel' - sv) vb sb qsb (by omega) hb
                          have hm1 := evalHZ_fuel_mono (f₂ := sv + sb) (by omega) hsv
                          simp [evalHZ, hm1, hsb]
              | loopBits xs init step =>
                  simp only [evalHZ] at hev
                  cases h1 : evalHZ O xs env fuel' with
                  | none => simp [h1] at hev
                  | some r1 =>
                      rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                      cases h2 : evalHZ O init env (fuel' - s₁) with
                      | none => simp [h2] at hev
                      | some r2 =>
                          rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                          cases h3 : evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                          | none => simp [h3] at hev
                          | some r3 =>
                              rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev; split_ifs at hev
                              simp only [Option.some.injEq, Prod.mk.injEq] at hev
                              rcases hev with ⟨rfl, rfl, rfl⟩
                              have hs1 := ih.1 xs env fuel' ws s₁ qs₁ h2f h1
                              have hs2 := ih.1 init env (fuel' - s₁) acc₀ s₂ qs₂ (by omega) h2
                              have hs3 := ih.2 step env ws acc₀ (fuel' - s₁ - s₂) accF s₃ qs₃
                                (by omega) h3
                              have hm1 := evalHZ_fuel_mono (f₂ := s₁ + s₂ + s₃) (by omega) hs1
                              have hm2 := evalHZ_fuel_mono (f₂ := s₂ + s₃) (by omega) hs2
                              have hsub1 : s₁ + s₂ + s₃ - s₁ = s₂ + s₃ := by omega
                              have hsub2 : s₂ + s₃ - s₂ = s₃ := by omega
                              simp [evalHZ, hm1, hsub1, hm2, hsub2, hs3]
              | oracleQuery q =>
                  simp only [evalHZ] at hev
                  cases hq : evalHZ O q env fuel' with
                  | none => simp [hq] at hev
                  | some rq =>
                      rcases rq with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      have hsq := ih.1 q env fuel' vq sq qsq h2f hq
                      simp [evalHZ, hsq]
              | simProg c a b =>
                  simp only [evalHZ] at hev
                  cases hc : evalHZ O c env fuel' with
                  | none => simp [hc] at hev
                  | some rc =>
                      rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                      cases ha : evalHZ O a env (fuel' - sc) with
                      | none => simp [ha] at hev
                      | some ra =>
                          rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                          cases hb : evalHZ O b env (fuel' - sc - sa) with
                          | none => simp [hb] at hev
                          | some rb =>
                              rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                              split_ifs at hev
                              simp only [Option.some.injEq, Prod.mk.injEq] at hev
                              rcases hev with ⟨rfl, rfl, rfl⟩
                              have hsc := ih.1 c env fuel' vc sc qsc h2f hc
                              have hsa := ih.1 a env (fuel' - sc) va sa qsa (by omega) ha
                              have hsb := ih.1 b env (fuel' - sc - sa) vb sb qsb (by omega) hb
                              set ch := vb.length + va.length + 1
                              have hm1 := evalHZ_fuel_mono (f₂ := sc + sa + sb + ch)
                                (by omega) hsc
                              have hm2 := evalHZ_fuel_mono (f₂ := sa + sb + ch) (by omega) hsa
                              have hm3 := evalHZ_fuel_mono (f₂ := sb + ch) (by omega) hsb
                              have h1 : sc + sa + sb + ch - sc = sa + sb + ch := by omega
                              have h2 : sa + sb + ch - sa = sb + ch := by omega
                              have h3 : sb + ch - sb = ch := by omega
                              simp [evalHZ, hm1, h1, hm2, h2, hm3, h3, ch]
        · cases ws with
          | nil =>
              simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalLoop]
          | cons b bs =>
              simp only [evalLoop] at hev
              cases hst : evalHZ O step ([b] :: acc :: env) rem with
              | none => simp [hst] at hev
              | some r1 =>
                  rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev
                  split_ifs at hev with hok
                  cases hrest : evalLoop O step env bs acc' (rem - st) with
                  | none => simp [hrest] at hev
                  | some r2 =>
                      rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev
                      split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      have hs1 := ih.1 step ([b] :: acc :: env) rem acc' st qs' (by omega) hst
                      have hs2 := ih.2 step env bs acc' (rem - st) accF sRest qsRest
                        (by omega) hrest
                      have hm1 := evalHZ_fuel_mono (f₂ := st + sRest) (by omega) hs1
                      have hok' : 1 ≤ st ∧ st ≤ st + sRest := ⟨hok.1, by omega⟩
                      simp [evalLoop, hm1, hok', hs2]
  exact (hmain (2 * fuel)).1 p env fuel v s qs (le_refl _) h

/-- `EvalTo` introduction rule for `HZProg.var`. -/
theorem EvalTo.var (O : Oracle) (env : List Word) (idx : Nat) :
    EvalTo O (.var idx) env (env.getD idx []) 1 [] := by
  simp [EvalTo, evalHZ]

/-- `EvalTo` introduction rule for `HZProg.const`. -/
theorem EvalTo.const (O : Oracle) (env : List Word) (w : Word) :
    EvalTo O (.const w) env w (w.length + 1) [] := by
  simp [EvalTo, evalHZ]

/-- `EvalTo` introduction rule for `HZProg.unary`. -/
theorem EvalTo.unary {O : Oracle} {op : UnaryOp} {e : HZProg} {env : List Word}
    {v : Word} {s : Nat} {qs : List Word} (he : EvalTo O e env v s qs) :
    EvalTo O (.unary op e) env (evalUnaryOp op v) (s + unaryOpCost op v + 1) qs := by
  unfold EvalTo
  have hm := he.eval_ge (fuel := s + unaryOpCost op v) (by omega)
  simp [evalHZ, hm]

/-- `EvalTo` introduction rule for `HZProg.binary`. -/
theorem EvalTo.binary {O : Oracle} {op : BinOp} {e₁ e₂ : HZProg} {env : List Word}
    {v₁ v₂ : Word} {s₁ s₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : EvalTo O e₁ env v₁ s₁ qs₁) (h₂ : EvalTo O e₂ env v₂ s₂ qs₂) :
    EvalTo O (.binary op e₁ e₂) env (evalBinOp op v₁ v₂)
      (s₁ + s₂ + binOpCost op v₁ v₂ + 1) (qs₁ ++ qs₂) := by
  unfold EvalTo
  have hm1 := h₁.eval_ge (fuel := s₁ + s₂ + binOpCost op v₁ v₂) (by omega)
  have hm2 := h₂.eval_ge (fuel := s₂ + binOpCost op v₁ v₂) (by omega)
  have hsub : s₁ + s₂ + binOpCost op v₁ v₂ - s₁ = s₂ + binOpCost op v₁ v₂ := by omega
  simp [evalHZ, hm1, hsub, hm2]

/-- `EvalTo` introduction rule for `HZProg.ite` when the condition is `true`. -/
theorem EvalTo.ite_true {O : Oracle} {c t f : HZProg} {env : List Word}
    {vc vt : Word} {sc st : Nat} {qsc qst : List Word}
    (hc : EvalTo O c env vc sc qsc) (htrue : headBool vc = true)
    (ht : EvalTo O t env vt st qst) :
    EvalTo O (.ite c t f) env vt (sc + st + 1) (qsc ++ qst) := by
  unfold EvalTo
  have hm1 := hc.eval_ge (fuel := sc + st) (by omega)
  have hm2 := ht.eval_ge (le_refl st)
  have hsub : sc + st - sc = st := by omega
  simp [evalHZ, hm1, htrue, hsub, hm2]

/-- `EvalTo` introduction rule for `HZProg.ite` when the condition is `false`. -/
theorem EvalTo.ite_false {O : Oracle} {c t f : HZProg} {env : List Word}
    {vc vf : Word} {sc sf : Nat} {qsc qsf : List Word}
    (hc : EvalTo O c env vc sc qsc) (hfalse : headBool vc = false)
    (hf : EvalTo O f env vf sf qsf) :
    EvalTo O (.ite c t f) env vf (sc + sf + 1) (qsc ++ qsf) := by
  unfold EvalTo
  have hm1 := hc.eval_ge (fuel := sc + sf) (by omega)
  have hm2 := hf.eval_ge (le_refl sf)
  have hsub : sc + sf - sc = sf := by omega
  simp [evalHZ, hm1, hfalse, hsub, hm2]

/-- `EvalTo` introduction rule for `HZProg.letE`. -/
theorem EvalTo.letE {O : Oracle} {e body : HZProg} {env : List Word}
    {vv vb : Word} {sv sb : Nat} {qsv qsb : List Word}
    (hv : EvalTo O e env vv sv qsv) (hb : EvalTo O body (vv :: env) vb sb qsb) :
    EvalTo O (.letE e body) env vb (sv + sb + 1) (qsv ++ qsb) := by
  unfold EvalTo
  have hm1 := hv.eval_ge (fuel := sv + sb) (by omega)
  have hm2 := hb.eval_ge (le_refl sb)
  have hsub : sv + sb - sv = sb := by omega
  simp [evalHZ, hm1, hsub, hm2]

/-- `EvalTo` introduction rule for `HZProg.oracleQuery`. -/
theorem EvalTo.oracleQuery {O : Oracle} {q : HZProg} {env : List Word}
    {vq : Word} {sq : Nat} {qsq : List Word} (hq : EvalTo O q env vq sq qsq) :
    EvalTo O (.oracleQuery q) env [O vq] (sq + 1) (qsq ++ [vq]) := by
  unfold EvalTo
  simp [evalHZ, hq.eval_ge (le_refl sq)]

/-- `EvalTo` introduction rule for `HZProg.simProg`. -/
theorem EvalTo.simProg {O : Oracle} {c a b : HZProg} {env : List Word}
    {vc va vb : Word} {sc sa sb : Nat} {qsc qsa qsb : List Word}
    (hc : EvalTo O c env vc sc qsc) (ha : EvalTo O a env va sa qsa)
    (hb : EvalTo O b env vb sb qsb) :
    EvalTo O (.simProg c a b) env
      (match evalHZ (fun _ => false) (decodeProg (dyadicIdx vc)) [va] vb.length with
       | none => []
       | some (vr, _, _) => true :: vr)
      (sc + sa + sb + (vb.length + va.length + 1) + 1) (qsc ++ qsa ++ qsb) := by
  unfold EvalTo
  set ch := vb.length + va.length + 1
  have hm1 := hc.eval_ge (fuel := sc + sa + sb + ch) (by omega)
  have hm2 := ha.eval_ge (fuel := sa + sb + ch) (by omega)
  have hm3 := hb.eval_ge (fuel := sb + ch) (by omega)
  have h1 : sc + sa + sb + ch - sc = sa + sb + ch := by omega
  have h2 : sa + sb + ch - sa = sb + ch := by omega
  have h3 : sb + ch - sb = ch := by omega
  simp [evalHZ, hm1, h1, hm2, h2, hm3, h3, ch]

/-- `EvalTo` introduction rule for `HZProg.loopBits` given a terminating `evalLoop` run. -/
theorem EvalTo.loopBits {O : Oracle} {xs init step : HZProg} {env : List Word}
    {ws acc₀ accF : Word} {s₁ s₂ s₃ : Nat} {qs₁ qs₂ qs₃ : List Word}
    (h1 : EvalTo O xs env ws s₁ qs₁) (h2 : EvalTo O init env acc₀ s₂ qs₂)
    (h3 : evalLoop O step env ws acc₀ s₃ = some (accF, s₃, qs₃)) :
    EvalTo O (.loopBits xs init step) env accF (s₁ + s₂ + s₃ + 1) (qs₁ ++ qs₂ ++ qs₃) := by
  unfold EvalTo
  have hm1 := h1.eval_ge (fuel := s₁ + s₂ + s₃) (by omega)
  have hm2 := h2.eval_ge (fuel := s₂ + s₃) (by omega)
  have hsub1 : s₁ + s₂ + s₃ - s₁ = s₂ + s₃ := by omega
  have hsub2 : s₂ + s₃ - s₂ = s₃ := by omega
  simp [evalHZ, hm1, hsub1, hm2, hsub2, h3]

/-- General invariant-based loop specification for oracle-free `evalLoop`: if `step` advances `acc`
via `f b acc` while maintaining `Inv` in at most `B` steps per iteration, then `evalLoop` computes
`ws.foldl f acc₀` in at most `ws.length * B` steps. -/
theorem evalLoop_spec_const {O : Oracle} {step : HZProg} {env : List Word}
    (Inv : Word → Prop) (f : Word → Bool → Word) (B : Nat)
    (hstep : ∀ b acc, Inv acc →
      ∃ st ≤ B, EvalTo O step ([b] :: acc :: env) (f acc b) st [] ∧ Inv (f acc b)) :
    ∀ (ws : List Bool) (acc₀ : Word), Inv acc₀ →
      ∃ sTot ≤ ws.length * B,
        evalLoop O step env ws acc₀ sTot = some (ws.foldl f acc₀, sTot, []) ∧
        Inv (ws.foldl f acc₀) := by
  intro ws
  induction ws with
  | nil =>
      intro acc₀ hinv
      exact ⟨0, by simp, by simp [evalLoop], hinv⟩
  | cons b bs ih =>
      intro acc₀ hinv
      rcases hstep b acc₀ hinv with ⟨st, hstB, hstEv, hinv'⟩
      have hstPos : 1 ≤ st := (evalHZ_steps_bounds hstEv).1
      rcases ih (f acc₀ b) hinv' with ⟨sRest, hsRestB, hrestEv, hinvF⟩
      refine ⟨st + sRest, ?_, ?_, hinvF⟩
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · have hm1 := hstEv.eval_ge (fuel := st + sRest) (by omega)
        have hok : 1 ≤ st ∧ st ≤ st + sRest := ⟨hstPos, by omega⟩
        have hsub : st + sRest - st = sRest := by omega
        simp [evalLoop, hm1, hok, hsub, hrestEv]

/-- Shift free de Bruijn variables `≥ cutoff` in an `HZProg` upward by `delta`. -/
def shiftProg (cutoff delta : Nat) : HZProg → HZProg
  | .var idx => .var (if cutoff ≤ idx then idx + delta else idx)
  | .const w => .const w
  | .unary op e => .unary op (shiftProg cutoff delta e)
  | .binary op e₁ e₂ => .binary op (shiftProg cutoff delta e₁) (shiftProg cutoff delta e₂)
  | .ite c t f => .ite (shiftProg cutoff delta c) (shiftProg cutoff delta t)
      (shiftProg cutoff delta f)
  | .letE v body => .letE (shiftProg cutoff delta v) (shiftProg (cutoff + 1) delta body)
  | .loopBits xs init step =>
      .loopBits (shiftProg cutoff delta xs) (shiftProg cutoff delta init)
        (shiftProg (cutoff + 2) delta step)
  | .oracleQuery q => .oracleQuery (shiftProg cutoff delta q)
  | .simProg c a b =>
      .simProg (shiftProg cutoff delta c) (shiftProg cutoff delta a) (shiftProg cutoff delta b)

/-- `shiftProg` preserves `OracleFree`. -/
theorem shiftProg_oracleFree (cutoff delta : Nat) (p : HZProg) (h : OracleFree p) :
    OracleFree (shiftProg cutoff delta p) := by
  induction p generalizing cutoff with
  | var _ => trivial
  | const _ => trivial
  | unary _ _ ih => exact ih cutoff h
  | binary _ _ _ ih1 ih2 => exact ⟨ih1 cutoff h.1, ih2 cutoff h.2⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc cutoff h.1, iht cutoff h.2.1, ihf cutoff h.2.2⟩
  | letE _ _ ihv ihb => exact ⟨ihv cutoff h.1, ihb (cutoff + 1) h.2⟩
  | loopBits _ _ _ ihx ihi ihs =>
      exact ⟨ihx cutoff h.1, ihi cutoff h.2.1, ihs (cutoff + 2) h.2.2⟩
  | oracleQuery _ => exact h
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc cutoff h.1, iha cutoff h.2.1, ihb cutoff h.2.2⟩

private theorem getD_append_insert (pre mid suf : List Word) (idx : Nat) :
    (pre ++ mid ++ suf).getD (if pre.length ≤ idx then idx + mid.length else idx) [] =
      (pre ++ suf).getD idx [] := by
  by_cases h : pre.length ≤ idx
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 1; congr 1; omega
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-- Evaluation invariance under `shiftProg`: inserting `mid` into the environment at position
`pre.length` preserves exact `evalHZ` behavior of `shiftProg pre.length mid.length p`. -/
theorem evalHZ_evalLoop_shift (O : Oracle) (mid : List Word) :
    ∀ k : Nat,
      (∀ (p : HZProg) (pre suf : List Word) (fuel : Nat),
        2 * fuel ≤ k →
        evalHZ O (shiftProg pre.length mid.length p) (pre ++ mid ++ suf) fuel =
          evalHZ O p (pre ++ suf) fuel) ∧
      (∀ (step : HZProg) (pre suf : List Word) (ws : List Bool) (acc : Word) (rem : Nat),
        2 * rem + 1 ≤ k →
        evalLoop O (shiftProg (pre.length + 2) mid.length step) (pre ++ mid ++ suf) ws acc rem =
          evalLoop O step (pre ++ suf) ws acc rem) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun p pre suf fuel hk => ?_, fun _ _ _ _ _ rem hk => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ]
  | succ k ih =>
      refine ⟨fun p pre suf fuel hk => ?_, fun step pre suf ws acc rem hk => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ]
        | succ fuel' =>
            have h2f : 2 * fuel' ≤ k := by omega
            cases p with
            | var idx =>
                simp only [shiftProg, evalHZ]
                rw [getD_append_insert]
            | const w => simp [shiftProg, evalHZ]
            | unary op e =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 e pre suf fuel' h2f]
            | binary op e₁ e₂ =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 e₁ pre suf fuel' h2f]
                cases evalHZ O e₁ (pre ++ suf) fuel' with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩
                    dsimp only
                    rw [ih.1 e₂ pre suf (fuel' - s₁) (by omega)]
            | ite c t f =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 c pre suf fuel' h2f]
                cases evalHZ O c (pre ++ suf) fuel' with
                | none => rfl
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩
                    dsimp only
                    cases headBool vc with
                    | true =>
                        simp only [↓reduceIte]
                        rw [ih.1 t pre suf (fuel' - sc) (by omega)]
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [ih.1 f pre suf (fuel' - sc) (by omega)]
            | letE e body =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 e pre suf fuel' h2f]
                cases evalHZ O e (pre ++ suf) fuel' with
                | none => rfl
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩
                    dsimp only
                    have hbody := ih.1 body (vv :: pre) suf (fuel' - sv) (by omega)
                    simp only [List.cons_append, List.length_cons] at hbody
                    rw [hbody]
            | loopBits xs init step =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 xs pre suf fuel' h2f]
                cases evalHZ O xs (pre ++ suf) fuel' with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩
                    dsimp only
                    rw [ih.1 init pre suf (fuel' - s₁) (by omega)]
                    cases evalHZ O init (pre ++ suf) (fuel' - s₁) with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩
                        dsimp only
                        rw [ih.2 step pre suf ws acc₀ (fuel' - s₁ - s₂) (by omega)]
            | oracleQuery q =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 q pre suf fuel' h2f]
            | simProg c a b =>
                simp only [shiftProg, evalHZ]
                rw [ih.1 c pre suf fuel' h2f]
                cases evalHZ O c (pre ++ suf) fuel' with
                | none => rfl
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩
                    dsimp only
                    rw [ih.1 a pre suf (fuel' - sc) (by omega)]
                    cases evalHZ O a (pre ++ suf) (fuel' - sc) with
                    | none => rfl
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩
                        dsimp only
                        rw [ih.1 b pre suf (fuel' - sc - sa) (by omega)]
      · cases ws with
        | nil => simp [evalLoop]
        | cons b bs =>
            simp only [evalLoop]
            have hst := ih.1 step ([b] :: acc :: pre) suf rem (by omega)
            simp only [List.cons_append, List.length_cons] at hst
            rw [hst]
            cases evalHZ O step ([b] :: acc :: (pre ++ suf)) rem with
            | none => rfl
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩
                dsimp only
                split_ifs with hok
                · rw [ih.2 step pre suf bs acc' (rem - st) (by omega)]
                · rfl

/-- `EvalTo` invariance when evaluating a `1`-variable program `p` in an extended environment
`x :: extra` by shifting any free variables above `0` (i.e., `shiftProg 1 extra.length p`). -/
theorem evalHZ_extend_env {O : Oracle} (p : HZProg) (x : Word) (extra : List Word) (fuel : Nat) :
    evalHZ O (shiftProg 1 extra.length p) (x :: extra) fuel = evalHZ O p [x] fuel := by
  have h := (evalHZ_evalLoop_shift O extra (2 * fuel)).1 p [x] [] fuel (le_refl _)
  simpa using h

/-- Exact output length bound for `evalHZ` and `evalLoop`: every output word has length at most
`maxEnvLen env + stepsUsed` (with `acc` included for `evalLoop`). -/
theorem evalHZ_evalLoop_output_length :
    ∀ k : Nat,
      (∀ (O : Oracle) (p : HZProg) (env : List Word) (fuel : Nat) (v : Word) (s : Nat)
          (qs : List Word),
        2 * fuel ≤ k → evalHZ O p env fuel = some (v, s, qs) →
        v.length ≤ max 1 (maxEnvLen env) + s) ∧
      (∀ (O : Oracle) (step : HZProg) (env : List Word) (ws : List Bool) (acc : Word) (rem : Nat)
          (v : Word) (s : Nat) (qs : List Word),
        2 * rem + 1 ≤ k → evalLoop O step env ws acc rem = some (v, s, qs) →
        v.length ≤ max 1 (max (maxEnvLen env) acc.length) + s) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun O p env fuel v s qs hk hev => ?_, fun _ _ _ _ _ rem _ _ _ hk _ => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k ih =>
      refine ⟨fun O p env fuel v s qs hk hev => ?_, fun O step env ws acc rem v s qs hk hev => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ] at hev
        | succ fuel' =>
            have h2f : 2 * fuel' ≤ k := by omega
            cases p with
            | var idx =>
                simp only [evalHZ, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, _⟩
                have h := getD_length_le_maxEnvLen env idx; omega
            | const w =>
                simp only [evalHZ] at hev; split_ifs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, _⟩; omega
            | unary op e =>
                simp only [evalHZ] at hev
                cases he : evalHZ O e env fuel' with
                | none => simp [he] at hev
                | some r =>
                    rcases r with ⟨v', s', qs'⟩; simp only [he] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩
                    have h1 := ih.1 O e env fuel' v' s' qs' h2f he
                    have h2 := evalUnaryOp_length_le op v'; omega
            | binary op e₁ e₂ =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O e₁ env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O e₂ env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        have hb := evalBinOp_length_le op v₁ v₂; omega
            | ite c t f =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hb : evalHZ O (if headBool vc then t else f) env (fuel' - sc) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        have h1 := ih.1 O _ env (fuel' - sc) vr sr qsr (by omega) hb; omega
            | letE e body =>
                simp only [evalHZ] at hev
                cases hv : evalHZ O e env fuel' with
                | none => simp [hv] at hev
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalHZ O body (vv :: env) (fuel' - sv) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        have h1 := ih.1 O e env fuel' vv sv qsv h2f hv
                        have h2 := ih.1 O body (vv :: env) (fuel' - sv) vb sb qsb (by omega) hb
                        simp only [maxEnvLen] at h2; omega
            | loopBits xs init step =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ O xs env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ O init env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev; split_ifs at hev
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, _⟩
                            have ha := ih.1 O init env (fuel' - s₁) acc₀ s₂ qs₂ (by omega) h2
                            have hl := ih.2 O step env ws acc₀ (fuel' - s₁ - s₂) accF s₃ qs₃
                              (by omega) h3
                            omega
            | oracleQuery q =>
                simp only [evalHZ] at hev
                cases hq : evalHZ O q env fuel' with
                | none => simp [hq] at hev
                | some rq =>
                    rcases rq with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩; simp only [List.length_singleton]; omega
            | simProg c a b =>
                simp only [evalHZ] at hev
                cases hc : evalHZ O c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalHZ O a env (fuel' - sc) with
                    | none => simp [ha] at hev
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                        cases hb : evalHZ O b env (fuel' - sc - sa) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev
                            split_ifs at hev with hbud _
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, _⟩
                            cases hsim : evalHZ (fun _ => false)
                                (decodeProg (dyadicIdx vc)) [va] vb.length with
                            | none => simp
                            | some rsim =>
                                rcases rsim with ⟨vr, ssim, qssim⟩
                                have hsb := (evalHZ_steps_bounds hsim).2
                                have hlen := ih.1 (fun _ => false) _ [va] vb.length vr ssim qssim
                                  (by omega) hsim
                                simp only [maxEnvLen] at hlen
                                simp only [List.length_cons]; omega
      · cases ws with
        | nil => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl, _⟩; omega
        | cons b bs =>
            simp only [evalLoop] at hev
            cases hst : evalHZ O step ([b] :: acc :: env) rem with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev; split_ifs at hev with hok
                cases hrest : evalLoop O step env bs acc' (rem - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩
                    have h1 := ih.1 O step ([b] :: acc :: env) rem acc' st qs' (by omega) hst
                    have h2 := ih.2 O step env bs acc' (rem - st) accF sRest qsRest (by omega) hrest
                    simp only [maxEnvLen, List.length_singleton] at h1
                    omega

/-- Output length bound for `evalHZ` on a single input word `[x]`. -/
theorem evalHZ_output_length_single {O : Oracle} {p : HZProg} {x : Word} {fuel : Nat}
    {v : Word} {s : Nat} {qs : List Word}
    (h : evalHZ O p [x] fuel = some (v, s, qs)) : v.length ≤ x.length + 1 + s := by
  have hl := (evalHZ_evalLoop_output_length (2 * fuel)).1 O p [x] fuel v s qs (le_refl _) h
  simp only [maxEnvLen] at hl; omega

/-! ## Section 3: Complexity Classes `PolyFn`, `InP`, `InEXP`, and Closures -/

/-- A total binary word function `f : Word → Word` is polynomial-time computable (`PolyFn f`) if
some oracle-free `HZProg` computes `f x` in at most `T.eval x.length` steps on every input `x`. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : HZProg) (T : PolyBound), OracleFree p ∧
    ∀ x : Word, ∃ s ≤ T.eval x.length, EvalTo (fun _ => false) p [x] (f x) s []

/-- A language `L : Lang` belongs to deterministic polynomial time (`InP L`) if some oracle-free
`HZProg` decides `L x` (via `headBool`) in at most `T.eval x.length` steps on every input `x`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : HZProg) (T : PolyBound), OracleFree p ∧
    ∀ x : Word, ∃ (v : Word) (s : Nat), s ≤ T.eval x.length ∧
      EvalTo (fun _ => false) p [x] v s [] ∧ headBool v = L x

/-- A language `L : Lang` belongs to deterministic exponential time `E = DTIME(2^{O(n)})`
(`InEXP L`) if some oracle-free `HZProg` decides `L x` in at most `2 ^ (c * (x.length + 1) + c)`
steps on every input `x`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : HZProg) (c : Nat), OracleFree p ∧
    ∀ x : Word, ∃ (v : Word) (s : Nat), s ≤ 2 ^ (c * (x.length + 1) + c) ∧
      EvalTo (fun _ => false) p [x] v s [] ∧ headBool v = L x

/-- Polynomial-time many-one reducibility `L ≤_m^p B` witnessed by `f : Word → Word`. -/
def PolyManyOneRed (L B : Lang) (f : Word → Word) : Prop :=
  PolyFn f ∧ ∀ x : Word, L x = B (f x)

/-- Every `PolyFn` has polynomial output length bounded by `x.length + T.eval x.length`. -/
theorem PolyFn.output_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ T : PolyBound, ∀ x : Word, (f x).length ≤ T.eval x.length := by
  rcases hf with ⟨p, T, _, hrun⟩
  refine ⟨T.add (PolyBound.linear 1), fun x => ?_⟩
  rcases hrun x with ⟨s, hs, hev⟩
  have hl := evalHZ_output_length_single hev
  have hlin : x.length + 1 ≤ (PolyBound.linear 1).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]
  have hadd := T.add_le (PolyBound.linear 1) x.length
  omega

/-- The identity word function is `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨.var 0, PolyBound.const 1, trivial, fun x =>
    ⟨1, by simp [PolyBound.const, PolyBound.eval], EvalTo.var _ [x] 0⟩⟩

/-- Constant word functions are `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) :=
  ⟨.const w, PolyBound.const (w.length + 1), trivial, fun x =>
    ⟨w.length + 1, by simp [PolyBound.const, PolyBound.eval], EvalTo.const _ [x] w⟩⟩

/-- Composition of two `PolyFn` functions is `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hg with ⟨pg, Tg, hofG, hrunG⟩
  refine ⟨.letE pg (shiftProg 1 1 pf),
    (Tg.add (Tf.comp (Tg.add (PolyBound.linear 1)))).add (PolyBound.const 1),
    ⟨hofG, shiftProg_oracleFree 1 1 pf hofF⟩, fun x => ?_⟩
  rcases hrunG x with ⟨sg, hsg, hevG⟩
  rcases hrunF (g x) with ⟨sf, hsf, hevF⟩
  have hgl : (g x).length ≤ (Tg.add (PolyBound.linear 1)).eval x.length := by
    have hl := evalHZ_output_length_single hevG
    have hlin : x.length + 1 ≤ (PolyBound.linear 1).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hadd := Tg.add_le (PolyBound.linear 1) x.length
    omega
  have hsf' : sf ≤ (Tf.comp (Tg.add (PolyBound.linear 1))).eval x.length :=
    le_trans hsf (le_trans (Tf.mono hgl) (Tf.comp_le _ x.length))
  have hevF' : EvalTo (fun _ => false) (shiftProg 1 1 pf) [g x, x] (f (g x)) sf [] := by
    unfold EvalTo
    have h := evalHZ_extend_env (O := fun _ => false) pf (g x) [x] sf; simpa using h.trans hevF
  have htot := EvalTo.letE hevG hevF'
  refine ⟨sg + sf + 1, ?_, by simpa using htot⟩
  have h1 := Tg.add_le (Tf.comp (Tg.add (PolyBound.linear 1))) x.length
  have h2 := (Tg.add (Tf.comp (Tg.add (PolyBound.linear 1)))).add_le (PolyBound.const 1) x.length
  have h3 := PolyBound.le_const 1 x.length
  omega

/-- Pairing two `PolyFn` outputs yields a `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hg with ⟨pg, Tg, hofG, hrunG⟩
  let B := ((Tf.add Tg).scale 4).add ((PolyBound.linear 4).add (PolyBound.const 4))
  refine ⟨.binary .pairW pf pg, B, ⟨hofF, hofG⟩, fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  rcases hrunG x with ⟨sg, hsg, hevG⟩
  have hfl := evalHZ_output_length_single hevF
  have hgl := evalHZ_output_length_single hevG
  refine ⟨sf + sg + (2 * (f x).length + (g x).length) + 1, ?_, ?_⟩
  · have ha := Tf.add_le Tg x.length
    have hsc := PolyBound.scale_eval 4 (Tf.add Tg) x.length
    have hlin : 3 * x.length + 4 ≤ (PolyBound.linear 4).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hadd1 := (PolyBound.linear 4).add_le (PolyBound.const 4) x.length
    have hadd2 := ((Tf.add Tg).scale 4).add_le ((PolyBound.linear 4).add (PolyBound.const 4)) x.length
    dsimp only [B]
    omega
  · simpa [evalBinOp, binOpCost] using EvalTo.binary (op := .pairW) hevF hevG

/-- First projection `fstWord` is `PolyFn`. -/
theorem polyFn_fst : PolyFn fstWord :=
  ⟨.unary .fstW (.var 0), PolyBound.linear 2, trivial, fun x =>
    ⟨1 + x.length + 1, by simp [PolyBound.linear, PolyBound.eval]; omega,
     by simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .fstW) (EvalTo.var _ [x] 0)⟩⟩

/-- Second projection `sndWord` is `PolyFn`. -/
theorem polyFn_snd : PolyFn sndWord :=
  ⟨.unary .sndW (.var 0), PolyBound.linear 2, trivial, fun x =>
    ⟨1 + x.length + 1, by simp [PolyBound.linear, PolyBound.eval]; omega,
     by simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .sndW) (EvalTo.var _ [x] 0)⟩⟩

/-- Pointwise conditional `fun x => if A x then f x else g x` is `PolyFn` whenever `InP A`,
`PolyFn f`, and `PolyFn g`. -/
theorem polyFn_ite {A : Lang} {f g : Word → Word} (hA : InP A) (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => if A x then f x else g x) := by
  rcases hA with ⟨pA, TA, hofA, hrunA⟩
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hg with ⟨pg, Tg, hofG, hrunG⟩
  refine ⟨.ite pA pf pg, (TA.add (Tf.add Tg)).add (PolyBound.const 1),
    ⟨hofA, hofF, hofG⟩, fun x => ?_⟩
  rcases hrunA x with ⟨vA, sA, hsA, hevA, hhbA⟩
  have h1 := TA.add_le (Tf.add Tg) x.length
  have h2 := Tf.add_le Tg x.length
  have h3 := (TA.add (Tf.add Tg)).add_le (PolyBound.const 1) x.length
  have h4 := PolyBound.le_const 1 x.length
  cases hAx : A x with
  | true =>
      rcases hrunF x with ⟨sf, hsf, hevF⟩
      rw [hAx] at hhbA
      refine ⟨sA + sf + 1, by omega, ?_⟩
      simpa [hAx] using EvalTo.ite_true hevA hhbA hevF
  | false =>
      rcases hrunG x with ⟨sg, hsg, hevG⟩
      rw [hAx] at hhbA
      refine ⟨sA + sg + 1, by omega, ?_⟩
      simpa [hAx] using EvalTo.ite_false hevA hhbA hevG

/-- Constant languages are in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨.const [b], PolyBound.const 2, trivial, fun x =>
    ⟨[b], 2, by simp [PolyBound.const, PolyBound.eval], EvalTo.const _ [x] [b],
     headBool_singleton b⟩⟩

/-- `InP` is closed under complementation. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨p, T, hof, hrun⟩
  refine ⟨.unary .notBit p, T.add (PolyBound.const 1), hof, fun x => ?_⟩
  rcases hrun x with ⟨v, s, hs, hev, hhb⟩
  have h1 := T.add_le (PolyBound.const 1) x.length
  have h2 := PolyBound.le_const 1 x.length
  refine ⟨[!headBool v], s + 0 + 1, by omega, ?_, by simp [complLang, hhb]⟩
  exact EvalTo.unary (op := .notBit) hev

/-- `InP` is closed under precomposition with any `PolyFn`. -/
theorem inP_precomp {L : Lang} {f : Word → Word} (hL : InP L) (hf : PolyFn f) :
    InP (fun x => L (f x)) := by
  rcases hL with ⟨pL, TL, hofL, hrunL⟩
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  refine ⟨.letE pf (shiftProg 1 1 pL),
    (Tf.add (TL.comp (Tf.add (PolyBound.linear 1)))).add (PolyBound.const 1),
    ⟨hofF, shiftProg_oracleFree 1 1 pL hofL⟩, fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  rcases hrunL (f x) with ⟨vL, sL, hsL, hevL, hhbL⟩
  have hfl : (f x).length ≤ (Tf.add (PolyBound.linear 1)).eval x.length := by
    have hl := evalHZ_output_length_single hevF
    have hlin : x.length + 1 ≤ (PolyBound.linear 1).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hadd := Tf.add_le (PolyBound.linear 1) x.length
    omega
  have hsL' : sL ≤ (TL.comp (Tf.add (PolyBound.linear 1))).eval x.length :=
    le_trans hsL (le_trans (TL.mono hfl) (TL.comp_le _ x.length))
  have hevL' : EvalTo (fun _ => false) (shiftProg 1 1 pL) [f x, x] vL sL [] := by
    unfold EvalTo
    have h := evalHZ_extend_env (O := fun _ => false) pL (f x) [x] sL; simpa using h.trans hevL
  have h1 := Tf.add_le (TL.comp (Tf.add (PolyBound.linear 1))) x.length
  have h2 := (Tf.add (TL.comp (Tf.add (PolyBound.linear 1)))).add_le (PolyBound.const 1) x.length
  have h3 := PolyBound.le_const 1 x.length
  exact ⟨vL, sf + sL + 1, by omega, by simpa using EvalTo.letE hevF hevL', hhbL⟩

/-- Equality test between two `PolyFn` functions yields an `InP` language. -/
theorem inP_eq_polyFn {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    InP (fun x => f x == g x) := by
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hg with ⟨pg, Tg, hofG, hrunG⟩
  let B := ((Tf.add Tg).scale 3).add ((PolyBound.linear 3).add (PolyBound.const 3))
  refine ⟨.binary .eqWord pf pg, B, ⟨hofF, hofG⟩, fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  rcases hrunG x with ⟨sg, hsg, hevG⟩
  have hfl := evalHZ_output_length_single hevF
  have hgl := evalHZ_output_length_single hevG
  have ha := Tf.add_le Tg x.length
  have hsc := PolyBound.scale_eval 3 (Tf.add Tg) x.length
  have hlin : 2 * x.length + 3 ≤ (PolyBound.linear 3).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hadd1 := (PolyBound.linear 3).add_le (PolyBound.const 3) x.length
  have hadd2 := ((Tf.add Tg).scale 3).add_le ((PolyBound.linear 3).add (PolyBound.const 3)) x.length
  refine ⟨[f x == g x], sf + sg + ((f x).length + (g x).length) + 1, by dsimp [B]; omega, ?_,
    headBool_singleton _⟩
  simpa [evalBinOp, binOpCost] using EvalTo.binary (op := .eqWord) hevF hevG

/-- Preimage of a single word `{x | f x = y₀}` under any `PolyFn` belongs to `InP`. -/
theorem inP_fiber_polyFn {f : Word → Word} (hf : PolyFn f) (y₀ : Word) :
    InP (fun x => f x == y₀) :=
  inP_eq_polyFn hf (polyFn_const y₀)

/-- `InP` is closed under conjunction (`A x && B x`). -/
theorem inP_and {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x && B x) := by
  rcases hA with ⟨pA, TA, hofA, hrunA⟩
  rcases hB with ⟨pB, TB, hofB, hrunB⟩
  refine ⟨.ite pA pB (.const [false]), (TA.add TB).add (PolyBound.const 3),
    ⟨hofA, hofB, trivial⟩, fun x => ?_⟩
  rcases hrunA x with ⟨vA, sA, hsA, hevA, hhbA⟩
  have h1 := TA.add_le TB x.length
  have h2 := (TA.add TB).add_le (PolyBound.const 3) x.length
  have h3 := PolyBound.le_const 3 x.length
  cases hAx : A x with
  | true =>
      rcases hrunB x with ⟨vB, sB, hsB, hevB, hhbB⟩
      rw [hAx] at hhbA
      refine ⟨vB, sA + sB + 1, by omega, ?_, by simp [hAx, hhbB]⟩
      simpa using EvalTo.ite_true hevA hhbA hevB
  | false =>
      rw [hAx] at hhbA
      refine ⟨[false], sA + 2 + 1, by omega, ?_, by simp [hAx]⟩
      simpa using EvalTo.ite_false hevA hhbA (EvalTo.const _ [x] [false])

/-- `InP` is closed under disjunction (`A x || B x`). -/
theorem inP_or {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x || B x) := by
  have h := inP_compl (inP_and (inP_compl hA) (inP_compl hB))
  convert h using 1
  funext x
  simp only [complLang]
  cases A x <;> cases B x <;> rfl

/-- Singleton language `{w}` belongs to `InP`. -/
theorem inP_singleton (w : Word) : InP (fun x => x == w) :=
  inP_fiber_polyFn polyFn_id w

/-- Every finite list of words defines an `InP` language. -/
theorem inP_mem_list (ws : List Word) : InP (fun x => ws.contains x) := by
  induction ws with
  | nil =>
      convert inP_const false using 1
      funext x; rfl
  | cons w rest ih =>
      have h := inP_or (inP_singleton w) ih
      convert h using 1
      funext x
      rw [List.contains_cons, Bool.or_comm]

/-- Every language bounded in length (`∀ x, N ≤ x.length → L x = false`) belongs to `InP`. -/
theorem inP_of_bounded_length {L : Lang} {N : Nat}
    (hb : ∀ x : Word, N ≤ x.length → L x = false) : InP L := by
  let ws : List Word := ((List.range (2 ^ N - 1)).map ofDyadicIdx).filter (fun w => L w)
  have heq : L = fun x => ws.contains x := by
    funext x
    cases hLx : L x with
    | false =>
        symm
        cases hc : ws.contains x with
        | false => rfl
        | true =>
            have hmem : x ∈ ws := List.mem_of_elem_eq_true hc
            have hLtrue : L x = true := (List.mem_filter.mp hmem).2
            rw [hLx] at hLtrue; cases hLtrue
    | true =>
        symm
        have hlt : x.length < N := by
          by_contra hge
          have := hb x (by omega)
          rw [hLx] at this; cases this
        have hidx : dyadicIdx x < 2 ^ N - 1 := by
          have h1 := (dyadicIdx_bounds x).2
          have h2 : 2 ^ (x.length + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hlt
          omega
        have hmem : x ∈ ws := by
          simp only [ws, List.mem_filter, List.mem_map, List.mem_range]
          exact ⟨⟨dyadicIdx x, hidx, ofDyadicIdx_dyadicIdx x⟩, hLx⟩
        exact List.elem_eq_true_of_mem hmem
  rw [heq]
  exact inP_mem_list ws

/-- Every `InP` language belongs to `InEXP`. -/
theorem inP_sub_inEXP {L : Lang} (hL : InP L) : InEXP L := by
  rcases hL with ⟨p, T, hof, hrun⟩
  rcases T.le_exp with ⟨c, hc⟩
  refine ⟨p, c, hof, fun x => ?_⟩
  rcases hrun x with ⟨v, s, hs, hev, hhb⟩
  exact ⟨v, s, le_trans hs (hc x.length), hev, hhb⟩

/-- Exact length comparison `x.length < N` is in `InP` (via `inP_of_bounded_length`). -/
theorem inP_length_lt (N : Nat) : InP (fun x : Word => decide (x.length < N)) :=
  inP_of_bounded_length (N := N) (fun x hx => by simp [Nat.not_lt.mpr hx])

/-- Exact bit-length equality `x.length == y.length` on `pairWord x y` is `InP` (and `PolyFn`).
We build a concrete `HZProg` `sameLenProg` testing whether two words have identical length. -/
def sameLenProg : HZProg :=
  -- Given `env = [z]`, unpair `x = fst z`, `y = snd z`, strip one bit from `y` for each bit of `x`,
  -- and check that `y` never ran dry prematurely and ends empty.
  .letE (.unary .fstW (.var 0))
    (.letE (.unary .sndW (.var 1))
      -- State `acc = pairWord remY [ok]`, starting at `pairWord y [true]`.
      -- Loop over bits of `x` (`var 1` inside body, `var 0` is `y`).
      (.letE
        (.loopBits (.var 1) (.binary .pairW (.var 0) (.const [true]))
          -- In loop step: `var 0 = [b]`, `var 1 = acc`.
          (.ite (.unary .isNil (.unary .fstW (.var 1)))
            (.binary .pairW (.const []) (.const [false]))
            (.binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))))
        -- Final check: `remY` is empty AND `ok` is `true`.
        (.ite (.unary .sndW (.var 0)) (.unary .isNil (.unary .fstW (.var 0))) (.const [false]))))

/-- `sameLenProg` is oracle-free. -/
theorem sameLenProg_oracleFree : OracleFree sameLenProg := by
  simp [sameLenProg, OracleFree]

/-- Pure state transition for `sameLenProg`. -/
private def sameLenStep (acc : Word) (_b : Bool) : Word :=
  if (fstWord acc).isEmpty then pairWord [] [false]
  else pairWord (fstWord acc).tail (sndWord acc)

private theorem sameLen_fold_spec :
    ∀ (xs ys : Word) (ok : Bool),
      xs.foldl sameLenStep (pairWord ys [ok]) =
        if xs.length ≤ ys.length then pairWord (ys.drop xs.length) [ok]
        else pairWord [] [false]
  | [], ys, ok => by simp
  | _ :: xs, [], ok => by
      simp only [List.foldl_cons, sameLenStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        List.length_cons, List.length_nil]
      rw [sameLen_fold_spec xs [] false]
      cases xs <;> simp
  | _ :: xs, _ :: ys, ok => by
      simp only [List.foldl_cons, sameLenStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
      rw [sameLen_fold_spec xs ys ok]
      by_cases h : xs.length ≤ ys.length
      · simp [h]
      · simp [h]

/-- Exact evaluation of `sameLenProg` on any word `z`: returns `[fstWord z.length == sndWord z.length]`
in polynomial time. -/
theorem inP_sameLen_pair : InP (fun z => (fstWord z).length == (sndWord z).length) := by
  refine ⟨sameLenProg, PolyBound.mk 40 2, sameLenProg_oracleFree, fun z => ?_⟩
  let x := fstWord z
  let y := sndWord z
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hyl : y.length ≤ z.length := sndWord_length_le z
  have hx : EvalTo (fun _ => false) (.unary .fstW (.var 0)) [z] x (1 + z.length + 1) [] :=
    EvalTo.unary (EvalTo.var _ [z] 0)
  have hy : EvalTo (fun _ => false) (.unary .sndW (.var 1)) [x, z] y (1 + z.length + 1) [] :=
    EvalTo.unary (EvalTo.var _ [x, z] 1)
  have hinit : EvalTo (fun _ => false) (.binary .pairW (.var 0) (.const [true])) [y, x, z]
      (pairWord y [true]) (1 + 2 + (2 * y.length + 1) + 1) [] :=
    EvalTo.binary (EvalTo.var _ [y, x, z] 0) (EvalTo.const _ [y, x, z] [true])
  let B := 10 * z.length + 30
  have hloop := evalLoop_spec_const
    (O := fun _ => false)
    (step := .ite (.unary .isNil (.unary .fstW (.var 1)))
      (.binary .pairW (.const []) (.const [false]))
      (.binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1))))
    (env := [y, x, z])
    (Inv := fun acc => ∃ rem ok, acc = pairWord rem [ok] ∧ rem.length ≤ z.length)
    (f := sameLenStep) (B := B)
    (fun b acc hinv => by
      rcases hinv with ⟨rem, ok, rfl, hreml⟩
      have haccLen : (pairWord rem [ok]).length = 2 * rem.length + 2 := by simp
      have hfst : EvalTo (fun _ => false) (.unary .fstW (.var 1))
          ([b] :: pairWord rem [ok] :: [y, x, z]) rem (1 + (pairWord rem [ok]).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .fstW)
            (EvalTo.var (fun _ => false) ([b] :: pairWord rem [ok] :: [y, x, z]) 1)
      have hisNil : EvalTo (fun _ => false) (.unary .isNil (.unary .fstW (.var 1)))
          ([b] :: pairWord rem [ok] :: [y, x, z]) [rem.isEmpty]
          ((1 + (pairWord rem [ok]).length + 1) + 0 + 1) [] :=
        EvalTo.unary (op := .isNil) hfst
      cases rem with
      | nil =>
          have ht : EvalTo (fun _ => false) (.binary .pairW (.const []) (.const [false]))
              ([b] :: pairWord [] [ok] :: [y, x, z]) (pairWord [] [false])
              (1 + 2 + (2 * 0 + 1) + 1) [] :=
            EvalTo.binary (EvalTo.const _ _ []) (EvalTo.const _ _ [false])
          have hite := EvalTo.ite_true
            (f := .binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))
            hisNil rfl ht
          have hstepEq : sameLenStep (pairWord [] [ok]) b = pairWord [] [false] := by
            simp [sameLenStep]
          rw [hstepEq]
          exact ⟨(1 + (pairWord [] [ok]).length + 1 + 0 + 1) + (1 + 2 + (2 * 0 + 1) + 1) + 1,
            by dsimp only [B]; rw [haccLen]; simp,
            by simpa only [List.append_nil, evalBinOp] using hite,
            ⟨[], false, rfl, Nat.zero_le _⟩⟩
      | cons r rs =>
          have htail : EvalTo (fun _ => false) (.unary .tailW (.unary .fstW (.var 1)))
              ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) rs
              ((1 + (pairWord (r :: rs) [ok]).length + 1) + 0 + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .tailW) hfst
          have hsnd : EvalTo (fun _ => false) (.unary .sndW (.var 1))
              ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) [ok]
              (1 + (pairWord (r :: rs) [ok]).length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost] using
              EvalTo.unary (op := .sndW)
                (EvalTo.var (fun _ => false) ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) 1)
          have hf := EvalTo.binary (op := .pairW) htail hsnd
          have hite := EvalTo.ite_false
            (t := .binary .pairW (.const []) (.const [false]))
            hisNil (by simp) hf
          have hstepEq : sameLenStep (pairWord (r :: rs) [ok]) b = pairWord rs [ok] := by
            simp [sameLenStep]
          rw [hstepEq]
          exact ⟨(1 + (pairWord (r :: rs) [ok]).length + 1 + 0 + 1) +
              ((1 + (pairWord (r :: rs) [ok]).length + 1 + 0 + 1) +
                (1 + (pairWord (r :: rs) [ok]).length + 1) +
                binOpCost .pairW rs [ok] + 1) + 1,
            by dsimp only [B, binOpCost]; rw [haccLen]; simp at hreml ⊢; omega,
            by simpa only [List.append_nil, evalBinOp] using hite,
            ⟨rs, ok, rfl, by simp at hreml; omega⟩⟩)
    x (pairWord y [true]) ⟨y, true, rfl, hyl⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  have hfold := sameLen_fold_spec x y true
  rw [hfold] at hloopEv
  have hloopTop := EvalTo.loopBits (EvalTo.var _ [y, x, z] 1) hinit hloopEv
  set res := if x.length ≤ y.length then pairWord (y.drop x.length) [true] else pairWord [] [false]
  have hresLen : res.length ≤ 2 * z.length + 2 := by
    dsimp only [res]
    split_ifs
    · simp only [pairWord_length, List.length_drop, List.length_singleton]; omega
    · simp only [pairWord_length, List.length_nil, List.length_singleton]; omega
  have hsndRes : EvalTo (fun _ => false) (.unary .sndW (.var 0)) [res, y, x, z] (sndWord res)
      (1 + res.length + 1) [] := EvalTo.unary (EvalTo.var _ _ 0)
  by_cases hle : x.length ≤ y.length
  · have hsndEq : sndWord res = [true] := by simp [res, hle]
    have hfstEq : fstWord res = y.drop x.length := by simp [res, hle]
    have hfstRes : EvalTo (fun _ => false) (.unary .fstW (.var 0)) [res, y, x, z] (y.drop x.length)
        (1 + res.length + 1) [] := by
      simpa [evalUnaryOp, unaryOpCost, hfstEq] using
        EvalTo.unary (op := .fstW) (EvalTo.var (fun _ => false) [res, y, x, z] 0)
    have hisNilRes := EvalTo.unary (op := .isNil) hfstRes
    have hfin := EvalTo.ite_true (f := .const [false]) hsndRes (by rw [hsndEq]; rfl) hisNilRes
    have hall := EvalTo.letE hx (EvalTo.letE hy (EvalTo.letE hloopTop hfin))
    have hall' : EvalTo (fun _ => false) sameLenProg [z] [(y.drop x.length).isEmpty]
        (1 + z.length + 1 +
          (1 + z.length + 1 +
            (1 + (1 + 2 + (2 * y.length + 1) + 1) + sLoop + 1 +
              (1 + res.length + 1 + (1 + res.length + 1 + 0 + 1) + 1) + 1) + 1) + 1) [] := by
      simpa only [sameLenProg, evalUnaryOp, unaryOpCost, List.append_nil] using hall
    refine ⟨[(y.drop x.length).isEmpty], _, ?_, hall', ?_⟩
    · simp only [PolyBound.eval, B] at hsLoopB ⊢
      have : x.length * (10 * z.length + 30) ≤ z.length * (10 * z.length + 30) :=
        Nat.mul_le_mul_right _ hxl
      nlinarith
    · simp only [headBool_singleton]
      by_cases heq : x.length = y.length
      · have hnil : y.drop x.length = [] := List.drop_eq_nil_iff.mpr (by omega)
        simp [hnil, x, y] at heq ⊢
        simp [heq]
      · have hne : ¬ y.length ≤ x.length := by omega
        have hnn : (y.drop x.length).isEmpty = false := by
          cases hd : y.drop x.length with
          | nil => exact False.elim (hne (List.drop_eq_nil_iff.mp hd))
          | cons _ _ => rfl
        have hneq : (fstWord z).length ≠ (sndWord z).length := heq
        simp [hnn, hneq]
  · have hsndEq : sndWord res = [false] := by simp [res, hle]
    have hfin := EvalTo.ite_false (t := .unary .isNil (.unary .fstW (.var 0)))
      hsndRes (by rw [hsndEq]; rfl) (EvalTo.const _ [res, y, x, z] [false])
    have hall := EvalTo.letE hx (EvalTo.letE hy (EvalTo.letE hloopTop hfin))
    have hall' : EvalTo (fun _ => false) sameLenProg [z] [false]
        (1 + z.length + 1 +
          (1 + z.length + 1 +
            (1 + (1 + 2 + (2 * y.length + 1) + 1) + sLoop + 1 +
              (1 + res.length + 1 + ([false].length + 1) + 1) + 1) + 1) + 1) [] := by
      simpa only [sameLenProg, List.append_nil] using hall
    refine ⟨[false], _, ?_, hall', ?_⟩
    · simp only [PolyBound.eval, B, List.length_singleton] at hsLoopB ⊢
      have : x.length * (10 * z.length + 30) ≤ z.length * (10 * z.length + 30) :=
        Nat.mul_le_mul_right _ hxl
      nlinarith
    · have hne : (fstWord z).length ≠ (sndWord z).length := by dsimp [x, y] at hle; omega
      simp [hne]

/-! ## Section 4: Immunity, Bi-Immunity, Strong `P`-Bi-Immunity, and Cylinders -/

/-- A language `L` is infinite (`IsInfiniteLang L`) iff it contains words of arbitrarily large
length. -/
def IsInfiniteLang (L : Lang) : Prop :=
  ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ L x = true

/-- Inclusion `A ⊆ L` between decision languages. -/
def SubsetLang (A L : Lang) : Prop :=
  ∀ x : Word, A x = true → L x = true

/-- A language `L` is `P`-immune (`IsPImmune L`) iff `L` is infinite and contains no infinite
`InP` subset. -/
def IsPImmune (L : Lang) : Prop :=
  IsInfiniteLang L ∧ ∀ A : Lang, InP A → IsInfiniteLang A → ¬ SubsetLang A L

/-- A language `L` is `P`-bi-immune (`IsPBiImmune L`) iff both `L` and `complLang L` are
`P`-immune. -/
def IsPBiImmune (L : Lang) : Prop :=
  IsPImmune L ∧ IsPImmune (complLang L)

/-- A word map `f` is finite-to-one if every fiber `f⁻¹(y)` is length-bounded. -/
def FiniteToOne (f : Word → Word) : Prop :=
  ∀ y : Word, ∃ N : Nat, ∀ x : Word, f x = y → x.length < N

/-- A word map `f` is almost 1-to-1 if all collisions `f x = f y` (`x ≠ y`) occur within a bounded
prefix of word lengths. -/
def AlmostOneToOne (f : Word → Word) : Prop :=
  ∃ N : Nat, ∀ x y : Word, (N ≤ x.length ∨ N ≤ y.length) → f x = f y → x = y

/-- `HasInfinitePEquivPairs L` holds if some `InP` binary relation `R` on encoded pairs
`pairWord x y` witnesses infinitely many distinct equivalent pairs `x ≠ y` with `L x = L y`. -/
def HasInfinitePEquivPairs (L : Lang) : Prop :=
  ∃ R : Lang, InP R ∧
    (∀ x y : Word, R (pairWord x y) = true → x ≠ y ∧ L x = L y) ∧
    (∀ N : Nat, ∃ x y : Word, N ≤ max x.length y.length ∧ R (pairWord x y) = true)

/-- A language `L` is strongly `P`-bi-immune (`IsStronglyPBiImmune L`) iff it is `P`-bi-immune,
admits no infinite `InP` pair-equivalence relation, and every `≤_m^p`-reduction from `L` to any
language `B` is almost 1-to-1 (Balcázar–Schöning 1985; Hemaspaandra–Zimand 1996). -/
def IsStronglyPBiImmune (L : Lang) : Prop :=
  IsPBiImmune L ∧ ¬ HasInfinitePEquivPairs L ∧
    (∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → AlmostOneToOne f)

/-- Every `AlmostOneToOne` function is `FiniteToOne`. -/
theorem almostOneToOne_implies_finiteToOne {f : Word → Word} (h : AlmostOneToOne f) :
    FiniteToOne f := by
  rcases h with ⟨N, hN⟩
  intro y
  by_cases hex : ∃ x₀ : Word, N ≤ x₀.length ∧ f x₀ = y
  · rcases hex with ⟨x₀, hx₀N, hx₀y⟩
    refine ⟨max N (x₀.length + 1), fun x hxy => ?_⟩
    have heq : x = x₀ := hN x x₀ (Or.inr hx₀N) (hxy.trans hx₀y.symm)
    subst heq; omega
  · refine ⟨N, fun x hxy => ?_⟩
    by_contra hge
    exact hex ⟨x, by omega, hxy⟩

/-- If neither `L` nor `complLang L` contains an infinite `InP` subset, then both `L` and
`complLang L` are automatically infinite, hence `IsPBiImmune L`. -/
theorem isPBiImmune_of_no_infinite_p_subsets {L : Lang}
    (hpos : ∀ A : Lang, InP A → IsInfiniteLang A → ¬ SubsetLang A L)
    (hneg : ∀ A : Lang, InP A → IsInfiniteLang A → ¬ SubsetLang A (complLang L)) :
    IsPBiImmune L := by
  have hinfL : IsInfiniteLang L := by
    by_contra hnot
    unfold IsInfiniteLang at hnot
    push Not at hnot
    rcases hnot with ⟨N, hN⟩
    have hLfalse : ∀ x : Word, N ≤ x.length → L x = false := by
      intro x hx
      cases hLx : L x with
      | false => rfl
      | true => exact False.elim (hN x hx hLx)
    have hPin : InP (complLang L) := inP_compl (inP_of_bounded_length hLfalse)
    have hInfC : IsInfiniteLang (complLang L) := fun M =>
      ⟨List.replicate (max M N) false, by simp, by
        simp [complLang, hLfalse (List.replicate (max M N) false) (by simp)]⟩
    exact hneg (complLang L) hPin hInfC (fun _ h => h)
  have hinfC : IsInfiniteLang (complLang L) := by
    by_contra hnot
    unfold IsInfiniteLang at hnot
    push Not at hnot
    rcases hnot with ⟨N, hN⟩
    have hCfalse : ∀ x : Word, N ≤ x.length → complLang L x = false := by
      intro x hx
      cases hCx : complLang L x with
      | false => rfl
      | true => exact False.elim (hN x hx hCx)
    have hPin : InP L := by
      have hc := inP_compl (inP_of_bounded_length hCfalse)
      simpa [complLang_complLang] using hc
    have hInfL' : IsInfiniteLang L := fun M =>
      ⟨List.replicate (max M N) false, by simp, by
        have := hCfalse (List.replicate (max M N) false) (by simp)
        simp [complLang] at this; exact this⟩
    exact hpos L hPin hInfL' (fun _ h => h)
  exact ⟨⟨hinfL, hpos⟩, ⟨hinfC, hneg⟩⟩

/-- **Balcázar–Schöning (1985) Characterization of `P`-Bi-Immunity:** a language `L` is
`P`-bi-immune iff every polynomial-time many-one reduction `f` from `L` to any language `B` is
finite-to-one. -/
theorem bs85_p_bi_immune_iff_every_m_red_finite_to_one (L : Lang) :
    IsPBiImmune L ↔ ∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → FiniteToOne f := by
  constructor
  · rintro ⟨⟨_, hpos⟩, ⟨_, hneg⟩⟩ B f ⟨hfP, hred⟩ y
    by_contra hnot
    push Not at hnot
    have hinf : IsInfiniteLang (fun x => f x == y) := fun N => by
      rcases hnot N with ⟨x, hxy, hxN⟩
      exact ⟨x, hxN, beq_iff_eq.mpr hxy⟩
    have hPin : InP (fun x => f x == y) := inP_fiber_polyFn hfP y
    cases hBy : B y with
    | true =>
        apply hpos (fun x => f x == y) hPin hinf
        intro x hx
        have hfx : f x = y := beq_iff_eq.mp hx
        rw [hred x, hfx, hBy]
    | false =>
        apply hneg (fun x => f x == y) hPin hinf
        intro x hx
        have hfx : f x = y := beq_iff_eq.mp hx
        simp [complLang, hred x, hfx, hBy]
  · intro hall
    apply isPBiImmune_of_no_infinite_p_subsets
    · intro A hAP hAinf hAsub
      rcases hAinf 0 with ⟨x₀, _, hx₀A⟩
      have hx₀L : L x₀ = true := hAsub x₀ hx₀A
      let f : Word → Word := fun x => if A x then x₀ else x
      have hfP : PolyFn f := polyFn_ite hAP (polyFn_const x₀) polyFn_id
      have hred : PolyManyOneRed L L f := ⟨hfP, fun x => by
        dsimp only [f]
        cases hAx : A x with
        | true => simp [hAsub x hAx, hx₀L]
        | false => simp⟩
      rcases hall L f hred x₀ with ⟨N, hN⟩
      rcases hAinf N with ⟨x, hxN, hxA⟩
      have hfx : f x = x₀ := by simp [f, hxA]
      have := hN x hfx
      omega
    · intro A hAP hAinf hAsub
      rcases hAinf 0 with ⟨x₀, _, hx₀A⟩
      have hx₀L : L x₀ = false := by
        have := hAsub x₀ hx₀A; simp [complLang] at this; exact this
      let f : Word → Word := fun x => if A x then x₀ else x
      have hfP : PolyFn f := polyFn_ite hAP (polyFn_const x₀) polyFn_id
      have hred : PolyManyOneRed L L f := ⟨hfP, fun x => by
        dsimp only [f]
        cases hAx : A x with
        | true =>
            have hLx : L x = false := by
              have := hAsub x hAx; simp [complLang] at this; exact this
            simp [hLx, hx₀L]
        | false => simp⟩
      rcases hall L f hred x₀ with ⟨N, hN⟩
      rcases hAinf N with ⟨x, hxN, hxA⟩
      have hfx : f x = x₀ := by simp [f, hxA]
      have := hN x hfx
      omega

/-- Every language whose `≤_m^p`-reductions are all `AlmostOneToOne` is automatically
`P`-bi-immune. -/
theorem bs85_almost_one_to_one_implies_bi_immune {L : Lang}
    (h : ∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → AlmostOneToOne f) :
    IsPBiImmune L :=
  (bs85_p_bi_immune_iff_every_m_red_finite_to_one L).mpr fun B f hred =>
    almostOneToOne_implies_finiteToOne (h B f hred)

/-- **Balcázar–Schöning Strong Immunity Collision Obstruction:** if `L` is strongly `P`-bi-immune
and `f` is any `≤_m^p`-reduction from `L` to any language `B`, then `f` is almost 1-to-1 and no
`InP` relation `R` can witness infinitely many distinct colliding pairs `x ≠ y` with `f x = f y`. -/
theorem bs85_strong_bi_immunity_blocks_m_collisions {L B : Lang} {f : Word → Word}
    (hS : IsStronglyPBiImmune L) (hred : PolyManyOneRed L B f) :
    AlmostOneToOne f ∧
    ¬ ∃ R : Lang, InP R ∧
      (∀ x y : Word, R (pairWord x y) = true → x ≠ y ∧ f x = f y) ∧
      (∀ N : Nat, ∃ x y : Word, N ≤ max x.length y.length ∧ R (pairWord x y) = true) := by
  refine ⟨hS.2.2 B f hred, ?_⟩
  rintro ⟨R, hRP, hRcol, hRinf⟩
  apply hS.2.1
  refine ⟨R, hRP, fun x y hR => ?_, hRinf⟩
  rcases hRcol x y hR with ⟨hne, hfeq⟩
  exact ⟨hne, by rw [hred.2 x, hred.2 y, hfeq]⟩

/-- A language `L` is a paddable cylinder (`IsPaddableCylinder L`) if there exist `PolyFn`
padding and unpadding maps `pad` / `unpad` such that `unpad (pad (pairWord x y)) = pairWord x y`,
`L (pad (pairWord x y)) = L x`, and `y.length ≤ (pad (pairWord x y)).length`. -/
structure IsPaddableCylinder (L : Lang) : Type where
  -- Polynomial-time padding map `pairWord x y ↦ pad(x, y)`.
  pad : Word → Word
  -- Polynomial-time inverse unpadding map.
  unpad : Word → Word
  -- `pad` is `PolyFn`.
  pad_poly : PolyFn pad
  -- `unpad` is `PolyFn`.
  unpad_poly : PolyFn unpad
  -- `unpad` recovers `pairWord x y` from `pad (pairWord x y)`.
  unpad_pad : ∀ x y : Word, unpad (pad (pairWord x y)) = pairWord x y
  -- Membership is invariant under padding.
  lang_pad : ∀ x y : Word, L (pad (pairWord x y)) = L x
  -- Padded strings grow at least as long as the padding tag `y`.
  pad_length_ge : ∀ x y : Word, y.length ≤ (pad (pairWord x y)).length

/-- No nonempty paddable cylinder is `P`-immune: padding a single yes-instance `x₀` yields an
infinite `InP` subset `{pad(x₀, y) | y ∈ Σ^*} ⊆ L`. -/
theorem paddableCylinder_not_p_immune {L : Lang} (hC : IsPaddableCylinder L)
    (hne : ∃ x₀ : Word, L x₀ = true) : ¬ IsPImmune L := by
  rcases hne with ⟨x₀, hx₀⟩
  intro hImm
  let reconstruct : Word → Word := fun z => hC.pad (pairWord x₀ (sndWord (hC.unpad z)))
  have hrecP : PolyFn reconstruct :=
    polyFn_comp hC.pad_poly
      (polyFn_pair (polyFn_const x₀) (polyFn_comp polyFn_snd hC.unpad_poly))
  let slice : Lang := fun z => reconstruct z == z
  have hsliceP : InP slice := inP_eq_polyFn hrecP polyFn_id
  have hsliceInf : IsInfiniteLang slice := fun N => by
    let y := List.replicate N false
    refine ⟨hC.pad (pairWord x₀ y), ?_, ?_⟩
    · have := hC.pad_length_ge x₀ y; simp [y] at this; exact this
    · simp [slice, reconstruct, hC.unpad_pad]
  have hsliceSub : SubsetLang slice L := by
    intro z hz
    have hEq : hC.pad (pairWord x₀ (sndWord (hC.unpad z))) = z := beq_iff_eq.mp hz
    rw [← hEq, hC.lang_pad, hx₀]
  exact hImm.2 slice hsliceP hsliceInf hsliceSub

/-- No paddable cylinder is strongly `P`-bi-immune (even without assuming nonemptiness):
unpadding collapses infinitely many distinct padded copies `pad(x, y)` to `pad(x, [])` via a
`≤_m^p`-self-reduction, and equivalently produces an infinite `InP` pair-equivalence relation. -/
theorem paddableCylinder_not_strongly_p_bi_immune {L : Lang} (hC : IsPaddableCylinder L) :
    ¬ IsStronglyPBiImmune L := by
  intro hS
  let checkValid : Lang := fun z =>
    hC.pad (pairWord (fstWord (hC.unpad z)) (sndWord (hC.unpad z))) == z
  have hvalidP : InP checkValid :=
    inP_eq_polyFn
      (polyFn_comp hC.pad_poly
        (polyFn_pair (polyFn_comp polyFn_fst hC.unpad_poly)
          (polyFn_comp polyFn_snd hC.unpad_poly)))
      polyFn_id
  let canon : Word → Word := fun z =>
    if checkValid z then hC.pad (pairWord (fstWord (hC.unpad z)) []) else z
  have hcanonP : PolyFn canon :=
    polyFn_ite hvalidP
      (polyFn_comp hC.pad_poly
        (polyFn_pair (polyFn_comp polyFn_fst hC.unpad_poly) (polyFn_const [])))
      polyFn_id
  have hred : PolyManyOneRed L L canon := ⟨hcanonP, fun z => by
    dsimp only [canon]
    cases hv : checkValid z with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have heq : hC.pad (pairWord (fstWord (hC.unpad z)) (sndWord (hC.unpad z))) = z :=
          beq_iff_eq.mp hv
        conv_lhs => rw [← heq]
        rw [hC.lang_pad, hC.lang_pad]⟩
  rcases hS.2.2 L canon hred with ⟨N, hN⟩
  let z₁ := hC.pad (pairWord [] (List.replicate (N + 1) false))
  let z₂ := hC.pad (pairWord [] (List.replicate (N + 2) false))
  have hz₁Len : N ≤ z₁.length := by
    have := hC.pad_length_ge [] (List.replicate (N + 1) false)
    simp only [List.length_replicate] at this
    dsimp only [z₁]; omega
  have hv₁ : checkValid z₁ = true := by simp [checkValid, z₁, hC.unpad_pad]
  have hv₂ : checkValid z₂ = true := by simp [checkValid, z₂, hC.unpad_pad]
  have hcol : canon z₁ = canon z₂ := by
    simp [canon, hv₁, hv₂, z₁, z₂, hC.unpad_pad]
  have heq : z₁ = z₂ := hN z₁ z₂ (Or.inl hz₁Len) hcol
  have hunp := congrArg hC.unpad heq
  simp only [z₁, z₂, hC.unpad_pad] at hunp
  have hsnd := (pairWord_inj hunp).2
  have hlen := congrArg List.length hsnd
  simp at hlen

/-- Canonical cylinder projection `L_cyl z := L (fstWord z)` attaching an arbitrary padding tag to
any language `L`. -/
def cylinderOf (L : Lang) : Lang := fun z => L (fstWord z)

/-- Every canonical cylinder `cylinderOf L` satisfies `IsPaddableCylinder`. -/
def isPaddableCylinder_cylinderOf (L : Lang) : IsPaddableCylinder (cylinderOf L) where
  pad := fun z => pairWord (fstWord (fstWord z)) z
  unpad := sndWord
  pad_poly := polyFn_pair (polyFn_comp polyFn_fst polyFn_fst) polyFn_id
  unpad_poly := polyFn_snd
  unpad_pad := fun x y => by simp
  lang_pad := fun x y => by simp [cylinderOf]
  pad_length_ge := fun x y => by simp; omega

/-- Concrete paddable CNF-SAT language: a padded binary word `(clauses, padTag)` is satisfiable
iff some Boolean assignment satisfies every clause encoded in `clauses`. -/
def evalLit (asgn : Word) (lit : Word) : Bool :=
  match lit with
  | [] => false
  | sign :: idxBits =>
      let v := asgn.getD (dyadicIdx idxBits) false
      if sign then v else !v

/-- Evaluate a disjunction of encoded literals under assignment `asgn`. -/
def evalClause (asgn : Word) (clause : List Word) : Bool :=
  clause.any (evalLit asgn)

/-- Evaluate a conjunction of clauses (CNF formula) under assignment `asgn`. -/
def evalCNF (asgn : Word) (cnf : List (List Word)) : Bool :=
  cnf.all (evalClause asgn)

/-- Decode a binary word into a CNF formula (list of literal-lists via `decodeWordList`). -/
def decodeCNF (w : Word) : List (List Word) :=
  (decodeWordList w).map decodeWordList

/-- Concrete satisfiability predicate on binary-encoded CNF formulas (checked across all assignments
up to length `w.length`, since no literal in `decodeCNF w` can reference a variable index `≥ 2 ^ w.length`
— and using `Classical.dec` for arbitrary-assignment existential satisfiability). -/
noncomputable def satLang : Lang :=
  fun w => @decide (∃ asgn : Word, evalCNF asgn (decodeCNF w) = true) (Classical.propDecidable _)

/-- Paddable binary-encoded `CNF-SAT` cylinder (`pairWord formulaWord padTag`). -/
noncomputable def paddableSAT : Lang := cylinderOf satLang

/-- Paddable `CNF-SAT` has a trivial yes-instance (the empty CNF `[]` with `evalCNF [] [] = true`). -/
theorem paddableSAT_has_yes : ∃ x₀ : Word, paddableSAT x₀ = true := by
  refine ⟨pairWord [] [], ?_⟩
  simp [paddableSAT, cylinderOf, satLang, decodeCNF, decodeWordList, decodeWordListAux, evalCNF]

/-- Paddable `CNF-SAT` is neither `P`-immune nor strongly `P`-bi-immune. -/
theorem sat_not_p_immune_and_not_strongly_bi_immune :
    ¬ IsPImmune paddableSAT ∧ ¬ IsStronglyPBiImmune paddableSAT :=
  ⟨paddableCylinder_not_p_immune (isPaddableCylinder_cylinderOf satLang) paddableSAT_has_yes,
   paddableCylinder_not_strongly_p_bi_immune (isPaddableCylinder_cylinderOf satLang)⟩

/-- Concrete binary-encoded QBF evaluation: a prefix word `qs` of quantifier bits (`true` = `∃`,
`false` = `∀`) followed by a CNF matrix `matrix`. -/
def evalQBFWords : Word → Word → List (List Word) → Bool
  | [], asgn, cnf => evalCNF asgn cnf
  | true :: qs, asgn, cnf =>
      evalQBFWords qs (asgn ++ [false]) cnf || evalQBFWords qs (asgn ++ [true]) cnf
  | false :: qs, asgn, cnf =>
      evalQBFWords qs (asgn ++ [false]) cnf && evalQBFWords qs (asgn ++ [true]) cnf

/-- Concrete binary-encoded QBF decision language (`pairWord quantifiers matrix`). -/
def qbfLang : Lang :=
  fun w => evalQBFWords (fstWord w) [] (decodeCNF (sndWord w))

/-- Paddable binary-encoded `QBF` cylinder (`pairWord qbfWord padTag`). -/
def paddableQBF : Lang := cylinderOf qbfLang

/-- Paddable `QBF` has a trivial yes-instance (empty quantifier prefix and empty CNF). -/
theorem paddableQBF_has_yes : ∃ x₀ : Word, paddableQBF x₀ = true := by
  refine ⟨pairWord (pairWord [] []) [], ?_⟩
  simp [paddableQBF, cylinderOf, qbfLang, evalQBFWords, decodeCNF, decodeWordList,
    decodeWordListAux, evalCNF]

/-- Paddable `QBF` is neither `P`-immune nor strongly `P`-bi-immune. -/
theorem qbf_not_p_immune_and_not_strongly_bi_immune :
    ¬ IsPImmune paddableQBF ∧ ¬ IsStronglyPBiImmune paddableQBF :=
  ⟨paddableCylinder_not_p_immune (isPaddableCylinder_cylinderOf qbfLang) paddableQBF_has_yes,
   paddableCylinder_not_strongly_p_bi_immune (isPaddableCylinder_cylinderOf qbfLang)⟩

/-! ## Section 5: Strong Self-Reducibility Definitions -/

/-- **Adaptive Ultra-Short Strong Self-Reducibility (`IsAdaptiveStrongSelfRed L`):**
`L` is decided in polynomial time `T` by an adaptive oracle program `M` with oracle `L` such that
for all inputs `x` of length `n ≥ n₀`, every oracle query `q` issued by `M^L(x)` has length at
most `m n`, where the double-exponential profile count `2 ^ (2 ^ (2 ^ (m n + 1) - 1))` over the
entire universe `U_n = Σ^{≤ m n}` is polynomially bounded by `B.eval n`.
(This holds for all ultra-short logarithmic-logarithmic query bounds `m n ≤ log₂ log₂ n - 2`.) -/
structure AdaptiveStrongSelfRedWitness (L : Lang) : Type where
  -- Adaptive oracle program deciding `L` with oracle `L`.
  prog : HZProg
  -- Polynomial step bound for `prog`.
  timeBound : PolyBound
  -- Query length ceiling as a function of input length `n` (need not even be computable).
  queryLen : Nat → Nat
  -- Polynomial upper bound on the total profile count `2 ^ (2 ^ (2 ^ (queryLen n + 1) - 1))`.
  profileBound : PolyBound
  -- Threshold length above which the query length and profile bounds hold.
  threshold : Nat
  -- `prog` decides `L` with oracle `L` within `timeBound` steps, querying only strings of length
  -- `≤ queryLen x.length` for `x.length ≥ threshold`.
  decides : ∀ x : Word, ∃ (v : Word) (s : Nat) (qs : List Word),
    s ≤ timeBound.eval x.length ∧
    EvalTo L prog [x] v s qs ∧
    headBool v = L x ∧
    (threshold ≤ x.length → ∀ q ∈ qs, q.length ≤ queryLen x.length)
  -- The total profile count over `Σ^{≤ queryLen n}` is bounded by `profileBound.eval n` for all
  -- `n ≥ threshold`.
  profile_poly : ∀ n : Nat, threshold ≤ n →
    2 ^ (2 ^ (2 ^ (queryLen n + 1) - 1)) ≤ profileBound.eval n

/-- Propositional predicate asserting `L` admits an adaptive ultra-short strong self-reduction. -/
def IsAdaptiveStrongSelfRed (L : Lang) : Prop := Nonempty (AdaptiveStrongSelfRedWitness L)

/-- Evaluate a `k`-input truth table (encoded as a `Word` of length `2 ^ k` indexed by
`bitsToNat`) on a length-`k` Boolean query-answer vector `ans : Word`. -/
def evalTruthTable (tt : Word) (ans : Word) : Bool :=
  tt.getD (bitsToNat ans) false

/-- **Bounded Truth-Table Logarithmic-Shrinkage Self-Reducibility (`IsBTTLogSelfRed k L`):**
`L` admits a polynomial-time non-adaptive `k`-truth-table self-reduction `gen : Word → Word`
producing `pairWord (encodeWordList qs) tt` (with `qs.length = k` and `tt.length = 2 ^ k`) such
that `L x = evalTruthTable tt (qs.map L)` and for all `x` of length `n ≥ n₀`, every query `q ∈ qs`
has length `≤ m n` where the total number of canonical `k-tt` forms
`(2 ^ (m n + 1)) ^ k * 2 ^ (2 ^ k)` is polynomially bounded by `B.eval n`.
(This holds for all logarithmic query bounds `m n ≤ (c / k) log₂ n`.) -/
structure BTTLogSelfRedWitness (k : Nat) (L : Lang) : Type where
  -- Polynomial-time generator producing `pairWord (encodeWordList qs) tt`.
  gen : Word → Word
  -- `gen` is `PolyFn`.
  gen_poly : PolyFn gen
  -- Query length ceiling as a function of input length `n`.
  queryLen : Nat → Nat
  -- Polynomial upper bound on the number of canonical `k-tt` forms.
  formBound : PolyBound
  -- Threshold length above which the logarithmic-shrinkage bound holds.
  threshold : Nat
  -- Structural and semantic correctness of `gen x` as a `k-tt` self-reduction of `L`.
  spec : ∀ x : Word, ∃ (qs : List Word) (tt : Word),
    gen x = pairWord (encodeWordList qs) tt ∧
    qs.length = k ∧
    tt.length = 2 ^ k ∧
    L x = evalTruthTable tt (qs.map L) ∧
    (threshold ≤ x.length → ∀ q ∈ qs, q.length ≤ queryLen x.length)
  -- The total count of canonical `k-tt` forms `(2 ^ (queryLen n + 1)) ^ k * 2 ^ (2 ^ k)` is
  -- bounded by `formBound.eval n` for all `n ≥ threshold`.
  form_poly : ∀ n : Nat, threshold ≤ n →
    (2 ^ (queryLen n + 1)) ^ k * 2 ^ (2 ^ k) ≤ formBound.eval n

/-- Propositional predicate asserting `L` admits a `k-tt` logarithmic-shrinkage self-reduction. -/
def IsBTTLogSelfRed (k : Nat) (L : Lang) : Prop := Nonempty (BTTLogSelfRedWitness k L)

end PNP.HZ96ImmunityAndStrongSelfRedCore
