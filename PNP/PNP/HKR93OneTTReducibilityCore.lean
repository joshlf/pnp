/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete 1-Truth-Table Reducibility, Clocked Word Transducers, and `E`/`EXP` Core

This module establishes the concrete computational foundations for our formalization of
Steven Homer, Stuart A. Kurtz, and James S. Royer, *"On 1-truth-table-hard languages"*,
*Theoretical Computer Science* 115(2):383–389 (July 1993), `doi:10.1016/0304-3975(93)90126-e`.

## Architecture

1. **Binary Words, Self-Delimiting Pairing, and Unary Tagging (Section 1):**
   - `Word := List Bool`, `Lang := Word → Bool`, `complLang`, `unary`, `parseUnary`,
     `unaryLen`, `pairWord`, and `unpairWord`, with exact invertibility and length identities.
2. **Exact 4-Way Classification of 1-Truth-Table Modes and 2-tt Tables (Section 2):**
   - `OneTTMode` (`constFalse`, `posId`, `negNot`, `constTrue`), `evalMode`,
     `classifyTruthTable`, `encodeModeBits`, `decodeModeBits`, `modeOfWord`, and `queryOfWord`.
   - Proves every Boolean function `g : Bool → Bool` is uniquely represented by a `OneTTMode`
     (`evalMode_classifyTruthTable`, `classifyTruthTable_evalMode`).
   - Defines 2-variable Boolean truth tables (`TwoTTTable`) and `evalTwoTT`.
3. **Concrete Step-Counted Clocked Word Transducers (`WProg`, Section 3):**
   - Finite syntactic transducer language `WProg` with explicit step-counted evaluation
     `evalProg : WProg → Word → Nat → Option (Word × Nat)` and universal bounded simulation
     `WProg.sim` charging realistic interpreter overhead `(code + 1) * (budget + 1) + 1`.
   - Proves exact step accounting (`evalProg_steps_le`), fuel monotonicity (`evalProg_fuel_mono`),
     output length domination (`evalProg_len_le`), and bijective Gödel coding
     (`encodeProg`/`decodeProg`, `decodeProg_encodeProg`).
4. **Concrete Complexity Classes `InP`, `InNP`, `InE`, `InEXP` (Section 4):**
   - Built directly on `WProg` with explicit polynomial (`c * (n + 1) ^ k`), linear-exponent
     (`2 ^ (d * (n + 1))`), and polynomial-exponent (`2 ^ (c * (n + 1) ^ k)`) step bounds.
   - Proves complement closure (`inP_compl`, `inE_compl`, `inEXP_compl`), inclusions
     (`inP_subset_inE`, `inE_subset_inEXP`, `inP_subset_inNP`), polynomial-time composition and
     pairing combinators (`PolyTransducer`, `PolyFn`), and finite lookup tables in `InP`
     (`memListProg`, `finite_lang_inP`).
5. **Concrete Reducibilities (`RedM`, `Red1TT`, `Red1TTDeg`, `Red2TT`, Section 5):**
   - Defines many-one (`RedM`), 1-truth-table (`Red1TT`, plus pair-form equivalence
     `red1TT_iff_pair_form`), fixed-degree 1-truth-table (`Red1TTDeg`), and 2-truth-table
     (`Red2TT`) reductions, along with `IsMHard`, `IsMComplete`, `Is1TTHard`, `Is1TTComplete`,
     `Is1TTDegHard`, `Is2TTHard`, `Is2TTComplete`.
   - Proves `manyOne_imp_oneTT`, `oneTT_imp_twoTT`, transitivity/composition laws, nontriviality
     of `1-tt`-hard languages (`oneTT_hard_nontrivial`), and the key compilation lemma
     `oneTT_pos_or_const_imp_manyOne` showing that any `1-tt` reduction avoiding `negNot`
     compiles directly into a polynomial-time many-one reduction.
-/

set_option autoImplicit false

namespace PNP.HKR93

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Unary Tagging -/

/-- Binary input/output string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary strings. -/
abbrev Lang := Word → Bool

/-- Complement of a binary language. -/
def complLang (A : Lang) : Lang := fun x => !A x

/-- Complementing twice restores the original language. -/
@[simp] theorem complLang_complLang (A : Lang) : complLang (complLang A) = A := by
  funext x
  simp [complLang]

/-- Self-delimiting unary numeral: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Count the length of the leading run of `true` bits in a word. -/
def unaryLen : Word → Nat
  | true :: xs => unaryLen xs + 1
  | _ => 0

/-- `unaryLen` recovers `n` from `unary n ++ rest`. -/
@[simp] theorem unaryLen_unary_append (n : Nat) (rest : Word) :
    unaryLen (unary n ++ rest) = n := by
  induction n with
  | zero => simp [unary, unaryLen]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, unaryLen]
      have h : List.replicate n true ++ [false] ++ rest = unary n ++ rest := rfl
      rw [h, ih]

/-- `unaryLen` recovers `n` from `unary n`. -/
@[simp] theorem unaryLen_unary (n : Nat) : unaryLen (unary n) = n := by
  simpa using unaryLen_unary_append n []

/-- `unaryLen` never exceeds the word length. -/
theorem unaryLen_le_length : ∀ w : Word, unaryLen w ≤ w.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: xs => Nat.succ_le_succ (unaryLen_le_length xs)

/-- Parse a leading `unary n` prefix, returning `some (n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` inverts `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      have h : List.replicate n true ++ [false] ++ rest = unary n ++ rest := rfl
      rw [h, ih]
      rfl

/-- Every successfully parsed word decomposes as `unary n ++ rest`. -/
theorem parseUnary_sound {w : Word} {n : Nat} {rest : Word}
    (h : parseUnary w = some (n, rest)) : w = unary n ++ rest := by
  induction w generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          simp [parseUnary] at h
          rcases h with ⟨rfl, rfl⟩
          simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Both the parsed tag `n` and payload length `rest.length` satisfy `n + 1 + rest.length = w.length`. -/
theorem parseUnary_length {w : Word} {n : Nat} {rest : Word}
    (h : parseUnary w = some (n, rest)) : n + 1 + rest.length = w.length := by
  have hw := parseUnary_sound h
  rw [hw]
  simp [unary]
  omega

/-- Self-delimiting binary pairing `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]
  omega

/-- Inverse of `pairWord`: parses the leading unary length prefix and splits the payload. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  match parseUnary w with
  | none => none
  | some (k, rest) =>
      if k ≤ rest.length then some (rest.take k, rest.drop k) else none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  simp

/-- Every word unpacked by `unpairWord` equals `pairWord a b`. -/
theorem unpairWord_sound {w a b : Word} (h : unpairWord w = some (a, b)) :
    w = pairWord a b := by
  unfold unpairWord at h
  cases hp : parseUnary w with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨k, rest⟩
      simp only [hp] at h
      split at h
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen : (rest.take k).length = k := List.length_take_of_le hle
        have hw := parseUnary_sound hp
        rw [hw]
        simp only [pairWord, hlen, List.append_assoc, List.take_append_drop]
      · simp at h

/-- Both components of `unpairWord w` are strictly shorter than `w`. -/
theorem unpairWord_length_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    a.length ≤ w.length ∧ b.length ≤ w.length := by
  have hw := unpairWord_sound h
  rw [hw, pairWord_length]
  omega

/-- Leading Boolean value of a word (`false` on empty word). -/
def headBool : Word → Bool
  | b :: _ => b
  | [] => false

/-! ## Section 2: Exact 4-Way Classification of `1-tt` Modes and `2-tt` Tables -/

/-- The four possible 1-variable Boolean truth tables of a `1-tt` reduction. -/
inductive OneTTMode where
  -- Constant `false` truth table (ignores query answer).
  | constFalse
  -- Positive identity truth table (`fun b => b`).
  | posId
  -- Negating truth table (`fun b => !b`).
  | negNot
  -- Constant `true` truth table (ignores query answer).
  | constTrue
  deriving DecidableEq, Repr

/-- Evaluate a `OneTTMode` on a single oracle answer bit `b`. -/
def evalMode : OneTTMode → Bool → Bool
  | .constFalse, _ => false
  | .posId, b => b
  | .negNot, b => !b
  | .constTrue, _ => true

/-- Classify any unary Boolean truth table `g : Bool → Bool` into its exact `OneTTMode`. -/
def classifyTruthTable (g : Bool → Bool) : OneTTMode :=
  match g false, g true with
  | false, false => .constFalse
  | false, true => .posId
  | true, false => .negNot
  | true, true => .constTrue

/-- Every unary Boolean truth table equals `evalMode (classifyTruthTable g)`. -/
theorem evalMode_classifyTruthTable (g : Bool → Bool) (b : Bool) :
    evalMode (classifyTruthTable g) b = g b := by
  unfold classifyTruthTable
  cases h0 : g false <;> cases h1 : g true <;> cases b <;> simp [evalMode, h0, h1]

/-- Classifying `evalMode m` recovers `m` identically. -/
@[simp] theorem classifyTruthTable_evalMode (m : OneTTMode) :
    classifyTruthTable (evalMode m) = m := by
  cases m <;> rfl

/-- Canonical 2-bit header encoding of a `OneTTMode`:
`[false, false]` = `constFalse`, `[false, true]` = `posId`,
`[true, false]` = `negNot`, `[true, true]` = `constTrue`. -/
def encodeModeBits : OneTTMode → Word
  | .constFalse => [false, false]
  | .posId => [false, true]
  | .negNot => [true, false]
  | .constTrue => [true, true]

/-- Decode the first two bits of an output word into a `OneTTMode`
(defaulting missing bits to `false`). -/
def modeOfWord (w : Word) : OneTTMode :=
  match headBool w, headBool w.tail with
  | false, false => .constFalse
  | false, true => .posId
  | true, false => .negNot
  | true, true => .constTrue

/-- Strip the 2-bit mode header from an output word to obtain the query word. -/
def queryOfWord (w : Word) : Word := w.tail.tail

/-- Packing a mode and query as `encodeModeBits m ++ q` preserves `modeOfWord`. -/
@[simp] theorem modeOfWord_encodeModeBits (m : OneTTMode) (q : Word) :
    modeOfWord (encodeModeBits m ++ q) = m := by
  cases m <;> rfl

/-- Packing a mode and query as `encodeModeBits m ++ q` preserves `queryOfWord`. -/
@[simp] theorem queryOfWord_encodeModeBits (m : OneTTMode) (q : Word) :
    queryOfWord (encodeModeBits m ++ q) = q := by
  cases m <;> rfl

/-- Explicit 4-bit truth table for a 2-variable Boolean function `(Bool × Bool) → Bool`. -/
structure TwoTTTable where
  -- Output on `(false, false)`.
  tt00 : Bool
  -- Output on `(false, true)`.
  tt01 : Bool
  -- Output on `(true, false)`.
  tt10 : Bool
  -- Output on `(true, true)`.
  tt11 : Bool
  deriving DecidableEq, Repr

/-- Evaluate a `TwoTTTable` on two oracle answers `(b₁, b₂)`. -/
def evalTwoTT (tbl : TwoTTTable) (b₁ b₂ : Bool) : Bool :=
  match b₁, b₂ with
  | false, false => tbl.tt00
  | false, true => tbl.tt01
  | true, false => tbl.tt10
  | true, true => tbl.tt11

/-- Encode a `TwoTTTable` as a 4-bit header word. -/
def encodeTwoTTBits (tbl : TwoTTTable) : Word :=
  [tbl.tt00, tbl.tt01, tbl.tt10, tbl.tt11]

/-- Decode the 4-bit header of a `2-tt` transducer output into a `TwoTTTable`. -/
def twoTTOfWord (w : Word) : TwoTTTable :=
  { tt00 := headBool w
    tt01 := headBool w.tail
    tt10 := headBool w.tail.tail
    tt11 := headBool w.tail.tail.tail }

/-- Strip the 4-bit `TwoTTTable` header from a word. -/
def drop4 (w : Word) : Word := w.tail.tail.tail.tail

/-- `twoTTOfWord` recovers `tbl` from `encodeTwoTTBits tbl ++ rest`. -/
@[simp] theorem twoTTOfWord_encodeTwoTTBits (tbl : TwoTTTable) (rest : Word) :
    twoTTOfWord (encodeTwoTTBits tbl ++ rest) = tbl := by
  cases tbl
  rfl

/-- `drop4` recovers `rest` from `encodeTwoTTBits tbl ++ rest`. -/
@[simp] theorem drop4_encodeTwoTTBits (tbl : TwoTTTable) (rest : Word) :
    drop4 (encodeTwoTTBits tbl ++ rest) = rest := by
  cases tbl
  rfl

/-- Lift a `OneTTMode` to a `TwoTTTable` ignoring its second query bit. -/
def liftOneTTTable (m : OneTTMode) : TwoTTTable :=
  { tt00 := evalMode m false
    tt01 := evalMode m false
    tt10 := evalMode m true
    tt11 := evalMode m true }

/-- Evaluating `liftOneTTTable m` agrees with `evalMode m` on the first answer bit. -/
@[simp] theorem evalTwoTT_liftOneTTTable (m : OneTTMode) (b₁ b₂ : Bool) :
    evalTwoTT (liftOneTTTable m) b₁ b₂ = evalMode m b₁ := by
  cases m <;> cases b₁ <;> cases b₂ <;> rfl

/-- The 2-variable `XOR` truth table. -/
def xorTable : TwoTTTable := ⟨false, true, true, false⟩

/-- Evaluating `xorTable` computes Boolean `xor`. -/
@[simp] theorem evalTwoTT_xorTable (b₁ b₂ : Bool) :
    evalTwoTT xorTable b₁ b₂ = xor b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

/-- The 2-variable `AND` truth table. -/
def andTable : TwoTTTable := ⟨false, false, false, true⟩

/-- Evaluating `andTable` computes Boolean `&&`. -/
@[simp] theorem evalTwoTT_andTable (b₁ b₂ : Bool) :
    evalTwoTT andTable b₁ b₂ = (b₁ && b₂) := by
  cases b₁ <;> cases b₂ <;> rfl

/-! ## Section 3: Concrete Step-Counted Clocked Word Transducers (`WProg`) -/

/-- Simulation clock specification for the universal bounded interpreter primitive `WProg.sim`. -/
inductive BudgetKind where
  -- Budget equal to the bit length of the third subprogram's output word.
  | wordLen
  -- Polynomial budget `(x.length + 1) ^ (d + 1)` on outer input `x`.
  | polyDeg (d : Nat)
  -- Exponential budget `2 ^ x.length` on outer input `x`.
  | expLin
  deriving DecidableEq, Repr

/-- Concrete deterministic word-transducer syntax supporting composition, pairing, branching,
polynomial zero-padding, length comparison, and step-charged universal simulation. -/
inductive WProg where
  -- Identity transducer `x ↦ x`.
  | id : WProg
  -- Constant word transducer `x ↦ w`.
  | const (w : Word) : WProg
  -- Prepend a single bit `b` (`x ↦ b :: x`).
  | consBit (b : Bool) : WProg
  -- Tail of a word (`x ↦ x.tail`).
  | tail : WProg
  -- Extract leading bit as singleton word (`b :: _ ↦ [b]`, `[] ↦ []`).
  | headBit : WProg
  -- Boolean negation on leading bit (`true :: _ ↦ [false]`, otherwise `[true]`).
  | notBit : WProg
  -- Exact equality test against a constant word `w`.
  | eqConst (w : Word) : WProg
  -- Extract leading unary tag `unary e` if `parseUnary x = some (e, _)`, else `[]`.
  | unaryTag : WProg
  -- Extract left unpair component `unary e.unpair.1` from leading unary tag `e`, else `[]`.
  | unaryTagLeft : WProg
  -- Extract payload `rest` after leading unary tag `unary e`, else `[]`.
  | unaryRest : WProg
  -- Return `[true]` iff `parseUnary x` succeeds, else `[false]`.
  | isUnary : WProg
  -- First component of `unpairWord x`, else `[]`.
  | unpairFst : WProg
  -- Second component of `unpairWord x`, else `[]`.
  | unpairSnd : WProg
  -- Return `[true]` iff `unpairWord x` succeeds, else `[false]`.
  | isPair : WProg
  -- Emit `c * (x.length + 1) ^ k` zero (`false`) bits.
  | repZero (c k : Nat) : WProg
  -- Sequential composition `x ↦ f (g x)`.
  | comp (f g : WProg) : WProg
  -- Self-delimiting pairing `x ↦ pairWord (f x) (g x)`.
  | pair (f g : WProg) : WProg
  -- Word concatenation `x ↦ f x ++ g x`.
  | append (f g : WProg) : WProg
  -- Conditional branch on `headBool (c x)`.
  | branch (c t f : WProg) : WProg
  -- Length comparison `x ↦ [decide ((f x).length ≤ (g x).length)]`.
  | leLen (f g : WProg) : WProg
  -- Universal bounded simulation of `decodeProg (unaryLen (codeP x))` on `targetP x`
  -- under clock `bk` (using `budgetP x` when `bk = .wordLen`).
  | sim (bk : BudgetKind) (codeP targetP budgetP : WProg) : WProg
  deriving DecidableEq, Repr

/-! ### Explicit Bijective Gödel Numbering of `WProg` -/

/-- Encode a binary word into `Nat` bijectively via `Nat.pair`. -/
def encodeWord : Word → Nat
  | [] => 0
  | b :: xs => Nat.pair (if b then 1 else 0) (encodeWord xs) + 1

/-- Decode a `Nat` back into a binary word. -/
def decodeWord : Nat → Word
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      (p.1 % 2 == 1) :: decodeWord p.2
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

/-- `decodeWord` is a left inverse to `encodeWord`. -/
@[simp] theorem decodeWord_encodeWord : ∀ w : Word, decodeWord (encodeWord w) = w
  | [] => by simp [encodeWord, decodeWord]
  | b :: xs => by
      simp only [encodeWord]
      rw [decodeWord]
      simp only [Nat.unpair_pair]
      cases b <;> simp [decodeWord_encodeWord xs]

/-- Encode a `BudgetKind` into `Nat`. -/
def encodeBudget : BudgetKind → Nat
  | .wordLen => 0
  | .expLin => 1
  | .polyDeg d => d + 2

/-- Decode a `Nat` into a `BudgetKind`. -/
def decodeBudget : Nat → BudgetKind
  | 0 => .wordLen
  | 1 => .expLin
  | d + 2 => .polyDeg d

/-- `decodeBudget` is a left inverse to `encodeBudget`. -/
@[simp] theorem decodeBudget_encodeBudget : ∀ bk : BudgetKind, decodeBudget (encodeBudget bk) = bk
  | .wordLen => rfl
  | .expLin => rfl
  | .polyDeg _ => rfl

/-- Explicit Gödel numbering of `WProg` into `Nat`. Every compound constructor's payload strictly
decreases under `Nat.unpair` after subtracting `1`. -/
def encodeProg : WProg → Nat
  | .id => Nat.pair 0 0 + 1
  | .const w => Nat.pair 1 (encodeWord w) + 1
  | .consBit b => Nat.pair 2 (if b then 1 else 0) + 1
  | .tail => Nat.pair 3 0 + 1
  | .headBit => Nat.pair 4 0 + 1
  | .notBit => Nat.pair 5 0 + 1
  | .eqConst w => Nat.pair 6 (encodeWord w) + 1
  | .unaryTag => Nat.pair 7 0 + 1
  | .unaryTagLeft => Nat.pair 8 0 + 1
  | .unaryRest => Nat.pair 9 0 + 1
  | .isUnary => Nat.pair 10 0 + 1
  | .unpairFst => Nat.pair 11 0 + 1
  | .unpairSnd => Nat.pair 12 0 + 1
  | .isPair => Nat.pair 13 0 + 1
  | .repZero c k => Nat.pair 14 (Nat.pair c k) + 1
  | .comp f g => Nat.pair 15 (Nat.pair (encodeProg f) (encodeProg g)) + 1
  | .pair f g => Nat.pair 16 (Nat.pair (encodeProg f) (encodeProg g)) + 1
  | .append f g => Nat.pair 17 (Nat.pair (encodeProg f) (encodeProg g)) + 1
  | .branch c t f =>
      Nat.pair 18 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f))) + 1
  | .leLen f g => Nat.pair 19 (Nat.pair (encodeProg f) (encodeProg g)) + 1
  | .sim bk c t b =>
      Nat.pair 20 (Nat.pair (encodeBudget bk)
        (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg b)))) + 1

/-- Total decoder `Nat → WProg` inverting `encodeProg` (with `0` and unknown tags mapping to
`.id`). -/
def decodeProg : Nat → WProg
  | 0 => .id
  | n + 1 =>
      match (Nat.unpair n).1 with
      | 0 => .id
      | 1 => .const (decodeWord (Nat.unpair n).2)
      | 2 => .consBit ((Nat.unpair n).2 % 2 == 1)
      | 3 => .tail
      | 4 => .headBit
      | 5 => .notBit
      | 6 => .eqConst (decodeWord (Nat.unpair n).2)
      | 7 => .unaryTag
      | 8 => .unaryTagLeft
      | 9 => .unaryRest
      | 10 => .isUnary
      | 11 => .unpairFst
      | 12 => .unpairSnd
      | 13 => .isPair
      | 14 => .repZero (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair n).2).2
      | 15 => .comp (decodeProg (Nat.unpair (Nat.unpair n).2).1)
                    (decodeProg (Nat.unpair (Nat.unpair n).2).2)
      | 16 => .pair (decodeProg (Nat.unpair (Nat.unpair n).2).1)
                    (decodeProg (Nat.unpair (Nat.unpair n).2).2)
      | 17 => .append (decodeProg (Nat.unpair (Nat.unpair n).2).1)
                      (decodeProg (Nat.unpair (Nat.unpair n).2).2)
      | 18 =>
          .branch (decodeProg (Nat.unpair (Nat.unpair n).2).1)
                  (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
                  (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2)
      | 19 => .leLen (decodeProg (Nat.unpair (Nat.unpair n).2).1)
                     (decodeProg (Nat.unpair (Nat.unpair n).2).2)
      | 20 =>
          .sim (decodeBudget (Nat.unpair (Nat.unpair n).2).1)
               (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
               (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).1)
               (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).2)
      | _ => .id
termination_by n => n
decreasing_by
  all_goals
    have h0 : (Nat.unpair n).2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    have h1 : (Nat.unpair (Nat.unpair n).2).1 ≤ (Nat.unpair n).2 := Nat.unpair_left_le _
    have h2 : (Nat.unpair (Nat.unpair n).2).2 ≤ (Nat.unpair n).2 := Nat.unpair_right_le _
    have h3 : (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 ≤ (Nat.unpair (Nat.unpair n).2).2 :=
      Nat.unpair_left_le _
    have h4 : (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2 ≤ (Nat.unpair (Nat.unpair n).2).2 :=
      Nat.unpair_right_le _
    have h5 : (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).1 ≤
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2 := Nat.unpair_left_le _
    have h6 : (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).2 ≤
        (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2 := Nat.unpair_right_le _
    omega

/-- `decodeProg` is a left inverse to `encodeProg`, giving a concrete effective enumeration of all
`WProg` transducers. -/
@[simp] theorem decodeProg_encodeProg : ∀ p : WProg, decodeProg (encodeProg p) = p
  | .id => by rw [encodeProg, decodeProg]; simp
  | .const w => by rw [encodeProg, decodeProg]; simp
  | .consBit b => by cases b <;> (rw [encodeProg, decodeProg]; simp)
  | .tail => by rw [encodeProg, decodeProg]; simp
  | .headBit => by rw [encodeProg, decodeProg]; simp
  | .notBit => by rw [encodeProg, decodeProg]; simp
  | .eqConst w => by rw [encodeProg, decodeProg]; simp
  | .unaryTag => by rw [encodeProg, decodeProg]; simp
  | .unaryTagLeft => by rw [encodeProg, decodeProg]; simp
  | .unaryRest => by rw [encodeProg, decodeProg]; simp
  | .isUnary => by rw [encodeProg, decodeProg]; simp
  | .unpairFst => by rw [encodeProg, decodeProg]; simp
  | .unpairSnd => by rw [encodeProg, decodeProg]; simp
  | .isPair => by rw [encodeProg, decodeProg]; simp
  | .repZero c k => by rw [encodeProg, decodeProg]; simp
  | .comp f g => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg f, decodeProg_encodeProg g]
  | .pair f g => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg f, decodeProg_encodeProg g]
  | .append f g => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg f, decodeProg_encodeProg g]
  | .branch c t f => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg c, decodeProg_encodeProg t, decodeProg_encodeProg f]
  | .leLen f g => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg f, decodeProg_encodeProg g]
  | .sim bk c t b => by
      rw [encodeProg, decodeProg]
      simp [decodeProg_encodeProg c, decodeProg_encodeProg t, decodeProg_encodeProg b]

/-! ### Step-Counted Clocked Evaluation -/

/-- Compute the numeric inner step budget from a `BudgetKind`, outer input `x`, and budget word
`bw`. -/
def evalBudget (bk : BudgetKind) (x bw : Word) : Nat :=
  match bk with
  | .wordLen => bw.length
  | .polyDeg d => (x.length + 1) ^ (d + 1)
  | .expLin => 2 ^ x.length

/-- Step-counted clocked evaluation of a `WProg` transducer on input `x` with step budget `fuel`.
Returns `some (out, used)` when execution finishes within `fuel` steps, or `none` if `fuel` is
insufficient. Every primitive charges at least `1` step, every output bit is paid for, and
`WProg.sim` charges `(code + 1) * (budget + 1) + 1` interpreter steps. -/
def evalProg (p : WProg) (x : Word) (fuel : Nat) : Option (Word × Nat) :=
  match p with
  | .id =>
      let cost := 1
      if cost ≤ fuel then some (x, cost) else none
  | .const w =>
      let cost := w.length + 1
      if cost ≤ fuel then some (w, cost) else none
  | .consBit b =>
      let cost := 1
      if cost ≤ fuel then some (b :: x, cost) else none
  | .tail =>
      let cost := 1
      if cost ≤ fuel then some (x.tail, cost) else none
  | .headBit =>
      let cost := 1
      if cost ≤ fuel then
        some (match x with | b :: _ => [b] | [] => [], cost)
      else none
  | .notBit =>
      let cost := 1
      if cost ≤ fuel then
        some ([!headBool x], cost)
      else none
  | .eqConst w =>
      let cost := x.length + w.length + 1
      if cost ≤ fuel then some ([decide (x = w)], cost) else none
  | .unaryTag =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match parseUnary x with | some (e, _) => unary e | none => []
        some (out, cost)
      else none
  | .unaryTagLeft =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match parseUnary x with | some (e, _) => unary e.unpair.1 | none => []
        some (out, cost)
      else none
  | .unaryRest =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match parseUnary x with | some (_, rest) => rest | none => []
        some (out, cost)
      else none
  | .isUnary =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match parseUnary x with | some _ => [true] | none => [false]
        some (out, cost)
      else none
  | .unpairFst =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match unpairWord x with | some (a, _) => a | none => []
        some (out, cost)
      else none
  | .unpairSnd =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match unpairWord x with | some (_, b) => b | none => []
        some (out, cost)
      else none
  | .isPair =>
      let cost := x.length + 1
      if cost ≤ fuel then
        let out := match unpairWord x with | some _ => [true] | none => [false]
        some (out, cost)
      else none
  | .repZero c k =>
      let m := c * (x.length + 1) ^ k
      let cost := m + 1
      if cost ≤ fuel then some (List.replicate m false, cost) else none
  | .comp f g =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg g x fuel' with
          | none => none
          | some (y, s1) =>
              if h1 : s1 ≤ fuel' then
                match evalProg f y (fuel' - s1) with
                | none => none
                | some (z, s2) => some (z, 1 + s1 + s2)
              else none
  | .pair f g =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg f x fuel' with
          | none => none
          | some (y1, s1) =>
              if h1 : s1 ≤ fuel' then
                match evalProg g x (fuel' - s1) with
                | none => none
                | some (y2, s2) =>
                    let extra := 2 * y1.length + y2.length + 1
                    let total := 1 + s1 + s2 + extra
                    if total ≤ fuel' + 1 then some (pairWord y1 y2, total) else none
              else none
  | .append f g =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg f x fuel' with
          | none => none
          | some (y1, s1) =>
              if h1 : s1 ≤ fuel' then
                match evalProg g x (fuel' - s1) with
                | none => none
                | some (y2, s2) =>
                    let extra := y1.length + y2.length
                    let total := 1 + s1 + s2 + extra
                    if total ≤ fuel' + 1 then some (y1 ++ y2, total) else none
              else none
  | .branch c t f =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg c x fuel' with
          | none => none
          | some (cv, sc) =>
              if hc : sc ≤ fuel' then
                let chosen := if headBool cv then t else f
                match evalProg chosen x (fuel' - sc) with
                | none => none
                | some (out, sb) => some (out, 1 + sc + sb)
              else none
  | .leLen f g =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg f x fuel' with
          | none => none
          | some (y1, s1) =>
              if h1 : s1 ≤ fuel' then
                match evalProg g x (fuel' - s1) with
                | none => none
                | some (y2, s2) =>
                    let total := 1 + s1 + s2
                    if total ≤ fuel' + 1 then
                      some ([decide (y1.length ≤ y2.length)], total)
                    else none
              else none
  | .sim bk codeP targetP budgetP =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalProg codeP x fuel' with
          | none => none
          | some (cw, sc) =>
              if h1 : sc ≤ fuel' then
                match evalProg targetP x (fuel' - sc) with
                | none => none
                | some (tw, st) =>
                    if h2 : sc + st ≤ fuel' then
                      match evalProg budgetP x (fuel' - sc - st) with
                      | none => none
                      | some (bw, sb) =>
                          let code := unaryLen cw
                          let B := evalBudget bk x bw
                          let simCost := (code + 1) * (B + 1) + 1
                          let total := 1 + sc + st + sb + simCost
                          if htot : total ≤ fuel' + 1 then
                            have hB_lt : B < fuel' + 1 := by
                              have hle : B + 1 ≤ (code + 1) * (B + 1) :=
                                Nat.le_mul_of_pos_left (B + 1) (Nat.succ_pos code)
                              omega
                            match evalProg (decodeProg code) tw B with
                            | some (out, _) => some (true :: out, total)
                            | none => some ([false], total)
                          else none
                    else none
              else none
termination_by fuel

/-- Structural helper: every halted `evalProg` returns `used ≥ 1` and `used ≤ fuel`. -/
theorem evalProg_steps_bounds :
    ∀ (fuel : Nat) (p : WProg) (x out : Word) (used : Nat),
      evalProg p x fuel = some (out, used) → 1 ≤ used ∧ used ≤ fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p x out used h
    cases p with
    | id | const _ | consBit _ | tail | headBit | notBit | eqConst _ | unaryTag | unaryTagLeft
      | unaryRest | isUnary | unpairFst | unpairSnd | isPair | repZero _ _ =>
        unfold evalProg at h
        dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          omega
        · simp at h
    | comp f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hg : evalProg g x fuel' with
            | none => simp [hg] at h
            | some r1 =>
                rcases r1 with ⟨y, s1⟩
                simp only [hg] at h
                split at h
                · rename_i h1
                  cases hf : evalProg f y (fuel' - s1) with
                  | none => simp [hf] at h
                  | some r2 =>
                      rcases r2 with ⟨z, s2⟩
                      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨_, rfl⟩
                      have hs2 := ih (fuel' - s1) (by omega) f y z s2 hf
                      omega
                · simp at h
    | pair f g | append f g | leLen f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨_, rfl⟩
                        omega
                      · simp at h
                · simp at h
    | branch c t f =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg c x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cv, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases hb : evalProg (if headBool cv then t else f) x (fuel' - sc) with
                  | none => simp [hb] at h
                  | some r2 =>
                      rcases r2 with ⟨z, sb⟩
                      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨_, rfl⟩
                      have hsb := ih (fuel' - sc) (by omega) _ x z sb hb
                      omega
                · simp at h
    | sim bk codeP targetP budgetP =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg codeP x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cw, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases ht : evalProg targetP x (fuel' - sc) with
                  | none => simp [ht] at h
                  | some r2 =>
                      rcases r2 with ⟨tw, st⟩
                      simp only [ht] at h
                      split at h
                      · rename_i h2
                        cases hb : evalProg budgetP x (fuel' - sc - st) with
                        | none => simp [hb] at h
                        | some r3 =>
                            rcases r3 with ⟨bw, sb⟩
                            simp only [hb] at h
                            split at h
                            · rename_i htot
                              cases hsim : evalProg (decodeProg (unaryLen cw)) tw
                                (evalBudget bk x bw) with
                              | none =>
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨_, rfl⟩
                                  omega
                              | some r4 =>
                                  rcases r4 with ⟨out4, s4⟩
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨_, rfl⟩
                                  omega
                            · simp at h
                      · simp at h
                · simp at h

/-- Step usage never exceeds the provided fuel budget. -/
theorem evalProg_steps_le {p : WProg} {x out : Word} {fuel used : Nat}
    (h : evalProg p x fuel = some (out, used)) : used ≤ fuel :=
  (evalProg_steps_bounds fuel p x out used h).2

/-- Exact fuel monotonicity: increasing the fuel budget never changes the output or step count
of a halting `WProg` computation. -/
theorem evalProg_fuel_mono :
    ∀ (fuel : Nat) (p : WProg) (x out : Word) (used fuel' : Nat),
      evalProg p x fuel = some (out, used) → fuel ≤ fuel' →
      evalProg p x fuel' = some (out, used) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p x out used fuel' h hle
    cases p with
    | id | const _ | consBit _ | tail | headBit | notBit | eqConst _ | unaryTag | unaryTagLeft
      | unaryRest | isUnary | unpairFst | unpairSnd | isPair | repZero _ _ =>
        unfold evalProg at h ⊢
        dsimp only at h ⊢
        split at h
        · rename_i hcost
          have hcost' : _ ≤ fuel' := Nat.le_trans hcost hle
          simpa [hcost'] using h
        · simp at h
    | comp f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hg : evalProg g x f1 with
                | none => simp [hg] at h
                | some r1 =>
                    rcases r1 with ⟨y, s1⟩
                    simp only [hg] at h
                    split at h
                    · rename_i h1
                      have hg' := ih f1 (by omega) g x y s1 f2 hg (by omega)
                      have h1' : s1 ≤ f2 := by omega
                      cases hf : evalProg f y (f1 - s1) with
                      | none => simp [hf] at h
                      | some r2 =>
                          rcases r2 with ⟨z, s2⟩
                          simp only [hf] at h
                          have hf' := ih (f1 - s1) (by omega) f y z s2 (f2 - s1) hf (by omega)
                          simpa [hg', h1', hf'] using h
                    · simp at h
    | pair f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hf : evalProg f x f1 with
                | none => simp [hf] at h
                | some r1 =>
                    rcases r1 with ⟨y1, s1⟩
                    simp only [hf] at h
                    split at h
                    · rename_i h1
                      have hf' := ih f1 (by omega) f x y1 s1 f2 hf (by omega)
                      have h1' : s1 ≤ f2 := by omega
                      cases hg : evalProg g x (f1 - s1) with
                      | none => simp [hg] at h
                      | some r2 =>
                          rcases r2 with ⟨y2, s2⟩
                          simp only [hg] at h
                          have hg' := ih (f1 - s1) (by omega) g x y2 s2 (f2 - s1) hg (by omega)
                          split at h
                          · rename_i htot
                            have htot' : _ ≤ f2 + 1 := Nat.le_trans htot hle
                            simpa [hf', h1', hg', htot'] using h
                          · simp at h
                    · simp at h
    | append f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hf : evalProg f x f1 with
                | none => simp [hf] at h
                | some r1 =>
                    rcases r1 with ⟨y1, s1⟩
                    simp only [hf] at h
                    split at h
                    · rename_i h1
                      have hf' := ih f1 (by omega) f x y1 s1 f2 hf (by omega)
                      have h1' : s1 ≤ f2 := by omega
                      cases hg : evalProg g x (f1 - s1) with
                      | none => simp [hg] at h
                      | some r2 =>
                          rcases r2 with ⟨y2, s2⟩
                          simp only [hg] at h
                          have hg' := ih (f1 - s1) (by omega) g x y2 s2 (f2 - s1) hg (by omega)
                          split at h
                          · rename_i htot
                            have htot' : _ ≤ f2 + 1 := Nat.le_trans htot hle
                            simpa [hf', h1', hg', htot'] using h
                          · simp at h
                    · simp at h
    | branch c t f =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hc : evalProg c x f1 with
                | none => simp [hc] at h
                | some r1 =>
                    rcases r1 with ⟨cv, sc⟩
                    simp only [hc] at h
                    split at h
                    · rename_i h1
                      have hc' := ih f1 (by omega) c x cv sc f2 hc (by omega)
                      have h1' : sc ≤ f2 := by omega
                      cases hb : evalProg (if headBool cv then t else f) x (f1 - sc) with
                      | none => simp [hb] at h
                      | some r2 =>
                          rcases r2 with ⟨z, sb⟩
                          simp only [hb] at h
                          have hb' := ih (f1 - sc) (by omega)
                            (if headBool cv then t else f) x z sb (f2 - sc) hb (by omega)
                          simpa [hc', h1', hb'] using h
                    · simp at h
    | leLen f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hf : evalProg f x f1 with
                | none => simp [hf] at h
                | some r1 =>
                    rcases r1 with ⟨y1, s1⟩
                    simp only [hf] at h
                    split at h
                    · rename_i h1
                      have hf' := ih f1 (by omega) f x y1 s1 f2 hf (by omega)
                      have h1' : s1 ≤ f2 := by omega
                      cases hg : evalProg g x (f1 - s1) with
                      | none => simp [hg] at h
                      | some r2 =>
                          rcases r2 with ⟨y2, s2⟩
                          simp only [hg] at h
                          have hg' := ih (f1 - s1) (by omega) g x y2 s2 (f2 - s1) hg (by omega)
                          split at h
                          · rename_i htot
                            have htot' : _ ≤ f2 + 1 := Nat.le_trans htot hle
                            simpa [hf', h1', hg', htot'] using h
                          · simp at h
                    · simp at h
    | sim bk codeP targetP budgetP =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ f1 =>
            cases fuel' with
            | zero => omega
            | succ f2 =>
                simp only [evalProg] at h ⊢
                cases hc : evalProg codeP x f1 with
                | none => simp [hc] at h
                | some r1 =>
                    rcases r1 with ⟨cw, sc⟩
                    simp only [hc] at h
                    split at h
                    · rename_i h1
                      have hc' := ih f1 (by omega) codeP x cw sc f2 hc (by omega)
                      have h1' : sc ≤ f2 := by omega
                      cases ht : evalProg targetP x (f1 - sc) with
                      | none => simp [ht] at h
                      | some r2 =>
                          rcases r2 with ⟨tw, st⟩
                          simp only [ht] at h
                          split at h
                          · rename_i h2
                            have ht' := ih (f1 - sc) (by omega)
                              targetP x tw st (f2 - sc) ht (by omega)
                            have h2' : sc + st ≤ f2 := by omega
                            cases hb : evalProg budgetP x (f1 - sc - st) with
                            | none => simp [hb] at h
                            | some r3 =>
                                rcases r3 with ⟨bw, sb⟩
                                simp only [hb] at h
                                have hb' := ih (f1 - sc - st) (by omega)
                                  budgetP x bw sb (f2 - sc - st) hb (by omega)
                                split at h
                                · rename_i htot
                                  have htot' : _ ≤ f2 + 1 := Nat.le_trans htot hle
                                  simp only [hc', h1', ht', h2', hb', htot', dite_true]
                                  exact h
                                · simp at h
                          · simp at h
                    · simp at h

/-- If two fuels both halt on `(p, x)`, they produce the exact same output word and step count. -/
theorem evalProg_unique {p : WProg} {x out₁ out₂ : Word} {f₁ f₂ s₁ s₂ : Nat}
    (h₁ : evalProg p x f₁ = some (out₁, s₁))
    (h₂ : evalProg p x f₂ = some (out₂, s₂)) : out₁ = out₂ ∧ s₁ = s₂ := by
  have h₁' := evalProg_fuel_mono f₁ p x out₁ s₁ (max f₁ f₂) h₁ (Nat.le_max_left f₁ f₂)
  have h₂' := evalProg_fuel_mono f₂ p x out₂ s₂ (max f₁ f₂) h₂ (Nat.le_max_right f₁ f₂)
  rw [h₁'] at h₂'
  simp only [Option.some.injEq, Prod.mk.injEq] at h₂'
  exact h₂'

/-- Output length bound: every halting `WProg` satisfies `out.length ≤ x.length + used`. -/
theorem evalProg_len_le :
    ∀ (fuel : Nat) (p : WProg) (x out : Word) (used : Nat),
      evalProg p x fuel = some (out, used) → out.length ≤ x.length + used := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p x out used h
    cases p with
    | id =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
        · simp at h
    | const w =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
        · simp at h
    | consBit b =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · simp at h
    | tail =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp [List.length_tail]; omega
        · simp at h
    | headBit =>
        unfold evalProg at h
        dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; cases x <;> simp
        · simp at h
    | notBit =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp
        · simp at h
    | eqConst w =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp; omega
        · simp at h
    | unaryTag =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases hp : parseUnary x with
          | none => simp
          | some p =>
              rcases p with ⟨e, rest⟩
              have hl := parseUnary_length hp
              simp [unary]; omega
        · simp at h
    | unaryTagLeft =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases hp : parseUnary x with
          | none => simp
          | some p =>
              rcases p with ⟨e, rest⟩
              have hl := parseUnary_length hp
              have hu := Nat.unpair_left_le e
              simp [unary]; omega
        · simp at h
    | unaryRest =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases hp : parseUnary x with
          | none => simp
          | some p =>
              rcases p with ⟨e, rest⟩
              have hl := parseUnary_length hp
              simp only
              omega
        · simp at h
    | isUnary =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases parseUnary x <;> (simp; omega)
        · simp at h
    | isPair =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases unpairWord x <;> (simp; omega)
        · simp at h
    | unpairFst =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases hp : unpairWord x with
          | none => simp
          | some p =>
              rcases p with ⟨a, b⟩
              have hl := (unpairWord_length_le hp).1
              simp only
              omega
        · simp at h
    | unpairSnd =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          cases hp : unpairWord x with
          | none => simp
          | some p =>
              rcases p with ⟨a, b⟩
              have hl := (unpairWord_length_le hp).2
              simp only
              omega
        · simp at h
    | repZero c k =>
        simp only [evalProg] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp; omega
        · simp at h
    | comp f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hg : evalProg g x fuel' with
            | none => simp [hg] at h
            | some r1 =>
                rcases r1 with ⟨y, s1⟩
                simp only [hg] at h
                split at h
                · rename_i h1
                  cases hf : evalProg f y (fuel' - s1) with
                  | none => simp [hf] at h
                  | some r2 =>
                      rcases r2 with ⟨z, s2⟩
                      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hy := ih fuel' (by omega) g x y s1 hg
                      have hz := ih (fuel' - s1) (by omega) f y z s2 hf
                      omega
                · simp at h
    | pair f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        rw [pairWord_length]
                        omega
                      · simp at h
                · simp at h
    | append f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        rw [List.length_append]
                        omega
                      · simp at h
                · simp at h
    | branch c t f =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg c x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cv, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases hb : evalProg (if headBool cv then t else f) x (fuel' - sc) with
                  | none => simp [hb] at h
                  | some r2 =>
                      rcases r2 with ⟨z, sb⟩
                      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hz := ih (fuel' - sc) (by omega)
                        (if headBool cv then t else f) x z sb hb
                      omega
                · simp at h
    | leLen f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp; omega
                      · simp at h
                · simp at h
    | sim bk codeP targetP budgetP =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg codeP x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cw, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases ht : evalProg targetP x (fuel' - sc) with
                  | none => simp [ht] at h
                  | some r2 =>
                      rcases r2 with ⟨tw, st⟩
                      simp only [ht] at h
                      split at h
                      · rename_i h2
                        cases hb : evalProg budgetP x (fuel' - sc - st) with
                        | none => simp [hb] at h
                        | some r3 =>
                            rcases r3 with ⟨bw, sb⟩
                            simp only [hb] at h
                            split at h
                            · rename_i htot
                              set B := evalBudget bk x bw
                              set P := (unaryLen cw + 1) * (B + 1)
                              have hle : B + 1 ≤ P :=
                                Nat.le_mul_of_pos_left (B + 1) (Nat.succ_pos (unaryLen cw))
                              have hB_lt : B < fuel' + 1 := by omega
                              have htw := ih (fuel' - sc) (by omega) targetP x tw st ht
                              cases hsim : evalProg (decodeProg (unaryLen cw)) tw B with
                              | none =>
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  simp; omega
                              | some r4 =>
                                  rcases r4 with ⟨out4, s4⟩
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  have hout4 := ih B hB_lt
                                    (decodeProg (unaryLen cw)) tw out4 s4 hsim
                                  have hs4 := evalProg_steps_le hsim
                                  simp only [List.length_cons]
                                  omega
                            · simp at h
                      · simp at h
                · simp at h

/-! ### Clean Evaluation Lemmas for Compound Constructors -/

/-- Exact evaluation lemma for `WProg.comp`. -/
theorem evalProg_comp {f g : WProg} {x y z : Word} {s1 s2 fuel : Nat}
    (hg : evalProg g x s1 = some (y, s1))
    (hf : evalProg f y s2 = some (z, s2))
    (hfuel : 1 + s1 + s2 ≤ fuel) :
    evalProg (.comp f g) x fuel = some (z, 1 + s1 + s2) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hg' := evalProg_fuel_mono s1 g x y s1 fuel' hg (by omega)
      have hf' := evalProg_fuel_mono s2 f y z s2 (fuel' - s1) hf (by omega)
      simp [evalProg, hg', show s1 ≤ fuel' by omega, hf']

/-- Exact evaluation lemma for `WProg.pair`. -/
theorem evalProg_pair {f g : WProg} {x y1 y2 : Word} {s1 s2 fuel : Nat}
    (hf : evalProg f x s1 = some (y1, s1))
    (hg : evalProg g x s2 = some (y2, s2))
    (hfuel : 1 + s1 + s2 + (2 * y1.length + y2.length + 1) ≤ fuel) :
    evalProg (.pair f g) x fuel =
      some (pairWord y1 y2, 1 + s1 + s2 + (2 * y1.length + y2.length + 1)) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hf' := evalProg_fuel_mono s1 f x y1 s1 fuel' hf (by omega)
      have hg' := evalProg_fuel_mono s2 g x y2 s2 (fuel' - s1) hg (by omega)
      simp [evalProg, hf', show s1 ≤ fuel' by omega, hg', hfuel]

/-- Exact evaluation lemma for `WProg.append`. -/
theorem evalProg_append {f g : WProg} {x y1 y2 : Word} {s1 s2 fuel : Nat}
    (hf : evalProg f x s1 = some (y1, s1))
    (hg : evalProg g x s2 = some (y2, s2))
    (hfuel : 1 + s1 + s2 + (y1.length + y2.length) ≤ fuel) :
    evalProg (.append f g) x fuel =
      some (y1 ++ y2, 1 + s1 + s2 + (y1.length + y2.length)) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hf' := evalProg_fuel_mono s1 f x y1 s1 fuel' hf (by omega)
      have hg' := evalProg_fuel_mono s2 g x y2 s2 (fuel' - s1) hg (by omega)
      simp [evalProg, hf', show s1 ≤ fuel' by omega, hg', hfuel]

/-- Exact evaluation lemma for `WProg.branch` when the condition is `true`. -/
theorem evalProg_branch_true {c t f : WProg} {x cv out : Word} {sc sb fuel : Nat}
    (hc : evalProg c x sc = some (cv, sc))
    (hcv : headBool cv = true)
    (ht : evalProg t x sb = some (out, sb))
    (hfuel : 1 + sc + sb ≤ fuel) :
    evalProg (.branch c t f) x fuel = some (out, 1 + sc + sb) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hc' := evalProg_fuel_mono sc c x cv sc fuel' hc (by omega)
      have ht' := evalProg_fuel_mono sb t x out sb (fuel' - sc) ht (by omega)
      simp [evalProg, hc', show sc ≤ fuel' by omega, hcv, ht']

/-- Exact evaluation lemma for `WProg.branch` when the condition is `false`. -/
theorem evalProg_branch_false {c t f : WProg} {x cv out : Word} {sc sb fuel : Nat}
    (hc : evalProg c x sc = some (cv, sc))
    (hcv : headBool cv = false)
    (hf : evalProg f x sb = some (out, sb))
    (hfuel : 1 + sc + sb ≤ fuel) :
    evalProg (.branch c t f) x fuel = some (out, 1 + sc + sb) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hc' := evalProg_fuel_mono sc c x cv sc fuel' hc (by omega)
      have hf' := evalProg_fuel_mono sb f x out sb (fuel' - sc) hf (by omega)
      simp [evalProg, hc', show sc ≤ fuel' by omega, hcv, hf']

/-- Exact evaluation lemma for `WProg.leLen`. -/
theorem evalProg_leLen {f g : WProg} {x y1 y2 : Word} {s1 s2 fuel : Nat}
    (hf : evalProg f x s1 = some (y1, s1))
    (hg : evalProg g x s2 = some (y2, s2))
    (hfuel : 1 + s1 + s2 ≤ fuel) :
    evalProg (.leLen f g) x fuel = some ([decide (y1.length ≤ y2.length)], 1 + s1 + s2) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hf' := evalProg_fuel_mono s1 f x y1 s1 fuel' hf (by omega)
      have hg' := evalProg_fuel_mono s2 g x y2 s2 (fuel' - s1) hg (by omega)
      simp [evalProg, hf', show s1 ≤ fuel' by omega, hg', hfuel]

/-- Exact evaluation lemma for `WProg.sim`. -/
theorem evalProg_sim {bk : BudgetKind} {codeP targetP budgetP : WProg}
    {x cw tw bw : Word} {sc st sb fuel : Nat}
    (hc : evalProg codeP x sc = some (cw, sc))
    (ht : evalProg targetP x st = some (tw, st))
    (hb : evalProg budgetP x sb = some (bw, sb))
    (hfuel : 1 + sc + st + sb + ((unaryLen cw + 1) * (evalBudget bk x bw + 1) + 1) ≤ fuel) :
    evalProg (.sim bk codeP targetP budgetP) x fuel =
      match evalProg (decodeProg (unaryLen cw)) tw (evalBudget bk x bw) with
      | some (out, _) =>
          some (true :: out,
            1 + sc + st + sb + ((unaryLen cw + 1) * (evalBudget bk x bw + 1) + 1))
      | none =>
          some ([false],
            1 + sc + st + sb + ((unaryLen cw + 1) * (evalBudget bk x bw + 1) + 1)) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hc' := evalProg_fuel_mono sc codeP x cw sc fuel' hc (by omega)
      have ht' := evalProg_fuel_mono st targetP x tw st (fuel' - sc) ht (by omega)
      have hb' := evalProg_fuel_mono sb budgetP x bw sb (fuel' - sc - st) hb (by omega)
      simp [evalProg, hc', show sc ≤ fuel' by omega, ht', show sc + st ≤ fuel' by omega,
        hb', hfuel]

/-- Extract the exact-steps halting equality from an arbitrary halting `evalProg` call. -/
theorem evalProg_at_used {p : WProg} {x out : Word} {fuel used : Nat}
    (h : evalProg p x fuel = some (out, used)) :
    evalProg p x used = some (out, used) := by
  -- Use induction on `fuel` to show `evalProg` succeeds at its exact `used` step count.
  induction fuel using Nat.strongRecOn generalizing p x out used with
  | ind fuel ih =>
    cases p with
    | id | const _ | consBit _ | tail | headBit | notBit | eqConst _ | unaryTag | unaryTagLeft
      | unaryRest | isUnary | unpairFst | unpairSnd | isPair | repZero _ _ =>
        unfold evalProg at h ⊢
        dsimp only at h ⊢
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp
        · simp at h
    | comp f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hg : evalProg g x fuel' with
            | none => simp [hg] at h
            | some r1 =>
                rcases r1 with ⟨y, s1⟩
                simp only [hg] at h
                split at h
                · rename_i h1
                  cases hf : evalProg f y (fuel' - s1) with
                  | none => simp [hf] at h
                  | some r2 =>
                      rcases r2 with ⟨z, s2⟩
                      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact evalProg_comp
                        (ih fuel' (by omega) hg)
                        (ih (fuel' - s1) (by omega) hf) (by omega)
                · simp at h
    | pair f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact evalProg_pair
                          (ih fuel' (by omega) hf)
                          (ih (fuel' - s1) (by omega) hg) (by omega)
                      · simp at h
                · simp at h
    | append f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact evalProg_append
                          (ih fuel' (by omega) hf)
                          (ih (fuel' - s1) (by omega) hg) (by omega)
                      · simp at h
                · simp at h
    | branch c t f =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg c x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cv, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases hcv : headBool cv with
                  | true =>
                      simp only [hcv, ite_true] at h
                      cases ht : evalProg t x (fuel' - sc) with
                      | none => simp [ht] at h
                      | some r2 =>
                          rcases r2 with ⟨z, sb⟩
                          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact evalProg_branch_true (ih fuel' (by omega) hc) hcv
                            (ih (fuel' - sc) (by omega) ht) (by omega)
                  | false =>
                      simp only [hcv, Bool.false_eq_true, ite_false] at h
                      cases hf : evalProg f x (fuel' - sc) with
                      | none => simp [hf] at h
                      | some r2 =>
                          rcases r2 with ⟨z, sb⟩
                          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact evalProg_branch_false (ih fuel' (by omega) hc) hcv
                            (ih (fuel' - sc) (by omega) hf) (by omega)
                · simp at h
    | leLen f g =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hf : evalProg f x fuel' with
            | none => simp [hf] at h
            | some r1 =>
                rcases r1 with ⟨y1, s1⟩
                simp only [hf] at h
                split at h
                · rename_i h1
                  cases hg : evalProg g x (fuel' - s1) with
                  | none => simp [hg] at h
                  | some r2 =>
                      rcases r2 with ⟨y2, s2⟩
                      simp only [hg] at h
                      split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact evalProg_leLen
                          (ih fuel' (by omega) hf)
                          (ih (fuel' - s1) (by omega) hg) (by omega)
                      · simp at h
                · simp at h
    | sim bk codeP targetP budgetP =>
        cases fuel with
        | zero => simp [evalProg] at h
        | succ fuel' =>
            simp only [evalProg] at h
            cases hc : evalProg codeP x fuel' with
            | none => simp [hc] at h
            | some r1 =>
                rcases r1 with ⟨cw, sc⟩
                simp only [hc] at h
                split at h
                · rename_i h1
                  cases ht : evalProg targetP x (fuel' - sc) with
                  | none => simp [ht] at h
                  | some r2 =>
                      rcases r2 with ⟨tw, st⟩
                      simp only [ht] at h
                      split at h
                      · rename_i h2
                        cases hb : evalProg budgetP x (fuel' - sc - st) with
                        | none => simp [hb] at h
                        | some r3 =>
                            rcases r3 with ⟨bw, sb⟩
                            simp only [hb] at h
                            split at h
                            · rename_i htot
                              have hsim_eval := evalProg_sim
                                (bk := bk)
                                (ih fuel' (by omega) hc)
                                (ih (fuel' - sc) (by omega) ht)
                                (ih (fuel' - sc - st) (by omega) hb) (Nat.le_refl _)
                              cases hsim : evalProg (decodeProg (unaryLen cw)) tw
                                (evalBudget bk x bw) with
                              | none =>
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  simpa [hsim] using hsim_eval
                              | some r4 =>
                                  rcases r4 with ⟨out4, s4⟩
                                  simp only [hsim, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  simpa [hsim] using hsim_eval
                            · simp at h
                      · simp at h
                · simp at h

/-! ### Helper Arithmetic Inequalities for Polynomial and Exponential Bounds -/

/-- `(n + 1) ^ a ≤ (n + 1) ^ b` when `a ≤ b`. -/
theorem succ_pow_le_succ_pow (n : Nat) {a b : Nat} (h : a ≤ b) :
    (n + 1) ^ a ≤ (n + 1) ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos n) h

/-- Polynomial composition bound: if `m ≤ C * (n + 1) ^ k`, then
`c * (m + 1) ^ d ≤ c * (C + 1) ^ d * (n + 1) ^ (k * d)`. -/
theorem poly_comp_bound {m n c d C k : Nat} (hm : m ≤ C * (n + 1) ^ k) :
    c * (m + 1) ^ d ≤ c * (C + 1) ^ d * (n + 1) ^ (k * d) := by
  have h1 : m + 1 ≤ (C + 1) * (n + 1) ^ k := by
    have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    calc m + 1 ≤ C * (n + 1) ^ k + 1 := Nat.add_le_add_right hm 1
      _ ≤ C * (n + 1) ^ k + 1 * (n + 1) ^ k := by omega
      _ = (C + 1) * (n + 1) ^ k := by ring
  have h2 : (m + 1) ^ d ≤ ((C + 1) * (n + 1) ^ k) ^ d := Nat.pow_le_pow_left h1 d
  have h3 : ((C + 1) * (n + 1) ^ k) ^ d = (C + 1) ^ d * (n + 1) ^ (k * d) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  calc c * (m + 1) ^ d ≤ c * ((C + 1) ^ d * (n + 1) ^ (k * d)) :=
        Nat.mul_le_mul_left c (h3 ▸ h2)
    _ = c * (C + 1) ^ d * (n + 1) ^ (k * d) := by ring

/-- Every linear term `n + 1` is bounded by `2 ^ n`. -/
theorem succ_le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := succ_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.pow_succ]
      omega

/-- Every constant `c` satisfies `c ≤ 2 ^ c`. -/
theorem le_two_pow (c : Nat) : c ≤ 2 ^ c :=
  Nat.le_trans (Nat.le_succ c) (succ_le_two_pow c)

/-! ## Section 4: Concrete Complexity Classes (`PolyTransducer`, `InP`, `InNP`, `InE`, `InEXP`) -/

/-- A concrete clocked polynomial-time word transducer: a `WProg` together with explicit
polynomial step bound `c * (x.length + 1) ^ k` and totality certificate. -/
structure PolyTransducer where
  -- Underlying `WProg` syntax tree.
  prog : WProg
  -- Leading polynomial time constant.
  c : Nat
  -- Polynomial time exponent.
  k : Nat
  -- Output function computed by `prog`.
  fn : Word → Word
  -- Explicit step-counted halting certificate on every input word.
  halts : ∀ x : Word, ∃ used, evalProg prog x (c * (x.length + 1) ^ k) = some (fn x, used)

/-- Every `PolyTransducer` automatically obeys an explicit polynomial output-length bound. -/
theorem PolyTransducer.len_le (T : PolyTransducer) (x : Word) :
    (T.fn x).length ≤ (T.c + 1) * (x.length + 1) ^ (T.k + 1) := by
  rcases T.halts x with ⟨used, h⟩
  have hlen := evalProg_len_le _ _ _ _ _ h
  have hused := evalProg_steps_le h
  have h1 : x.length ≤ (x.length + 1) ^ (T.k + 1) := by
    have hpow : x.length + 1 ≤ (x.length + 1) ^ (T.k + 1) := by
      simpa using succ_pow_le_succ_pow x.length (show 1 ≤ T.k + 1 by omega)
    exact Nat.le_trans (Nat.le_succ x.length) hpow
  have h2 : T.c * (x.length + 1) ^ T.k ≤ T.c * (x.length + 1) ^ (T.k + 1) :=
    Nat.mul_le_mul_left T.c (succ_pow_le_succ_pow x.length (Nat.le_succ T.k))
  calc (T.fn x).length ≤ x.length + used := hlen
    _ ≤ x.length + T.c * (x.length + 1) ^ T.k := Nat.add_le_add_left hused _
    _ ≤ (x.length + 1) ^ (T.k + 1) + T.c * (x.length + 1) ^ (T.k + 1) :=
        Nat.add_le_add h1 h2
    _ = (T.c + 1) * (x.length + 1) ^ (T.k + 1) := by ring

/-- A function `f : Word → Word` is polynomial-time computable (`PolyFn`) iff realized by a
concrete `PolyTransducer`. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ T : PolyTransducer, T.fn = f

/-- Helper to package a `WProg` with an explicit step bound into a `PolyTransducer`. -/
def mkPolyTransducer (prog : WProg) (c k : Nat) (fn : Word → Word)
    (halts : ∀ x, ∃ used, evalProg prog x (c * (x.length + 1) ^ k) = some (fn x, used)) :
    PolyTransducer :=
  ⟨prog, c, k, fn, halts⟩

/-- Identity `PolyTransducer`. -/
def PolyTransducer.id : PolyTransducer where
  prog := .id
  c := 1
  k := 0
  fn := fun x => x
  halts := fun x => ⟨1, by simp [evalProg]⟩

/-- Constant-word `PolyTransducer`. -/
def PolyTransducer.const (w : Word) : PolyTransducer where
  prog := .const w
  c := w.length + 1
  k := 0
  fn := fun _ => w
  halts := fun x => ⟨w.length + 1, by simp [evalProg]⟩

/-- Bit-prepending `PolyTransducer`. -/
def PolyTransducer.consBit (b : Bool) : PolyTransducer where
  prog := .consBit b
  c := 1
  k := 0
  fn := fun x => b :: x
  halts := fun x => ⟨1, by simp [evalProg]⟩

/-- Tail `PolyTransducer`. -/
def PolyTransducer.tail : PolyTransducer where
  prog := .tail
  c := 1
  k := 0
  fn := List.tail
  halts := fun x => ⟨1, by simp [evalProg]⟩

/-- Leading-bit `PolyTransducer`. -/
def PolyTransducer.headBit : PolyTransducer where
  prog := .headBit
  c := 1
  k := 0
  fn := fun x => match x with | b :: _ => [b] | [] => []
  halts := fun x => ⟨1, by unfold evalProg; simp⟩

/-- Taking `headBool` after `PolyTransducer.headBit` equals `headBool`. -/
@[simp] theorem headBool_headBit_fn (w : Word) :
    headBool (PolyTransducer.headBit.fn w) = headBool w := by
  cases w <;> rfl

/-- Boolean negation `PolyTransducer`. -/
def PolyTransducer.notBit : PolyTransducer where
  prog := .notBit
  c := 1
  k := 0
  fn := fun x => [!headBool x]
  halts := fun x => ⟨1, by simp [evalProg]⟩

/-- Polynomial zero-padding `PolyTransducer` emitting `c * (x.length + 1) ^ k` `false` bits. -/
def PolyTransducer.repZero (c k : Nat) : PolyTransducer where
  prog := .repZero c k
  c := c + 1
  k := k
  fn := fun x => List.replicate (c * (x.length + 1) ^ k) false
  halts := fun x => by
    refine ⟨c * (x.length + 1) ^ k + 1, ?_⟩
    have hpow : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k (x.length + 1) (Nat.succ_pos _)
    have hle : c * (x.length + 1) ^ k + 1 ≤ (c + 1) * (x.length + 1) ^ k := by
      have : (c + 1) * (x.length + 1) ^ k = c * (x.length + 1) ^ k + (x.length + 1) ^ k := by ring
      omega
    simp [evalProg, hle]

/-- Sequential composition of two concrete `PolyTransducer`s. -/
def PolyTransducer.comp (T1 T2 : PolyTransducer) : PolyTransducer where
  prog := .comp T1.prog T2.prog
  c := 1 + T2.c + T1.c * (T2.c + 2) ^ T1.k
  k := max T2.k ((T2.k + 1) * T1.k)
  fn := fun x => T1.fn (T2.fn x)
  halts := fun x => by
    rcases T2.halts x with ⟨s2, h2⟩
    rcases T1.halts (T2.fn x) with ⟨s1, h1⟩
    have hs2 := evalProg_steps_le h2
    have hs1 := evalProg_steps_le h1
    have hlen2 := T2.len_le x
    have hbound1 : T1.c * ((T2.fn x).length + 1) ^ T1.k ≤
        T1.c * (T2.c + 2) ^ T1.k * (x.length + 1) ^ ((T2.k + 1) * T1.k) :=
      poly_comp_bound hlen2
    set M := max T2.k ((T2.k + 1) * T1.k)
    have hpow0 : 1 ≤ (x.length + 1) ^ M := Nat.one_le_pow M (x.length + 1) (Nat.succ_pos _)
    have hpow2 : (x.length + 1) ^ T2.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_left _ _)
    have hpow1 : (x.length + 1) ^ ((T2.k + 1) * T1.k) ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_right _ _)
    have htot : 1 + s2 + s1 ≤ (1 + T2.c + T1.c * (T2.c + 2) ^ T1.k) * (x.length + 1) ^ M := by
      have ha : s2 ≤ T2.c * (x.length + 1) ^ M :=
        Nat.le_trans hs2 (Nat.mul_le_mul_left T2.c hpow2)
      have hb : s1 ≤ T1.c * (T2.c + 2) ^ T1.k * (x.length + 1) ^ M :=
        Nat.le_trans hs1 (Nat.le_trans hbound1 (Nat.mul_le_mul_left _ hpow1))
      have hexp : (1 + T2.c + T1.c * (T2.c + 2) ^ T1.k) * (x.length + 1) ^ M =
          (x.length + 1) ^ M + T2.c * (x.length + 1) ^ M +
            T1.c * (T2.c + 2) ^ T1.k * (x.length + 1) ^ M := by ring
      omega
    exact ⟨1 + s2 + s1,
      evalProg_comp (evalProg_at_used h2) (evalProg_at_used h1) htot⟩

/-- Concatenation of two concrete `PolyTransducer`s (`x ↦ T1.fn x ++ T2.fn x`). -/
def PolyTransducer.append (T1 T2 : PolyTransducer) : PolyTransducer where
  prog := .append T1.prog T2.prog
  c := 1 + T1.c + T2.c + (T1.c + 1) + (T2.c + 1)
  k := max (T1.k + 1) (T2.k + 1)
  fn := fun x => T1.fn x ++ T2.fn x
  halts := fun x => by
    rcases T1.halts x with ⟨s1, h1⟩
    rcases T2.halts x with ⟨s2, h2⟩
    have hs1 := evalProg_steps_le h1
    have hs2 := evalProg_steps_le h2
    have hl1 := T1.len_le x
    have hl2 := T2.len_le x
    set M := max (T1.k + 1) (T2.k + 1)
    have hpow0 : 1 ≤ (x.length + 1) ^ M := Nat.one_le_pow M (x.length + 1) (Nat.succ_pos _)
    have hp1 : (x.length + 1) ^ T1.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    have hp2 : (x.length + 1) ^ T2.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    have hp1' : (x.length + 1) ^ (T1.k + 1) ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_left _ _)
    have hp2' : (x.length + 1) ^ (T2.k + 1) ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_right _ _)
    have htot : 1 + s1 + s2 + ((T1.fn x).length + (T2.fn x).length) ≤
        (1 + T1.c + T2.c + (T1.c + 1) + (T2.c + 1)) * (x.length + 1) ^ M := by
      have ha : s1 ≤ T1.c * (x.length + 1) ^ M :=
        Nat.le_trans hs1 (Nat.mul_le_mul_left _ hp1)
      have hb : s2 ≤ T2.c * (x.length + 1) ^ M :=
        Nat.le_trans hs2 (Nat.mul_le_mul_left _ hp2)
      have hc : (T1.fn x).length ≤ (T1.c + 1) * (x.length + 1) ^ M :=
        Nat.le_trans hl1 (Nat.mul_le_mul_left _ hp1')
      have hd : (T2.fn x).length ≤ (T2.c + 1) * (x.length + 1) ^ M :=
        Nat.le_trans hl2 (Nat.mul_le_mul_left _ hp2')
      have hexp : (1 + T1.c + T2.c + (T1.c + 1) + (T2.c + 1)) * (x.length + 1) ^ M =
          (x.length + 1) ^ M + T1.c * (x.length + 1) ^ M + T2.c * (x.length + 1) ^ M +
            (T1.c + 1) * (x.length + 1) ^ M + (T2.c + 1) * (x.length + 1) ^ M := by ring
      omega
    exact ⟨1 + s1 + s2 + ((T1.fn x).length + (T2.fn x).length),
      evalProg_append (evalProg_at_used h1) (evalProg_at_used h2) htot⟩

/-- Self-delimiting pairing of two concrete `PolyTransducer`s (`x ↦ pairWord (T1.fn x) (T2.fn x)`). -/
def PolyTransducer.pair (T1 T2 : PolyTransducer) : PolyTransducer where
  prog := .pair T1.prog T2.prog
  c := 2 + T1.c + T2.c + 2 * (T1.c + 1) + (T2.c + 1)
  k := max (T1.k + 1) (T2.k + 1)
  fn := fun x => pairWord (T1.fn x) (T2.fn x)
  halts := fun x => by
    rcases T1.halts x with ⟨s1, h1⟩
    rcases T2.halts x with ⟨s2, h2⟩
    have hs1 := evalProg_steps_le h1
    have hs2 := evalProg_steps_le h2
    have hl1 := T1.len_le x
    have hl2 := T2.len_le x
    set M := max (T1.k + 1) (T2.k + 1)
    have hpow0 : 1 ≤ (x.length + 1) ^ M := Nat.one_le_pow M (x.length + 1) (Nat.succ_pos _)
    have hp1 : (x.length + 1) ^ T1.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    have hp2 : (x.length + 1) ^ T2.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    have hp1' : (x.length + 1) ^ (T1.k + 1) ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_left _ _)
    have hp2' : (x.length + 1) ^ (T2.k + 1) ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_right _ _)
    have htot : 1 + s1 + s2 + (2 * (T1.fn x).length + (T2.fn x).length + 1) ≤
        (2 + T1.c + T2.c + 2 * (T1.c + 1) + (T2.c + 1)) * (x.length + 1) ^ M := by
      have ha : s1 ≤ T1.c * (x.length + 1) ^ M :=
        Nat.le_trans hs1 (Nat.mul_le_mul_left _ hp1)
      have hb : s2 ≤ T2.c * (x.length + 1) ^ M :=
        Nat.le_trans hs2 (Nat.mul_le_mul_left _ hp2)
      have hc : (T1.fn x).length ≤ (T1.c + 1) * (x.length + 1) ^ M :=
        Nat.le_trans hl1 (Nat.mul_le_mul_left _ hp1')
      have hd : (T2.fn x).length ≤ (T2.c + 1) * (x.length + 1) ^ M :=
        Nat.le_trans hl2 (Nat.mul_le_mul_left _ hp2')
      have hexp : (2 + T1.c + T2.c + 2 * (T1.c + 1) + (T2.c + 1)) * (x.length + 1) ^ M =
          2 * (x.length + 1) ^ M + T1.c * (x.length + 1) ^ M + T2.c * (x.length + 1) ^ M +
            2 * ((T1.c + 1) * (x.length + 1) ^ M) + (T2.c + 1) * (x.length + 1) ^ M := by ring
      omega
    exact ⟨1 + s1 + s2 + (2 * (T1.fn x).length + (T2.fn x).length + 1),
      evalProg_pair (evalProg_at_used h1) (evalProg_at_used h2) htot⟩

/-- Conditional branch combining three concrete `PolyTransducer`s. -/
def PolyTransducer.branch (Tc Tt Tf : PolyTransducer) : PolyTransducer where
  prog := .branch Tc.prog Tt.prog Tf.prog
  c := 1 + Tc.c + max Tt.c Tf.c
  k := max Tc.k (max Tt.k Tf.k)
  fn := fun x => if headBool (Tc.fn x) then Tt.fn x else Tf.fn x
  halts := fun x => by
    rcases Tc.halts x with ⟨sc, hc⟩
    have hsc := evalProg_steps_le hc
    set M := max Tc.k (max Tt.k Tf.k)
    have hpow0 : 1 ≤ (x.length + 1) ^ M := Nat.one_le_pow M (x.length + 1) (Nat.succ_pos _)
    have hpc : (x.length + 1) ^ Tc.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (Nat.le_max_left _ _)
    have hpt : (x.length + 1) ^ Tt.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    have hpf : (x.length + 1) ^ Tf.k ≤ (x.length + 1) ^ M :=
      succ_pow_le_succ_pow x.length (by omega)
    cases hcv : headBool (Tc.fn x) with
    | true =>
        rcases Tt.halts x with ⟨st, ht⟩
        have hst := evalProg_steps_le ht
        have htot : 1 + sc + st ≤ (1 + Tc.c + max Tt.c Tf.c) * (x.length + 1) ^ M := by
          have ha : sc ≤ Tc.c * (x.length + 1) ^ M :=
            Nat.le_trans hsc (Nat.mul_le_mul_left _ hpc)
          have hb : st ≤ max Tt.c Tf.c * (x.length + 1) ^ M :=
            Nat.le_trans hst (Nat.le_trans (Nat.mul_le_mul_left _ hpt)
              (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
          have hexp : (1 + Tc.c + max Tt.c Tf.c) * (x.length + 1) ^ M =
              (x.length + 1) ^ M + Tc.c * (x.length + 1) ^ M +
                max Tt.c Tf.c * (x.length + 1) ^ M := by ring
          omega
        refine ⟨1 + sc + st, ?_⟩
        simpa [hcv] using evalProg_branch_true (evalProg_at_used hc) hcv (evalProg_at_used ht) htot
    | false =>
        rcases Tf.halts x with ⟨sf, hf⟩
        have hsf := evalProg_steps_le hf
        have htot : 1 + sc + sf ≤ (1 + Tc.c + max Tt.c Tf.c) * (x.length + 1) ^ M := by
          have ha : sc ≤ Tc.c * (x.length + 1) ^ M :=
            Nat.le_trans hsc (Nat.mul_le_mul_left _ hpc)
          have hb : sf ≤ max Tt.c Tf.c * (x.length + 1) ^ M :=
            Nat.le_trans hsf (Nat.le_trans (Nat.mul_le_mul_left _ hpf)
              (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
          have hexp : (1 + Tc.c + max Tt.c Tf.c) * (x.length + 1) ^ M =
              (x.length + 1) ^ M + Tc.c * (x.length + 1) ^ M +
                max Tt.c Tf.c * (x.length + 1) ^ M := by ring
          omega
        refine ⟨1 + sc + sf, ?_⟩
        simpa [hcv] using evalProg_branch_false (evalProg_at_used hc) hcv (evalProg_at_used hf) htot

/-- Prepending a fixed unary tag `unary e` is a concrete linear-time `PolyTransducer`. -/
def PolyTransducer.prependUnary (e : Nat) : PolyTransducer :=
  PolyTransducer.append (PolyTransducer.const (unary e)) PolyTransducer.id

/-- Stripping the 2-bit mode header (`queryOfWord`) is a concrete `PolyTransducer`. -/
def PolyTransducer.drop2 : PolyTransducer :=
  PolyTransducer.comp PolyTransducer.tail PolyTransducer.tail

/-- `PolyTransducer.drop2` computes `queryOfWord`. -/
@[simp] theorem PolyTransducer.drop2_fn (x : Word) :
    PolyTransducer.drop2.fn x = queryOfWord x := rfl

/-- Deterministic polynomial time (`P`): decided by a concrete `WProg` within `c * (n + 1) ^ k`
steps (outputting `[L x]`). -/
def InP (L : Lang) : Prop :=
  ∃ (p : WProg) (c k : Nat),
    ∀ x : Word, ∃ used, evalProg p x (c * (x.length + 1) ^ k) = some ([L x], used)

/-- Nondeterministic polynomial time (`NP`): verified by a concrete `WProg` on `pairWord x v`
with witness `v.length ≤ cw * (x.length + 1) ^ kw` within `ct * (x.length + 1) ^ kt` steps. -/
def InNP (L : Lang) : Prop :=
  ∃ (p : WProg) (cw kw ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ v : Word, v.length ≤ cw * (x.length + 1) ^ kw ∧
        ∃ used, evalProg p (pairWord x v) (ct * (x.length + 1) ^ kt) = some ([true], used)

/-- Linear-exponent deterministic exponential time (`E = DTIME(2^{O(n)})`): decided by a concrete
`WProg` within `2 ^ (d * (x.length + 1))` steps. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WProg) (d : Nat),
    ∀ x : Word, ∃ used, evalProg p x (2 ^ (d * (x.length + 1))) = some ([L x], used)

/-- Polynomial-exponent deterministic exponential time (`EXP = DTIME(2^{poly(n)})`): decided by a
concrete `WProg` within `2 ^ (c * (x.length + 1) ^ k)` steps. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WProg) (c k : Nat),
    ∀ x : Word, ∃ used, evalProg p x (2 ^ (c * (x.length + 1) ^ k)) = some ([L x], used)

/-- Constant languages (`fun _ => b`) belong to `InP`. -/
theorem constLang_inP (b : Bool) : InP (fun _ => b) :=
  ⟨.const [b], 2, 0, fun _ => ⟨2, by simp [evalProg]⟩⟩

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨.comp .notBit p, c + 2, k, fun x => ?_⟩
  rcases hp x with ⟨used, hu⟩
  have hle := evalProg_steps_le hu
  have h1 : evalProg .notBit [L x] 1 = some ([!L x], 1) := by
    simp [evalProg, headBool]
  have hpow : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k (x.length + 1) (Nat.succ_pos _)
  have htot : 1 + used + 1 ≤ (c + 2) * (x.length + 1) ^ k := by
    have : (c + 2) * (x.length + 1) ^ k = c * (x.length + 1) ^ k + 2 * (x.length + 1) ^ k := by ring
    omega
  exact ⟨1 + used + 1, evalProg_comp (evalProg_at_used hu) h1 htot⟩

/-- `InE` is closed under complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (complLang L) := by
  rcases hL with ⟨p, d, hp⟩
  refine ⟨.comp .notBit p, d + 2, fun x => ?_⟩
  rcases hp x with ⟨used, hu⟩
  have hle := evalProg_steps_le hu
  have h1 : evalProg .notBit [L x] 1 = some ([!L x], 1) := by
    simp [evalProg, headBool]
  have hpow_le : 2 ^ (d * (x.length + 1)) + 2 ≤ 2 ^ ((d + 2) * (x.length + 1)) := by
    have hmul : (d + 2) * (x.length + 1) = d * (x.length + 1) + 2 * (x.length + 1) := by ring
    rw [hmul, Nat.pow_add]
    have h4 : 4 ≤ 2 ^ (2 * (x.length + 1)) := by
      have hge : 2 ≤ 2 * (x.length + 1) := by omega
      exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hge)
    have hpos : 1 ≤ 2 ^ (d * (x.length + 1)) := Nat.one_le_pow _ 2 (by decide)
    nlinarith
  exact ⟨1 + used + 1, evalProg_comp (evalProg_at_used hu) h1 (by omega)⟩

/-- `InEXP` is closed under complement. -/
theorem inEXP_compl {L : Lang} (hL : InEXP L) : InEXP (complLang L) := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨.comp .notBit p, c + 2, k, fun x => ?_⟩
  rcases hp x with ⟨used, hu⟩
  have hle := evalProg_steps_le hu
  have h1 : evalProg .notBit [L x] 1 = some ([!L x], 1) := by
    simp [evalProg, headBool]
  have hpow_le : 2 ^ (c * (x.length + 1) ^ k) + 2 ≤ 2 ^ ((c + 2) * (x.length + 1) ^ k) := by
    have hmul : (c + 2) * (x.length + 1) ^ k =
        c * (x.length + 1) ^ k + 2 * (x.length + 1) ^ k := by ring
    rw [hmul, Nat.pow_add]
    have hge : 2 ≤ 2 * (x.length + 1) ^ k := by
      have := Nat.one_le_pow k (x.length + 1) (Nat.succ_pos _)
      omega
    have h4 : 4 ≤ 2 ^ (2 * (x.length + 1) ^ k) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hge)
    have hpos : 1 ≤ 2 ^ (c * (x.length + 1) ^ k) := Nat.one_le_pow _ 2 (by decide)
    nlinarith
  exact ⟨1 + used + 1, evalProg_comp (evalProg_at_used hu) h1 (by omega)⟩

/-- Every polynomial-time language belongs to `InE`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨p, c + k, fun x => ?_⟩
  rcases hp x with ⟨used, hu⟩
  have hbound : c * (x.length + 1) ^ k ≤ 2 ^ ((c + k) * (x.length + 1)) := by
    have hc : c ≤ 2 ^ (c * (x.length + 1)) :=
      Nat.le_trans (le_two_pow c) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have hk : (x.length + 1) ^ k ≤ 2 ^ (k * (x.length + 1)) := by
      have hbase : x.length + 1 ≤ 2 ^ (x.length + 1) :=
        Nat.le_trans (succ_le_two_pow x.length) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      calc (x.length + 1) ^ k ≤ (2 ^ (x.length + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ ((x.length + 1) * k) := (Nat.pow_mul 2 (x.length + 1) k).symm
        _ = 2 ^ (k * (x.length + 1)) := by rw [Nat.mul_comm]
    calc c * (x.length + 1) ^ k ≤ 2 ^ (c * (x.length + 1)) * 2 ^ (k * (x.length + 1)) :=
          Nat.mul_le_mul hc hk
      _ = 2 ^ (c * (x.length + 1) + k * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((c + k) * (x.length + 1)) := by ring_nf
  exact ⟨used, evalProg_fuel_mono _ p x [L x] used _ hu hbound⟩

/-- Every linear-exponent exponential-time language belongs to `InEXP`. -/
theorem inE_subset_inEXP {L : Lang} (hL : InE L) : InEXP L := by
  rcases hL with ⟨p, d, hp⟩
  exact ⟨p, d, 1, fun x => by simpa using hp x⟩

/-- Every polynomial-time language belongs to `InNP` (ignoring the witness). -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨.comp p .unpairFst, 0, 0, c + 3, k + 1, fun x => ?_⟩
  constructor
  · intro hLx
    refine ⟨[], by simp, ?_⟩
    rcases hp x with ⟨used, hu⟩
    have hused := evalProg_steps_le hu
    have h1 : evalProg .unpairFst (pairWord x []) ((pairWord x []).length + 1) =
        some (x, (pairWord x []).length + 1) := by
      simp [evalProg]
    have hplen : (pairWord x []).length = 2 * x.length + 1 := by simp [pairWord_length]
    have hpow : 1 ≤ (x.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpowk : (x.length + 1) ^ k ≤ (x.length + 1) ^ (k + 1) :=
      succ_pow_le_succ_pow x.length (Nat.le_succ k)
    have hlin : x.length + 1 ≤ (x.length + 1) ^ (k + 1) := by
      simpa using succ_pow_le_succ_pow x.length (show 1 ≤ k + 1 by omega)
    have htot : 1 + ((pairWord x []).length + 1) + used ≤ (c + 3) * (x.length + 1) ^ (k + 1) := by
      have ha : used ≤ c * (x.length + 1) ^ (k + 1) :=
        Nat.le_trans hused (Nat.mul_le_mul_left c hpowk)
      have hexp : (c + 3) * (x.length + 1) ^ (k + 1) =
          c * (x.length + 1) ^ (k + 1) + 3 * (x.length + 1) ^ (k + 1) := by ring
      omega
    refine ⟨1 + ((pairWord x []).length + 1) + used, ?_⟩
    have hev := evalProg_comp h1 (evalProg_at_used hu) htot
    simpa [hLx] using hev
  · rintro ⟨v, hv, used, hev⟩
    have hv' : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
    subst hv'
    rcases hp x with ⟨used2, hu⟩
    have h1 : evalProg .unpairFst (pairWord x []) ((pairWord x []).length + 1) =
        some (x, (pairWord x []).length + 1) := by
      simp [evalProg]
    have hev2 := evalProg_comp h1 (evalProg_at_used hu) (Nat.le_refl _)
    have heq := (evalProg_unique hev hev2).1
    simp only [List.cons.injEq, and_true] at heq
    exact heq.symm

/-- Concrete `WProg` lookup table deciding membership in a fixed finite word list `ws`. -/
def memListProg : List Word → WProg
  | [] => .const [false]
  | w :: ws => .branch (.eqConst w) (.const [true]) (memListProg ws)

/-- Sum of `w.length + 5` across a finite list of words, bounding `memListProg`. -/
def listCost : List Word → Nat
  | [] => 2
  | w :: ws => w.length + 5 + listCost ws

/-- `memListProg ws` decides `fun x => decide (x ∈ ws)` in linear time in `x.length`. -/
theorem evalProg_memListProg (ws : List Word) (x : Word) :
    ∃ used, evalProg (memListProg ws) x ((ws.length + 1) * (x.length + 1) + listCost ws) =
      some ([decide (x ∈ ws)], used) := by
  induction ws with
  | nil =>
      refine ⟨2, ?_⟩
      simp [memListProg, evalProg, listCost]
  | cons w rest ih =>
      rcases ih with ⟨sr, hr⟩
      have hsr := evalProg_steps_le hr
      have heq : evalProg (.eqConst w) x (x.length + w.length + 1) =
          some ([decide (x = w)], x.length + w.length + 1) := by
        simp [evalProg]
      have htot_base : 1 + (x.length + w.length + 1) +
          max 2 ((rest.length + 1) * (x.length + 1) + listCost rest) ≤
          ((w :: rest).length + 1) * (x.length + 1) + listCost (w :: rest) := by
        simp only [List.length_cons, listCost]
        have : (rest.length + 1 + 1) * (x.length + 1) =
            (rest.length + 1) * (x.length + 1) + (x.length + 1) := by ring
        omega
      by_cases hxw : x = w
      · have hcv : headBool [decide (x = w)] = true := by simp [headBool, hxw]
        have ht : evalProg (.const [true]) x 2 = some ([true], 2) := by simp [evalProg]
        have hfuel1 : 1 + (x.length + w.length + 1) + 2 ≤
            ((w :: rest).length + 1) * (x.length + 1) + listCost (w :: rest) := by
          have := le_max_left 2 ((rest.length + 1) * (x.length + 1) + listCost rest)
          omega
        refine ⟨1 + (x.length + w.length + 1) + 2, ?_⟩
        have hev := evalProg_branch_true (f := memListProg rest) heq hcv ht hfuel1
        simpa [memListProg, hxw] using hev
      · have hcv : headBool [decide (x = w)] = false := by simp [headBool, hxw]
        have hfuel2 : 1 + (x.length + w.length + 1) + sr ≤
            ((w :: rest).length + 1) * (x.length + 1) + listCost (w :: rest) := by
          have := le_max_right 2 ((rest.length + 1) * (x.length + 1) + listCost rest)
          omega
        refine ⟨1 + (x.length + w.length + 1) + sr, ?_⟩
        have hev := evalProg_branch_false (t := .const [true]) heq hcv (evalProg_at_used hr) hfuel2
        simpa [memListProg, hxw] using hev

/-- Every language with a finite support list belongs to `InP`. -/
theorem finite_lang_inP (ws : List Word) : InP (fun x => decide (x ∈ ws)) := by
  refine ⟨memListProg ws, ws.length + 1 + listCost ws, 1, fun x => ?_⟩
  rcases evalProg_memListProg ws x with ⟨used, hu⟩
  have hle : (ws.length + 1) * (x.length + 1) + listCost ws ≤
      (ws.length + 1 + listCost ws) * (x.length + 1) ^ 1 := by
    have : (ws.length + 1 + listCost ws) * (x.length + 1) ^ 1 =
        (ws.length + 1) * (x.length + 1) + listCost ws * (x.length + 1) := by ring
    nlinarith
  exact ⟨used, evalProg_fuel_mono _ _ _ _ _ _ hu hle⟩

/-- Pullback of an `InP` language along any `PolyTransducer` remains in `InP`. -/
theorem inP_comp_polyTransducer {L : Lang} (hL : InP L) (T : PolyTransducer) :
    InP (fun x => L (T.fn x)) := by
  rcases hL with ⟨p, c, k, hp⟩
  let TL : PolyTransducer := ⟨p, c, k, fun y => [L y], hp⟩
  let Tcomp := PolyTransducer.comp TL T
  exact ⟨Tcomp.prog, Tcomp.c, Tcomp.k, Tcomp.halts⟩

/-! ## Section 5: Concrete Reducibilities (`RedM`, `Red1TT`, `Red1TTDeg`, `Red2TT`) -/

/-- Concrete polynomial-time many-one reduction `A ≤_m^p B`. -/
def RedM (A B : Lang) : Prop :=
  ∃ T : PolyTransducer, ∀ x : Word, A x = B (T.fn x)

/-- Concrete polynomial-time 1-truth-table reduction `A ≤_{1-tt}^p B`.
A single clocked polynomial-time transducer `T` outputs `encodeModeBits (mode x) ++ q x`
(equivalently, `modeOfWord (T.fn x)` and `queryOfWord (T.fn x)`). -/
def Red1TT (A B : Lang) : Prop :=
  ∃ T : PolyTransducer, ∀ x : Word,
    A x = evalMode (modeOfWord (T.fn x)) (B (queryOfWord (T.fn x)))

/-- Fixed-degree polynomial-time 1-truth-table reduction `A ≤_{1-tt}^{O(n^d)} B`: the transducer
runs in `≤ c * (n + 1) ^ d` steps. -/
def Red1TTDeg (d : Nat) (A B : Lang) : Prop :=
  ∃ T : PolyTransducer, T.k ≤ d ∧ ∀ x : Word,
    A x = evalMode (modeOfWord (T.fn x)) (B (queryOfWord (T.fn x)))

/-- Concrete polynomial-time 2-truth-table reduction `A ≤_{2-tt}^p B`.
A clocked polynomial-time transducer `T` outputs a 4-bit `TwoTTTable` header followed by a
self-delimiting pair `pairWord q₁ q₂` of two non-adaptive queries. -/
def Red2TT (A B : Lang) : Prop :=
  ∃ T : PolyTransducer, ∀ x : Word,
    ∃ q₁ q₂ : Word,
      drop4 (T.fn x) = pairWord q₁ q₂ ∧
      A x = evalTwoTT (twoTTOfWord (T.fn x)) (B q₁) (B q₂)

/-- Exact equivalence between the compact header form of `Red1TT` and the classical pair form
`(q, evalTable)` with `q : Word → Word` and `evalTable : Word → Bool → Bool` computed in
polynomial time. -/
theorem red1TT_iff_pair_form (A B : Lang) :
    Red1TT A B ↔
      ∃ (Tq Te0 Te1 : PolyTransducer),
        let evalTable : Word → Bool → Bool :=
          fun x b => if b then headBool (Te1.fn x) else headBool (Te0.fn x)
        ∀ x : Word, A x = evalTable x (B (Tq.fn x)) := by
  constructor
  · rintro ⟨T, hT⟩
    let Tq := PolyTransducer.comp PolyTransducer.drop2 T
    let Tb0 := PolyTransducer.comp PolyTransducer.headBit T
    let Tb1 := PolyTransducer.comp PolyTransducer.headBit (PolyTransducer.comp PolyTransducer.tail T)
    -- `evalMode m false` is `headBool (T x)` (true iff `negNot` or `constTrue`)
    let Te0 := Tb0
    -- `evalMode m true` is `headBool (T x).tail` (true iff `posId` or `constTrue`)
    let Te1 := Tb1
    refine ⟨Tq, Te0, Te1, fun x => ?_⟩
    have hx := hT x
    rw [hx]
    have h0 : headBool (Te0.fn x) = headBool (T.fn x) := by
      simp [Te0, Tb0, PolyTransducer.comp]
    have h1 : headBool (Te1.fn x) = headBool (T.fn x).tail := by
      simp [Te1, Tb1, PolyTransducer.comp, PolyTransducer.tail]
    have hq : Tq.fn x = queryOfWord (T.fn x) := by
      simp [Tq, PolyTransducer.comp]
    simp only [h0, h1, hq]
    unfold modeOfWord
    cases headBool (T.fn x) <;> cases headBool (T.fn x).tail <;>
      cases B (queryOfWord (T.fn x)) <;> rfl
  · rintro ⟨Tq, Te0, Te1, hred⟩
    let Tbit0 := PolyTransducer.branch Te0 (PolyTransducer.const [true]) (PolyTransducer.const [false])
    let Tbit1 := PolyTransducer.branch Te1 (PolyTransducer.const [true]) (PolyTransducer.const [false])
    let Thead := PolyTransducer.append Tbit0 Tbit1
    let T := PolyTransducer.append Thead Tq
    refine ⟨T, fun x => ?_⟩
    have hx := hred x
    rw [hx]
    dsimp only [T, Thead, Tbit0, Tbit1, PolyTransducer.append, PolyTransducer.branch,
      PolyTransducer.const]
    cases headBool (Te0.fn x) <;> cases headBool (Te1.fn x) <;> (
      simp only [ite_true, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append,
        modeOfWord, queryOfWord, headBool, List.tail_cons, evalMode]
      cases B (Tq.fn x) <;> rfl)

/-- Many-one reducibility is reflexive. -/
theorem manyOne_refl (A : Lang) : RedM A A :=
  ⟨PolyTransducer.id, fun _ => rfl⟩

/-- Many-one reducibility is transitive. -/
theorem manyOne_trans {A B C : Lang} (h1 : RedM A B) (h2 : RedM B C) : RedM A C := by
  rcases h1 with ⟨T1, hT1⟩
  rcases h2 with ⟨T2, hT2⟩
  exact ⟨PolyTransducer.comp T2 T1, fun x => by simp [PolyTransducer.comp, hT1 x, hT2]⟩

/-- Left composition of a many-one reduction with a `1-tt` reduction yields a `1-tt` reduction. -/
theorem redM_comp_red1TT {A B C : Lang} (h1 : RedM A B) (h2 : Red1TT B C) : Red1TT A C := by
  rcases h1 with ⟨T1, hT1⟩
  rcases h2 with ⟨T2, hT2⟩
  exact ⟨PolyTransducer.comp T2 T1, fun x => by simp [PolyTransducer.comp, hT1 x, hT2]⟩

/-- Left composition of a many-one reduction with a `2-tt` reduction yields a `2-tt` reduction. -/
theorem redM_comp_red2TT {A B C : Lang} (h1 : RedM A B) (h2 : Red2TT B C) : Red2TT A C := by
  rcases h1 with ⟨T1, hT1⟩
  rcases h2 with ⟨T2, hT2⟩
  refine ⟨PolyTransducer.comp T2 T1, fun x => ?_⟩
  rcases hT2 (T1.fn x) with ⟨q1, q2, hpair, heval⟩
  exact ⟨q1, q2, hpair, by simpa [PolyTransducer.comp, hT1 x] using heval⟩

/-- Every language reduces to its own complement via a linear-time (`degree 1`) `1-tt` reduction. -/
theorem red1TTDeg_compl (A : Lang) : Red1TTDeg 1 A (complLang A) := by
  let T := PolyTransducer.append (PolyTransducer.const (encodeModeBits .negNot)) PolyTransducer.id
  refine ⟨T, by simp [T, PolyTransducer.append, PolyTransducer.const, PolyTransducer.id],
    fun x => ?_⟩
  simp [T, PolyTransducer.append, PolyTransducer.const, PolyTransducer.id,
    complLang, evalMode]

/-- Every language reduces to its own complement via `Red1TT`. -/
theorem red1TT_compl (A : Lang) : Red1TT A (complLang A) := by
  rcases red1TTDeg_compl A with ⟨T, _, hT⟩
  exact ⟨T, hT⟩

/-- Every many-one reduction is a `1-tt` reduction (`A ≤_m^p B → A ≤_{1-tt}^p B`). -/
theorem manyOne_imp_oneTT {A B : Lang} (h : RedM A B) : Red1TT A B := by
  rcases h with ⟨T, hT⟩
  refine ⟨PolyTransducer.append (PolyTransducer.const (encodeModeBits .posId)) T, fun x => ?_⟩
  simp [PolyTransducer.append, PolyTransducer.const, evalMode, hT x]

/-- Every `1-tt` reduction is a `2-tt` reduction (`A ≤_{1-tt}^p B → A ≤_{2-tt}^p B`). -/
theorem oneTT_imp_twoTT {A B : Lang} (h : Red1TT A B) : Red2TT A B := by
  rcases h with ⟨T, hT⟩
  let Tb0 := PolyTransducer.comp PolyTransducer.headBit T
  let Tb1 := PolyTransducer.comp PolyTransducer.headBit (PolyTransducer.comp PolyTransducer.tail T)
  let T00 := PolyTransducer.branch Tb0 (PolyTransducer.const [true]) (PolyTransducer.const [false])
  let T10 := PolyTransducer.branch Tb1 (PolyTransducer.const [true]) (PolyTransducer.const [false])
  let Thead := PolyTransducer.append (PolyTransducer.append T00 T00) (PolyTransducer.append T10 T10)
  let Tq := PolyTransducer.comp PolyTransducer.drop2 T
  let Tpair := PolyTransducer.pair Tq Tq
  let T2 := PolyTransducer.append Thead Tpair
  refine ⟨T2, fun x => ⟨queryOfWord (T.fn x), queryOfWord (T.fn x), ?_, ?_⟩⟩
  · have h0 : headBool (Tb0.fn x) = headBool (T.fn x) := by
      simp [Tb0, PolyTransducer.comp]
    have h1 : headBool (Tb1.fn x) = headBool (T.fn x).tail := by
      simp [Tb1, PolyTransducer.comp, PolyTransducer.tail]
    have hq : Tq.fn x = queryOfWord (T.fn x) := by
      simp [Tq, PolyTransducer.comp]
    simp only [T2, Thead, Tpair, T00, T10, PolyTransducer.append, PolyTransducer.pair,
      PolyTransducer.branch, PolyTransducer.const, h0, h1, hq]
    cases headBool (T.fn x) <;> cases headBool (T.fn x).tail <;> rfl
  · have h0 : headBool (Tb0.fn x) = headBool (T.fn x) := by
      simp [Tb0, PolyTransducer.comp]
    have h1 : headBool (Tb1.fn x) = headBool (T.fn x).tail := by
      simp [Tb1, PolyTransducer.comp, PolyTransducer.tail]
    have hq : Tq.fn x = queryOfWord (T.fn x) := by
      simp [Tq, PolyTransducer.comp]
    rw [hT x]
    simp only [T2, Thead, Tpair, T00, T10, PolyTransducer.append, PolyTransducer.pair,
      PolyTransducer.branch, PolyTransducer.const, h0, h1, hq, modeOfWord]
    cases headBool (T.fn x) <;> cases headBool (T.fn x).tail <;>
      cases B (queryOfWord (T.fn x)) <;> rfl

/-- **Positive/Constant `1-tt` Compilation Lemma (`oneTT_pos_or_const_imp_manyOne`):**
If a concrete `1-tt` reduction `T` from `A` to a nontrivial language `B` (`B b_yes = true`,
`B b_no = false`) never uses the `negNot` mode on any input, then `T` compiles directly into a
concrete polynomial-time many-one reduction `RedM A B`. -/
theorem oneTT_pos_or_const_imp_manyOne {A B : Lang} {b_yes b_no : Word}
    (hyes : B b_yes = true) (hno : B b_no = false)
    (T : PolyTransducer)
    (hred : ∀ x : Word, A x = evalMode (modeOfWord (T.fn x)) (B (queryOfWord (T.fn x))))
    (hnoNeg : ∀ x : Word, modeOfWord (T.fn x) ≠ .negNot) :
    RedM A B := by
  let Tb0 := PolyTransducer.comp PolyTransducer.headBit T
  let Tb1 := PolyTransducer.comp PolyTransducer.headBit (PolyTransducer.comp PolyTransducer.tail T)
  let Tq := PolyTransducer.comp PolyTransducer.drop2 T
  -- If b0 = false: b1 = false => constFalse (emit b_no), b1 = true => posId (emit q x)
  -- If b0 = true:  b1 = true => constTrue (emit b_yes), b1 = false => impossible (negNot)
  let Tf := PolyTransducer.branch Tb0
    (PolyTransducer.const b_yes)
    (PolyTransducer.branch Tb1 Tq (PolyTransducer.const b_no))
  refine ⟨Tf, fun x => ?_⟩
  have hx := hred x
  have hneg := hnoNeg x
  have h0 : headBool (Tb0.fn x) = headBool (T.fn x) := by
    simp [Tb0, PolyTransducer.comp]
  have h1 : headBool (Tb1.fn x) = headBool (T.fn x).tail := by
    simp [Tb1, PolyTransducer.comp, PolyTransducer.tail]
  have hq : Tq.fn x = queryOfWord (T.fn x) := by
    simp [Tq, PolyTransducer.comp]
  rw [hx]
  simp only [Tf, PolyTransducer.branch, PolyTransducer.const, h0, h1, hq]
  unfold modeOfWord at hneg ⊢
  cases hb0 : headBool (T.fn x) <;> cases hb1 : headBool (T.fn x).tail
  · simp [evalMode, hno]
  · simp [evalMode]
  · simp [hb0, hb1] at hneg
  · simp [evalMode, hyes]

/-! ### Hardness and Completeness Predicates -/

/-- `H` is `≤_m^p`-hard for complexity class `𝒞`. -/
def IsMHard (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  ∀ L : Lang, 𝒞 L → RedM L H

/-- `H` is `≤_m^p`-complete for complexity class `𝒞`. -/
def IsMComplete (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  𝒞 H ∧ IsMHard 𝒞 H

/-- `H` is `≤_{1-tt}^p`-hard for complexity class `𝒞`. -/
def Is1TTHard (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  ∀ L : Lang, 𝒞 L → Red1TT L H

/-- `H` is `≤_{1-tt}^p`-complete for complexity class `𝒞`. -/
def Is1TTComplete (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  𝒞 H ∧ Is1TTHard 𝒞 H

/-- `H` is degree-`d` `≤_{1-tt}^{O(n^d)}`-hard for complexity class `𝒞`. -/
def Is1TTDegHard (𝒞 : Lang → Prop) (d : Nat) (H : Lang) : Prop :=
  ∀ L : Lang, 𝒞 L → Red1TTDeg d L H

/-- `H` is `≤_{2-tt}^p`-hard for complexity class `𝒞`. -/
def Is2TTHard (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  ∀ L : Lang, 𝒞 L → Red2TT L H

/-- `H` is `≤_{2-tt}^p`-complete for complexity class `𝒞`. -/
def Is2TTComplete (𝒞 : Lang → Prop) (H : Lang) : Prop :=
  𝒞 H ∧ Is2TTHard 𝒞 H

/-- Every `≤_m^p`-hard language is `≤_{1-tt}^p`-hard. -/
theorem isMHard_imp_is1TTHard {𝒞 : Lang → Prop} {H : Lang} (h : IsMHard 𝒞 H) :
    Is1TTHard 𝒞 H :=
  fun L hL => manyOne_imp_oneTT (h L hL)

/-- Every `≤_{1-tt}^p`-hard language is `≤_{2-tt}^p`-hard. -/
theorem is1TTHard_imp_is2TTHard {𝒞 : Lang → Prop} {H : Lang} (h : Is1TTHard 𝒞 H) :
    Is2TTHard 𝒞 H :=
  fun L hL => oneTT_imp_twoTT (h L hL)

/-- Every `≤_{1-tt}^p`-hard language for any class containing a language outside `InP`
(in particular `InE` and `InEXP`) is automatically nontrivial (`∃ h_yes h_no, H h_yes ∧ ¬ H h_no`).
By contrast, constant languages are `≤_{1-tt}^p`-hard for `InP` via `constTrue`/`constFalse`. -/
theorem oneTT_hard_nontrivial {𝒞 : Lang → Prop} {H : Lang}
    (hH : Is1TTHard 𝒞 H)
    (hhard : ∃ L : Lang, 𝒞 L ∧ ¬ InP L) :
    ∃ h_yes h_no : Word, H h_yes = true ∧ H h_no = false := by
  rcases hhard with ⟨L, hL, hnotP⟩
  rcases hH L hL with ⟨T, hT⟩
  by_contra htriv
  have hconst : ∀ y : Word, H y = H [] := by
    intro y
    cases hy : H y <;> cases h0 : H []
    · rfl
    · exfalso; exact htriv ⟨[], y, h0, hy⟩
    · exfalso; exact htriv ⟨y, [], hy, h0⟩
    · rfl
  apply hnotP
  -- When `H` is constant `b₀ := H []`, `evalMode (modeOfWord (T.fn x)) b₀` is simply the
  -- appropriate header bit of `T.fn x` (`headBool` for `b₀ = false`, `headBool ∘ tail` for `true`).
  let Tb0 := PolyTransducer.comp PolyTransducer.headBit T
  let Tb1 := PolyTransducer.comp PolyTransducer.headBit (PolyTransducer.comp PolyTransducer.tail T)
  let Tbit (Tb : PolyTransducer) :=
    PolyTransducer.branch Tb (PolyTransducer.const [true]) (PolyTransducer.const [false])
  cases hb0 : H [] with
  | false =>
      let Td := Tbit Tb0
      refine ⟨Td.prog, Td.c, Td.k, fun x => ?_⟩
      rcases Td.halts x with ⟨used, hu⟩
      have h0 : headBool (Tb0.fn x) = headBool (T.fn x) := by
        simp [Tb0, PolyTransducer.comp]
      have hLx : L x = headBool (T.fn x) := by
        rw [hT x, hconst, hb0]
        unfold modeOfWord
        cases headBool (T.fn x) <;> cases headBool (T.fn x).tail <;> rfl
      have hfn : Td.fn x = [L x] := by
        rw [hLx]
        simp only [Td, Tbit, PolyTransducer.branch, PolyTransducer.const, h0]
        cases headBool (T.fn x) <;> rfl
      rw [hfn] at hu
      exact ⟨used, hu⟩
  | true =>
      let Td := Tbit Tb1
      refine ⟨Td.prog, Td.c, Td.k, fun x => ?_⟩
      rcases Td.halts x with ⟨used, hu⟩
      have h1 : headBool (Tb1.fn x) = headBool (T.fn x).tail := by
        simp [Tb1, PolyTransducer.comp, PolyTransducer.tail]
      have hLx : L x = headBool (T.fn x).tail := by
        rw [hT x, hconst, hb0]
        unfold modeOfWord
        cases headBool (T.fn x) <;> cases headBool (T.fn x).tail <;> rfl
      have hfn : Td.fn x = [L x] := by
        rw [hLx]
        simp only [Td, Tbit, PolyTransducer.branch, PolyTransducer.const, h1]
        cases headBool (T.fn x).tail <;> rfl
      rw [hfn] at hu
      exact ⟨used, hu⟩

/-- Every `≤_m^p`-hard language for a class containing a nontrivial language is nontrivial. -/
theorem manyOne_hard_nontrivial {𝒞 : Lang → Prop} {H : Lang}
    (hH : IsMHard 𝒞 H)
    (hnon : ∃ L : Lang, 𝒞 L ∧ ∃ x₁ x₂ : Word, L x₁ = true ∧ L x₂ = false) :
    ∃ h_yes h_no : Word, H h_yes = true ∧ H h_no = false := by
  rcases hnon with ⟨L, hL, x₁, x₂, hx₁, hx₂⟩
  rcases hH L hL with ⟨T, hT⟩
  exact ⟨T.fn x₁, T.fn x₂, by rw [← hT x₁, hx₁], by rw [← hT x₂, hx₂]⟩

end PNP.HKR93
