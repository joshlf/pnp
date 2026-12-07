/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Polynomial-Time Reducibility Hierarchy and Exponential Time `E`

This module defines a concrete, executable, bit-charged oracle word-machine model (`OWProg`)
and builds the complete lattice of polynomial-time reducibilities studied by Ladner, Lynch, and
Selman (1975) and Osamu Watanabe (*"A comparison of polynomial time completeness notions"*,
*Theoretical Computer Science* 54(2–3):249–265, 1987, `doi:10.1016/0304-3975(87)90132-0`),
together with concrete `P`, `NP`, and `E = DTIME(2^{O(n)})` and exact completeness predicates.

## Main Components

1. **Binary Words, Self-Delimiting Pairing, Word Lists, and Bit-Nat Codec (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `unary`/`parseUnary`, `pairWord`/`unpairWord`,
     `encodeWordList`/`decodeWordList`, and LSB-first `bitsToNat`/`natToBits`.
2. **Concrete Step-Counted Oracle Word Machine (`Section 2`):**
   - `OWProg`: finite syntactic instruction language with unary/binary bit-word primitives
     (`UnaryOp`, `BinOp`), explicit Gödel numbering (`encodeProg`/`decodeProg`, proved left
     inverse `decodeProg_encodeProg`), oracle queries (`oracleQuery`), and step-charged
     oracle-free universal simulation (`simProg`).
   - Executable well-founded step-bounded evaluator `evalOW`/`evalLoop` with exact fuel
     monotonicity (`evalOW_fuel_mono`), query-count and word-length bounds (`evalOW_bounds`),
     oracle extensionality (`evalOW_oracle_ext`), oracle-freeness (`evalOW_oracleFree`),
     scope-closedness (`evalOW_closedAt`), and syntactic oracle inlining (`inlineOracle`).
3. **Concrete Complexity Classes `PolyFn`, `InP`, `InNP`, `InE` (`Section 3`):**
   - Verified polynomial-time combinator library (`PolyFn`) including word-list concatenation,
     `flatMap`, `all`/`any`, slice-evaluation, and finite patching.
   - Concrete exponential-time `InE` (`DTIME(2^{O(n)})`), proving `InP ⊆ InNP`, `InP ⊆ InE`,
     and complement closure of `InP` and `InE`.
4. **Polynomial-Time Reducibility Lattice (`Section 4`):**
   - All eight standard reducibilities: `RedM` (`≤_m^p`), `Red1TT` (`≤_{1-tt}^p`),
     `RedKTT k` (`≤_{k-tt}^p`), `RedBTT` (`≤_{btt}^p`), `RedCTT` (`≤_{ctt}^p`),
     `RedDTT` (`≤_{dtt}^p`), `RedTT` (`≤_{tt}^p`), and `RedT` (`≤_T^p`), plus fixed-query
     conjunctive/disjunctive variants `RedKCTT k` and `RedKDTT k`.
   - Complete inclusion lattice, reflexivity, transitivity of `RedM`, `Red1TT`, `RedBTT`,
     `RedCTT`, `RedDTT`, `RedTT`, `RedT`, left-composition with `RedM`, complementation
     invariance (`A ≤_{1-tt}^p Aᶜ`), and exact `ctt`/`dtt` De Morgan duality.
5. **Exact Completeness Predicate and Structural Laws (`Section 5`):**
   - `IsHard`, `IsComplete`, monotonicity across the reducibility lattice, completeness
     transfer from any `≤_m^p`-complete set, and `ctt`/`dtt` completeness duality.
-/

set_option autoImplicit false

namespace PNP.Watanabe87PolyReducibilityCore

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Word Lists, and Bit-Nat Codec -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Complement of a binary language. -/
def complLang (A : Lang) : Lang := fun x => !A x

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

/-- `pairWord x y` is never empty. -/
@[simp] theorem pairWord_isEmpty (x y : Word) : (pairWord x y).isEmpty = false := by
  cases h : pairWord x y with
  | nil => have hl := pairWord_length x y; rw [h] at hl; simp at hl
  | cons _ _ => rfl

/-- `pairWord x y` is never `[]`. -/
@[simp] theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h; have := pairWord_isEmpty x y; rw [h] at this; simp at this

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

/-- Soundness of `unpairWord`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hp] at h
      split at h
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
        rw [parseUnary_sound hp, pairWord, htake, List.append_assoc, List.take_append_drop]
      · simp at h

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

/-- `sndWord` strictly decreases length on any validly paired word. -/
theorem sndWord_length_lt_of_unpair {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    y.length < xs.length := by
  rw [unpairWord_sound h, pairWord_length]; omega

/-- Encode a finite list of binary words as nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- `encodeWordList []` is empty. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- `encodeWordList (w :: ws)` is `pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Nonempty word lists have nonempty encodings. -/
theorem encodeWordList_ne_nil {w : Word} {ws : List Word} :
    encodeWordList (w :: ws) ≠ [] := by
  intro h; have hlen := congrArg List.length h; simp at hlen

/-- `encodeWordList` is empty iff the list is empty. -/
@[simp] theorem encodeWordList_isEmpty (ws : List Word) :
    (encodeWordList ws).isEmpty = ws.isEmpty := by
  cases ws with
  | nil => rfl
  | cons w ws =>
      cases he : encodeWordList (w :: ws) with
      | nil => exact absurd he encodeWordList_ne_nil
      | cons _ _ => rfl

/-- Length of `ws` is bounded by the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [encodeWordList]; omega

/-- Every word in `ws` is strictly shorter than `encodeWordList ws`. -/
theorem mem_length_lt_encodeWordList {ws : List Word} {q : Word} (hq : q ∈ ws) :
    q.length < (encodeWordList ws).length := by
  induction ws with
  | nil => cases hq
  | cons w ws ih =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · simp [encodeWordList]; omega
      · have := ih hmem; simp [encodeWordList]; omega

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
      match unpairWord xs with
      | none => []
      | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical total decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word :=
  decodeWordListAux xs.length xs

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

/-- Every decoded word from `decodeWordListAux` has length strictly less than `xs.length`. -/
theorem decodeWordListAux_mem_length_lt :
    ∀ (fuel : Nat) (xs q : Word), q ∈ decodeWordListAux fuel xs → q.length < xs.length
  | 0, _, _, h => by cases h
  | fuel + 1, xs, q, h => by
      unfold decodeWordListAux at h
      cases hu : unpairWord xs with
      | none => simp [hu] at h
      | some p =>
          rcases p with ⟨w, rest⟩
          simp only [hu, List.mem_cons] at h
          have hs := unpairWord_sound hu
          rcases h with rfl | hrest
          · rw [hs, pairWord_length]; omega
          · have := decodeWordListAux_mem_length_lt fuel rest q hrest
            rw [hs, pairWord_length]; omega

/-- Every word in `decodeWordList xs` has length strictly less than `xs.length`. -/
theorem decodeWordList_mem_length_lt {xs q : Word} (hq : q ∈ decodeWordList xs) :
    q.length < xs.length :=
  decodeWordListAux_mem_length_lt xs.length xs q hq

/-- Length of `decodeWordListAux fuel xs` is at most `xs.length`. -/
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

/-! ## Section 2: Concrete Step-Counted Oracle Word Machine (`OWProg`) -/

/-- Unary primitive bit-word operations of `OWProg`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | fstW
  | sndW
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

/-- Binary primitive bit-word operations of `OWProg`. -/
inductive BinOp : Type where
  | eqWord
  | appendW
  | pairW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂

/-- Explicit bit-write step cost of binary primitives beyond the `1`-step dispatch charge. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, _, _ => 0
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete, finite syntactic oracle word-machine program over binary strings.
Every instruction has explicit bit-level step cost in `evalOW`, oracle queries are logged via
`oracleQuery`, and `simProg` performs step-charged oracle-free universal simulation. -/
inductive OWProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : OWProg)
  | binary (op : BinOp) (e₁ e₂ : OWProg)
  | ite (c t f : OWProg)
  | letE (v body : OWProg)
  | loopBits (xs init step : OWProg)
  | oracleQuery (q : OWProg)
  | simProg (codeE argE budE : OWProg)
  deriving DecidableEq, Repr

/-- Convenience constructor for `consBit`. -/
abbrev OWProg.consBit (b : Bool) (e : OWProg) : OWProg := .unary (.consBit b) e
/-- Convenience constructor for `headBit`. -/
abbrev OWProg.headBit (e : OWProg) : OWProg := .unary .headBit e
/-- Convenience constructor for `tailW`. -/
abbrev OWProg.tailW (e : OWProg) : OWProg := .unary .tailW e
/-- Convenience constructor for `isNil`. -/
abbrev OWProg.isNil (e : OWProg) : OWProg := .unary .isNil e
/-- Convenience constructor for `fstE`. -/
abbrev OWProg.fstE (e : OWProg) : OWProg := .unary .fstW e
/-- Convenience constructor for `sndE`. -/
abbrev OWProg.sndE (e : OWProg) : OWProg := .unary .sndW e
/-- Convenience constructor for `eqWord`. -/
abbrev OWProg.eqWord (e₁ e₂ : OWProg) : OWProg := .binary .eqWord e₁ e₂
/-- Convenience constructor for `appendE`. -/
abbrev OWProg.appendE (e₁ e₂ : OWProg) : OWProg := .binary .appendW e₁ e₂
/-- Convenience constructor for `pairE`. -/
abbrev OWProg.pairE (e₁ e₂ : OWProg) : OWProg := .binary .pairW e₁ e₂

/-- Numeric encoding of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false
  | 1 => .consBit true
  | 2 => .headBit
  | 3 => .tailW
  | 4 => .isNil
  | 5 => .fstW
  | _ => .sndW

/-- Round-trip law for `UnaryOp`. -/
@[simp] theorem decodeUnaryOp_encode (op : UnaryOp) : decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with | consBit b => cases b <;> rfl | _ => rfl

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

/-- Effective Gödel numbering `encodeProg : OWProg → Nat` via Cantor pairing. -/
def encodeProg : OWProg → Nat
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

/-- Total effective decoder inverting `encodeProg` on every `n : Nat`. -/
def decodeProg (n : Nat) : OWProg :=
  let tag := (Nat.unpair n).1
  let pay := (Nat.unpair n).2
  if tag = 0 then .var pay
  else if tag = 1 then .const (decodeWordNat pay)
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
    have _ : (Nat.unpair pay).1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le pay)
      (unpair_right_lt_of_left_pos (n := n) (by omega))
    have _ : (Nat.unpair pay).2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le pay)
      (unpair_right_lt_of_left_pos (n := n) (by omega))
    .letE (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair pay).2)
  else if h6 : tag = 6 then
    let r := (Nat.unpair pay).2
    have hp : pay < n := unpair_right_lt_of_left_pos (n := n) (by omega)
    have hr : r < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le pay) hp
    have _ : (Nat.unpair pay).1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le pay) hp
    have _ : (Nat.unpair r).1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le r) hr
    have _ : (Nat.unpair r).2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le r) hr
    .loopBits (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else if h7 : tag = 7 then
    have _ : pay < n := unpair_right_lt_of_left_pos (n := n) (by omega)
    .oracleQuery (decodeProg pay)
  else if h8 : tag = 8 then
    let r := (Nat.unpair pay).2
    have hp : pay < n := unpair_right_lt_of_left_pos (n := n) (by omega)
    have hr : r < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le pay) hp
    have _ : (Nat.unpair pay).1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le pay) hp
    have _ : (Nat.unpair r).1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le r) hr
    have _ : (Nat.unpair r).2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le r) hr
    .simProg (decodeProg (Nat.unpair pay).1) (decodeProg (Nat.unpair r).1) (decodeProg (Nat.unpair r).2)
  else .const []
termination_by n

/-- Left-inverse theorem for the Gödel numbering of `OWProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OWProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | var _ | const _ => rw [encodeProg, decodeProg]; simp
  | unary _ _ ih | oracleQuery _ ih => rw [encodeProg, decodeProg]; simp [ih]
  | binary _ _ _ ih₁ ih₂ | letE _ _ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [ih₁, ih₂]
  | ite _ _ _ ih₁ ih₂ ih₃ | loopBits _ _ _ ih₁ ih₂ ih₃ | simProg _ _ _ ih₁ ih₂ ih₃ =>
      rw [encodeProg, decodeProg]; simp [ih₁, ih₂, ih₃]

/-- Syntactic check that an `OWProg` issues no `oracleQuery` instructions. -/
def OracleFree : OWProg → Bool
  | .var _ | .const _ => true
  | .unary _ e => OracleFree e
  | .binary _ e₁ e₂ | .letE e₁ e₂ => OracleFree e₁ && OracleFree e₂
  | .ite c t f | .loopBits c t f | .simProg c t f =>
      OracleFree c && OracleFree t && OracleFree f
  | .oracleQuery _ => false

/-- Syntactic scope check: every free variable index lies strictly below `k`. -/
def ClosedAt (k : Nat) : OWProg → Bool
  | .var idx => decide (idx < k)
  | .const _ => true
  | .unary _ e | .oracleQuery e => ClosedAt k e
  | .binary _ e₁ e₂ => ClosedAt k e₁ && ClosedAt k e₂
  | .ite c t f | .simProg c t f => ClosedAt k c && ClosedAt k t && ClosedAt k f
  | .letE v body => ClosedAt k v && ClosedAt (k + 1) body
  | .loopBits xs init step => ClosedAt k xs && ClosedAt k init && ClosedAt (k + 2) step

/-- Single-argument closed program (only reads `env[0]`). -/
abbrev Closed1 (p : OWProg) : Bool := ClosedAt 1 p

/-- Monotonicity of `ClosedAt` in scope depth. -/
theorem closedAt_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    ∀ p : OWProg, ClosedAt k₁ p = true → ClosedAt k₂ p = true
  | .var _, hp => by simp only [ClosedAt, decide_eq_true_eq] at hp ⊢; omega
  | .const _, _ => rfl
  | .unary _ e, hp | .oracleQuery e, hp => closedAt_mono h e hp
  | .binary _ e₁ e₂, hp => by
      simp only [ClosedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨closedAt_mono h e₁ hp.1, closedAt_mono h e₂ hp.2⟩
  | .ite c t f, hp | .simProg c t f, hp => by
      simp only [ClosedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨closedAt_mono h c hp.1.1, closedAt_mono h t hp.1.2⟩, closedAt_mono h f hp.2⟩
  | .letE v body, hp => by
      simp only [ClosedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨closedAt_mono h v hp.1, closedAt_mono (Nat.add_le_add_right h 1) body hp.2⟩
  | .loopBits xs init step, hp => by
      simp only [ClosedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨closedAt_mono h xs hp.1.1, closedAt_mono h init hp.1.2⟩,
        closedAt_mono (Nat.add_le_add_right h 2) step hp.2⟩

/-- Maximum bit length of all words stored in an environment `env`. -/
def envMax (env : List Word) : Nat :=
  env.foldl (fun m w => max m w.length) 0

private theorem foldl_max_cons (w : Word) (ws : List Word) (m : Nat) :
    (w :: ws).foldl (fun a x => max a x.length) m =
      max w.length (ws.foldl (fun a x => max a x.length) m) := by
  induction ws generalizing w m with
  | nil => simp [Nat.max_comm]
  | cons u ws ih =>
      simp only [List.foldl_cons]
      rw [show max (max m w.length) u.length = max (max m u.length) w.length by omega]
      exact ih w (max m u.length)

/-- `envMax (w :: env) = max w.length (envMax env)`. -/
@[simp] theorem envMax_cons (w : Word) (env : List Word) :
    envMax (w :: env) = max w.length (envMax env) :=
  foldl_max_cons w env 0

/-- `envMax [w] = w.length`. -/
@[simp] theorem envMax_singleton (w : Word) : envMax [w] = w.length := by
  simp [envMax]

/-- Every variable read from `env` has bit length at most `envMax env`. -/
theorem env_getD_length_le (env : List Word) (idx : Nat) :
    (env[idx]?.getD []).length ≤ envMax env := by
  induction env generalizing idx with
  | nil => simp [envMax]
  | cons w env ih =>
      cases idx with
      | zero => simp [envMax_cons]
      | succ i =>
          have h := ih i
          simp only [List.getElem?_cons_succ, envMax_cons]
          exact Nat.le_trans h (Nat.le_max_right _ _)

/-- Boolean condition test used by `OWProg.ite`: returns `true` iff the word starts with `true`. -/
def isTrueHead : Word → Bool
  | true :: _ => true
  | _ => false

mutual
/-- Concrete fuel-bounded step-charged evaluator for `OWProg`. Returns
`some (result, remainingFuel, queryLog)` or `none` on timeout. Every constructor strictly
consumes fuel and bounds output/query lengths by `envMax env + stepsUsed`. -/
def evalOW (fuel : Nat) (O : Lang) (env : List Word) (p : OWProg) :
    Option (Word × Nat × List Word) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match p with
      | .var idx => some (env[idx]?.getD [], fuel', [])
      | .const w =>
          if w.length ≤ fuel' then some (w, fuel' - w.length, []) else none
      | .unary op e =>
          match evalOW fuel' O env e with
          | none => none
          | some (v, r, q) => some (evalUnaryOp op v, r, q)
      | .binary op e₁ e₂ =>
          match evalOW fuel' O env e₁ with
          | none => none
          | some (v₁, r₁, q₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalOW r₁ O env e₂ with
                | none => none
                | some (v₂, r₂, q₂) =>
                    let cost := binOpCost op v₁ v₂
                    if cost ≤ r₂ then
                      some (evalBinOp op v₁ v₂, r₂ - cost, q₁ ++ q₂)
                    else none
              else none
      | .ite c t f =>
          match evalOW fuel' O env c with
          | none => none
          | some (vc, r₁, q₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalOW r₁ O env (if isTrueHead vc then t else f) with
                | none => none
                | some (vb, r₂, q₂) => some (vb, r₂, q₁ ++ q₂)
              else none
      | .letE v body =>
          match evalOW fuel' O env v with
          | none => none
          | some (val, r₁, q₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalOW r₁ O (val :: env) body with
                | none => none
                | some (res, r₂, q₂) => some (res, r₂, q₁ ++ q₂)
              else none
      | .loopBits xsE initE step =>
          match evalOW fuel' O env xsE with
          | none => none
          | some (xs, r₁, q₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalOW r₁ O env initE with
                | none => none
                | some (acc₀, r₂, q₂) =>
                    if _h₂ : r₂ ≤ fuel' then
                      match evalLoop r₂ O env step xs acc₀ with
                      | none => none
                      | some (res, r₃, q₃) => some (res, r₃, q₁ ++ q₂ ++ q₃)
                    else none
              else none
      | .oracleQuery qE =>
          match evalOW fuel' O env qE with
          | none => none
          | some (w, r, q) => some ([O w], r, q ++ [w])
      | .simProg codeE argE budE =>
          match evalOW fuel' O env codeE with
          | none => none
          | some (c, r₁, q₁) =>
              if _h₁ : r₁ ≤ fuel' then
                match evalOW r₁ O env argE with
                | none => none
                | some (a, r₂, q₂) =>
                    if _h₂ : r₂ ≤ fuel' then
                      match evalOW r₂ O env budE with
                      | none => none
                      | some (bud, r₃, q₃) =>
                          let b := bud.length
                          if _h₃ : b ≤ r₃ ∧ r₃ ≤ fuel' then
                            let out :=
                              match evalOW b (fun _ => false) [a] (decodeProg (bitsToNat c)) with
                              | none => []
                              | some (res, _, _) => true :: res
                            some (out, r₃ - b, q₁ ++ q₂ ++ q₃)
                          else none
                    else none
              else none
termination_by fuel
decreasing_by all_goals omega

/-- Fuel-bounded bit-list loop helper paired mutually with `evalOW`. Each bit iteration
consumes `1` step plus the cost of `step` with `[b] :: acc :: env`. -/
def evalLoop (fuel : Nat) (O : Lang) (env : List Word) (step : OWProg)
    (xs : Word) (acc : Word) : Option (Word × Nat × List Word) :=
  match xs with
  | [] => some (acc, fuel, [])
  | b :: rest =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalOW fuel' O ([b] :: acc :: env) step with
          | none => none
          | some (acc', r, q₁) =>
              if _h : r ≤ fuel' then
                match evalLoop r O env step rest acc' with
                | none => none
                | some (res, r₂, q₂) => some (res, r₂, q₁ ++ q₂)
              else none
termination_by fuel
decreasing_by all_goals omega
end

/-- Combined fuel, query-count, output-length, and query-length bounds for `evalOW` and `evalLoop`. -/
theorem evalOW_and_loop_bounds (fuel : Nat) :
    (∀ O env p v r q, evalOW fuel O env p = some (v, r, q) →
      r ≤ fuel ∧ q.length ≤ fuel - r ∧
      v.length ≤ envMax env + (fuel - r) ∧
      ∀ w ∈ q, w.length ≤ envMax env + (fuel - r)) ∧
    (∀ O env step xs acc v r q, evalLoop fuel O env step xs acc = some (v, r, q) →
      r ≤ fuel ∧ q.length ≤ fuel - r ∧
      v.length ≤ max acc.length (envMax env) + (fuel - r) ∧
      ∀ w ∈ q, w.length ≤ max acc.length (envMax env) + (fuel - r)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O env p v r q hev
        cases fuel with
        | zero => simp [evalOW] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var idx =>
                simp [evalOW] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have := env_getD_length_le env idx; exact ⟨by omega, by simp, by omega, by simp⟩
            | const w =>
                simp only [evalOW] at hev; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, by simp, by omega, by simp⟩
            | unary op e =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp [h1] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨hr₁, hq, hv, hw⟩ := ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ q₁ h1
                have hu := evalUnaryOp_length_le op v₁
                exact ⟨by omega, by omega, by omega, fun w hm => by have := hw w hm; omega⟩
            | oracleQuery e =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp [h1] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨hr₁, hq, hv, hw⟩ := ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ q₁ h1
                refine ⟨by omega, by simp; omega, by simp; omega, fun w hm => ?_⟩
                simp only [List.mem_append, List.mem_singleton] at hm
                exact Or.elim hm (fun hm => by have := hw w hm; omega) (fun h => by subst h; omega)
            | binary op e₁ e₂ =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env e₁ with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env e₂ with _ | ⟨v₂, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev
                rename_i hcost; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, _, hw₁⟩ := ihE (Nat.lt_succ_self fuel') O env e₁ v₁ r₁ q₁ h1
                obtain ⟨hr₂, hq₂, _, hw₂⟩ := ihE (by omega) O env e₂ v₂ r₂ q₂ h2
                have hb := evalBinOp_length_le op v₁ v₂
                refine ⟨by omega, by simp; omega, by omega, fun w hm => ?_⟩
                simp only [List.mem_append] at hm
                exact Or.elim hm (fun hm => by have := hw₁ w hm; omega) (fun hm => by have := hw₂ w hm; omega)
            | ite c t f =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env c with _ | ⟨vc, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env (if isTrueHead vc then t else f) with _ | ⟨vb, r₂, q₂⟩
                · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, _, hw₁⟩ := ihE (Nat.lt_succ_self fuel') O env c vc r₁ q₁ h1
                obtain ⟨hr₂, hq₂, hv₂, hw₂⟩ := ihE (by omega) O env _ vb r₂ q₂ h2
                refine ⟨by omega, by simp; omega, by omega, fun w hm => ?_⟩
                simp only [List.mem_append] at hm
                exact Or.elim hm (fun hm => by have := hw₁ w hm; omega) (fun hm => by have := hw₂ w hm; omega)
            | letE vE body =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env vE with _ | ⟨val, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O (val :: env) body with _ | ⟨vb, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, hv₁, hw₁⟩ := ihE (Nat.lt_succ_self fuel') O env vE val r₁ q₁ h1
                obtain ⟨hr₂, hq₂, hv₂, hw₂⟩ := ihE (by omega) O (val :: env) body vb r₂ q₂ h2
                have hmax : envMax (val :: env) ≤ envMax env + (fuel' - r₁) := by rw [envMax_cons]; omega
                refine ⟨by omega, by simp; omega, by omega, fun w hm => ?_⟩
                simp only [List.mem_append] at hm
                exact Or.elim hm (fun hm => by have := hw₁ w hm; omega) (fun hm => by have := hw₂ w hm; omega)
            | loopBits xsE initE step =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env xsE with _ | ⟨xs, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env initE with _ | ⟨acc₀, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalLoop r₂ O env step xs acc₀ with _ | ⟨res, r₃, q₃⟩; · simp [h3] at hev
                simp [h3] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, _, hw₁⟩ := ihE (Nat.lt_succ_self fuel') O env xsE xs r₁ q₁ h1
                obtain ⟨hr₂', hq₂, hv₂, hw₂⟩ := ihE (by omega) O env initE acc₀ r₂ q₂ h2
                obtain ⟨hr₃, hq₃, hv₃, hw₃⟩ := ihL (by omega) O env step xs acc₀ res r₃ q₃ h3
                refine ⟨by omega, by simp; omega, by omega, fun w hm => ?_⟩
                simp only [List.mem_append] at hm
                rcases hm with hm | hm | hm
                · have := hw₁ w hm; omega
                · have := hw₂ w hm; omega
                · have := hw₃ w hm; omega
            | simProg cE aE bE =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env cE with _ | ⟨c, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env aE with _ | ⟨a, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalOW r₂ O env bE with _ | ⟨bud, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, _, hw₁⟩ := ihE (Nat.lt_succ_self fuel') O env cE c r₁ q₁ h1
                obtain ⟨hr₂', hq₂, hv₂, hw₂⟩ := ihE (by omega) O env aE a r₂ q₂ h2
                obtain ⟨hr₃', hq₃, _, hw₃⟩ := ihE (by omega) O env bE bud r₃ q₃ h3
                refine ⟨by omega, by simp; omega, ?_, fun w hm => ?_⟩
                · rcases hsim : evalOW bud.length (fun _ => false) [a] (decodeProg (bitsToNat c)) with
                    _ | ⟨res, remIn, qIn⟩
                  · simp
                  · obtain ⟨_, _, hvIn, _⟩ := ihE (by omega) (fun _ => false) [a] _ res remIn qIn hsim
                    simp only [envMax_singleton] at hvIn; simp; omega
                · simp only [List.mem_append] at hm
                  rcases hm with hm | hm | hm
                  · have := hw₁ w hm; omega
                  · have := hw₂ w hm; omega
                  · have := hw₃ w hm; omega
      · intro O env step xs acc v r q hev
        cases xs with
        | nil =>
            simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            exact ⟨Nat.le_refl _, by simp, by omega, by simp⟩
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ fuel' =>
                simp only [evalLoop] at hev
                rcases h1 : evalOW fuel' O ([b] :: acc :: env) step with _ | ⟨acc', r₁, q₁⟩
                · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalLoop r₁ O env step rest acc' with _ | ⟨res, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hq₁, hv₁, hw₁⟩ := (ih fuel' (Nat.lt_succ_self fuel')).1 O _ step acc' r₁ q₁ h1
                obtain ⟨hr₂, hq₂, hv₂, hw₂⟩ := (ih r₁ (by omega)).2 O env step rest acc' res r₂ q₂ h2
                have hmax1 : envMax ([b] :: acc :: env) ≤ max acc.length (envMax env) + 1 := by
                  simp only [envMax_cons, List.length_singleton]; omega
                refine ⟨by omega, by simp; omega, by omega, fun w hm => ?_⟩
                simp only [List.mem_append] at hm
                exact Or.elim hm (fun hm => by have := hw₁ w hm; omega) (fun hm => by have := hw₂ w hm; omega)

/-- Remaining fuel in `evalOW` is always at most initial `fuel`. -/
theorem evalOW_fuel_le {fuel : Nat} {O : Lang} {env : List Word} {p : OWProg}
    {v : Word} {r : Nat} {q : List Word}
    (h : evalOW fuel O env p = some (v, r, q)) : r ≤ fuel :=
  ((evalOW_and_loop_bounds fuel).1 O env p v r q h).1

/-- Remaining fuel in `evalLoop` is always at most initial `fuel`. -/
theorem evalLoop_fuel_le {fuel : Nat} {O : Lang} {env : List Word} {step : OWProg}
    {xs acc v : Word} {r : Nat} {q : List Word}
    (h : evalLoop fuel O env step xs acc = some (v, r, q)) : r ≤ fuel :=
  ((evalOW_and_loop_bounds fuel).2 O env step xs acc v r q h).1

/-- Exact query-count, output-length, and query-length bounds for `evalOW`. -/
theorem evalOW_bounds {fuel : Nat} {O : Lang} {env : List Word} {p : OWProg}
    {v : Word} {r : Nat} {q : List Word}
    (h : evalOW fuel O env p = some (v, r, q)) :
    q.length ≤ fuel - r ∧
    v.length ≤ envMax env + (fuel - r) ∧
    ∀ w ∈ q, w.length ≤ envMax env + (fuel - r) :=
  ((evalOW_and_loop_bounds fuel).1 O env p v r q h).2

/-- Exact fuel monotonicity for both `evalOW` and `evalLoop`. -/
theorem evalOW_and_loop_fuel_mono (fuel d : Nat) :
    (∀ O env p v r q, evalOW fuel O env p = some (v, r, q) →
      evalOW (fuel + d) O env p = some (v, r + d, q)) ∧
    (∀ O env step xs acc v r q, evalLoop fuel O env step xs acc = some (v, r, q) →
      evalLoop (fuel + d) O env step xs acc = some (v, r + d, q)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O env p v r q hev
        cases fuel with
        | zero => simp [evalOW] at hev
        | succ fuel' =>
            rw [Nat.succ_add]
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var _ => simp [evalOW] at hev ⊢; rcases hev with ⟨rfl, rfl, rfl⟩; simp
            | const w =>
                simp only [evalOW] at hev ⊢; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [show w.length ≤ fuel' + d by omega, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq, true_and, and_true]; omega
            | unary _ e | oracleQuery e =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ q₁ h1]
            | binary op e₁ e₂ =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env e₁ with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env e₂ with _ | ⟨v₂, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev
                rename_i hcost; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O env e₁ v₁ r₁ q₁ h1
                have hm2 := ihE (by omega) O env e₂ v₂ r₂ q₂ h2
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte, hm2,
                  show binOpCost op v₁ v₂ ≤ r₂ + d by omega, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq, true_and, and_true]; omega
            | ite c t f =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env c with _ | ⟨vc, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env (if isTrueHead vc then t else f) with _ | ⟨vb, r₂, q₂⟩
                · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O env c vc r₁ q₁ h1
                have hm2 := ihE (by omega) O env _ vb r₂ q₂ h2
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte, hm2]
            | letE vE body =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env vE with _ | ⟨val, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O (val :: env) body with _ | ⟨vb, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O env vE val r₁ q₁ h1
                have hm2 := ihE (by omega) O (val :: env) body vb r₂ q₂ h2
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte, hm2]
            | loopBits xsE initE step =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env xsE with _ | ⟨xs, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env initE with _ | ⟨acc₀, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalLoop r₂ O env step xs acc₀ with _ | ⟨res, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O env xsE xs r₁ q₁ h1
                have hm2 := ihE (by omega) O env initE acc₀ r₂ q₂ h2
                have hm3 := ihL (by omega) O env step xs acc₀ res r₃ q₃ h3
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte,
                  hm2, show r₂ + d ≤ fuel' + d by omega, hm3]
            | simProg cE aE bE =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O env cE with _ | ⟨c, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env aE with _ | ⟨a, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalOW r₂ O env bE with _ | ⟨bud, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases h3' with ⟨hb, hr₃⟩; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O env cE c r₁ q₁ h1
                have hm2 := ihE (by omega) O env aE a r₂ q₂ h2
                have hm3 := ihE (by omega) O env bE bud r₃ q₃ h3
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte,
                  hm2, show r₂ + d ≤ fuel' + d by omega, hm3,
                  show bud.length ≤ r₃ + d ∧ r₃ + d ≤ fuel' + d by omega,
                  List.append_assoc, Option.some.injEq, Prod.mk.injEq, true_and, and_true]; omega
      · intro O env step xs acc v r q hev
        cases xs with
        | nil => simp [evalLoop] at hev ⊢; rcases hev with ⟨rfl, rfl, rfl⟩; simp
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ fuel' =>
                rw [Nat.succ_add]; simp only [evalLoop] at hev ⊢
                rcases h1 : evalOW fuel' O ([b] :: acc :: env) step with _ | ⟨acc', r₁, q₁⟩
                · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalLoop r₁ O env step rest acc' with _ | ⟨res, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := (ih fuel' (Nat.lt_succ_self fuel')).1 O _ step acc' r₁ q₁ h1
                have hm2 := (ih r₁ (by omega)).2 O env step rest acc' res r₂ q₂ h2
                simp only [hm1, show r₁ + d ≤ fuel' + d by omega, ↓reduceDIte, hm2]

/-- Exact fuel monotonicity for `evalOW`. -/
theorem evalOW_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {O : Lang} {env : List Word} {p : OWProg} {v : Word} {r : Nat} {q : List Word}
    (h : evalOW fuel O env p = some (v, r, q)) :
    evalOW fuel' O env p = some (v, r + (fuel' - fuel), q) := by
  have h1 := (evalOW_and_loop_fuel_mono fuel (fuel' - fuel)).1 O env p v r q h
  rwa [Nat.add_sub_of_le hle] at h1

/-- Exact fuel monotonicity for `evalLoop`. -/
theorem evalLoop_fuel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {O : Lang} {env : List Word} {step : OWProg} {xs acc v : Word} {r : Nat} {q : List Word}
    (h : evalLoop fuel O env step xs acc = some (v, r, q)) :
    evalLoop fuel' O env step xs acc = some (v, r + (fuel' - fuel), q) := by
  have h1 := (evalOW_and_loop_fuel_mono fuel (fuel' - fuel)).2 O env step xs acc v r q h
  rwa [Nat.add_sub_of_le hle] at h1

/-- Oracle extensionality for `evalOW` and `evalLoop`. -/
theorem evalOW_and_loop_oracle_ext (fuel : Nat) :
    (∀ O₁ O₂ env p v r q, evalOW fuel O₁ env p = some (v, r, q) →
      (∀ w ∈ q, O₁ w = O₂ w) → evalOW fuel O₂ env p = some (v, r, q)) ∧
    (∀ O₁ O₂ env step xs acc v r q, evalLoop fuel O₁ env step xs acc = some (v, r, q) →
      (∀ w ∈ q, O₁ w = O₂ w) → evalLoop fuel O₂ env step xs acc = some (v, r, q)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O₁ O₂ env p v r q hev hO
        cases fuel with
        | zero => simp [evalOW] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var _ | const _ => simpa [evalOW] using hev
            | unary _ e =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O₁ O₂ env e v₁ r₁ q₁ h1 hO]
            | oracleQuery e =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O₁ O₂ env e v₁ r₁ q₁ h1
                  (fun w hw => hO w (by simp [hw])), hO v₁ (by simp)]
            | binary _ e₁ e₂ =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env e₁ with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O₁ env e₂ with _ | ⟨v₂, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev
                rename_i hcost; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O₁ O₂ env e₁ v₁ r₁ q₁ h1 (fun w hw => hO w (by simp [hw]))
                have hm2 := ihE (by omega) O₁ O₂ env e₂ v₂ r₂ q₂ h2 (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2, hcost, ↓reduceIte]
            | ite c t f =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env c with _ | ⟨vc, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O₁ env (if isTrueHead vc then t else f) with _ | ⟨vb, r₂, q₂⟩
                · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O₁ O₂ env c vc r₁ q₁ h1 (fun w hw => hO w (by simp [hw]))
                have hm2 := ihE (by omega) O₁ O₂ env _ vb r₂ q₂ h2 (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2]
            | letE vE body =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env vE with _ | ⟨val, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O₁ (val :: env) body with _ | ⟨vb, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O₁ O₂ env vE val r₁ q₁ h1 (fun w hw => hO w (by simp [hw]))
                have hm2 := ihE (by omega) O₁ O₂ (val :: env) body vb r₂ q₂ h2 (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2]
            | loopBits xsE initE step =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env xsE with _ | ⟨xs, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O₁ env initE with _ | ⟨acc₀, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalLoop r₂ O₁ env step xs acc₀ with _ | ⟨res, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O₁ O₂ env xsE xs r₁ q₁ h1 (fun w hw => hO w (by simp [hw]))
                have hm2 := ihE (by omega) O₁ O₂ env initE acc₀ r₂ q₂ h2 (fun w hw => hO w (by simp [hw]))
                have hm3 := ihL (by omega) O₁ O₂ env step xs acc₀ res r₃ q₃ h3 (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2, hr₂, hm3]
            | simProg cE aE bE =>
                simp only [evalOW] at hev ⊢
                rcases h1 : evalOW fuel' O₁ env cE with _ | ⟨c, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O₁ env aE with _ | ⟨a, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalOW r₂ O₁ env bE with _ | ⟨bud, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := ihE (Nat.lt_succ_self fuel') O₁ O₂ env cE c r₁ q₁ h1 (fun w hw => hO w (by simp [hw]))
                have hm2 := ihE (by omega) O₁ O₂ env aE a r₂ q₂ h2 (fun w hw => hO w (by simp [hw]))
                have hm3 := ihE (by omega) O₁ O₂ env bE bud r₃ q₃ h3 (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2, hr₂, hm3]; simp [h3']
      · intro O₁ O₂ env step xs acc v r q hev hO
        cases xs with
        | nil => simpa [evalLoop] using hev
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ fuel' =>
                simp only [evalLoop] at hev ⊢
                rcases h1 : evalOW fuel' O₁ ([b] :: acc :: env) step with _ | ⟨acc', r₁, q₁⟩
                · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalLoop r₁ O₁ env step rest acc' with _ | ⟨res, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := (ih fuel' (Nat.lt_succ_self fuel')).1 O₁ O₂ _ step acc' r₁ q₁ h1
                  (fun w hw => hO w (by simp [hw]))
                have hm2 := (ih r₁ (by omega)).2 O₁ O₂ env step rest acc' res r₂ q₂ h2
                  (fun w hw => hO w (by simp [hw]))
                simp only [hm1, hr₁, ↓reduceDIte, hm2]

/-- Oracle extensionality for `evalOW`. -/
theorem evalOW_oracle_ext {fuel : Nat} {O₁ O₂ : Lang} {env : List Word} {p : OWProg}
    {v : Word} {r : Nat} {q : List Word}
    (h : evalOW fuel O₁ env p = some (v, r, q))
    (hO : ∀ w ∈ q, O₁ w = O₂ w) :
    evalOW fuel O₂ env p = some (v, r, q) :=
  (evalOW_and_loop_oracle_ext fuel).1 O₁ O₂ env p v r q h hO

/-- Oracle-free programs always produce an empty query log. -/
theorem evalOW_and_loop_oracleFree_qlog (fuel : Nat) :
    (∀ O env p v r q, OracleFree p = true → evalOW fuel O env p = some (v, r, q) → q = []) ∧
    (∀ O env step xs acc v r q, OracleFree step = true →
      evalLoop fuel O env step xs acc = some (v, r, q) → q = []) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O env p v r q hof hev
        cases fuel with
        | zero => simp [evalOW] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var _ => simp [evalOW] at hev; exact hev.2.2
            | const _ => simp only [evalOW] at hev; split at hev <;> simp at hev; exact hev.2.2
            | oracleQuery _ => simp [OracleFree] at hof
            | unary _ e =>
                simp only [OracleFree] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp [h1] at hev; rcases hev with ⟨_, _, rfl⟩
                exact ihE (Nat.lt_succ_self fuel') O env e v₁ r₁ q₁ hof h1
            | binary _ e₁ e₂ =>
                simp only [OracleFree, Bool.and_eq_true] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env e₁ with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env e₂ with _ | ⟨v₂, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev; rcases hev with ⟨_, _, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env e₁ v₁ r₁ q₁ hof.1 h1,
                  ihE (by omega) O env e₂ v₂ r₂ q₂ hof.2 h2]; rfl
            | ite c t f =>
                simp only [OracleFree, Bool.and_eq_true] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env c with _ | ⟨vc, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                have hbr : OracleFree (if isTrueHead vc then t else f) = true := by
                  split_ifs <;> [exact hof.1.2; exact hof.2]
                rcases h2 : evalOW r₁ O env (if isTrueHead vc then t else f) with _ | ⟨vb, r₂, q₂⟩
                · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨_, _, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env c vc r₁ q₁ hof.1.1 h1,
                  ihE (by omega) O env _ vb r₂ q₂ hbr h2]; rfl
            | letE vE body =>
                simp only [OracleFree, Bool.and_eq_true] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env vE with _ | ⟨val, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O (val :: env) body with _ | ⟨vb, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨_, _, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env vE val r₁ q₁ hof.1 h1,
                  ihE (by omega) O (val :: env) body vb r₂ q₂ hof.2 h2]; rfl
            | loopBits xsE initE step =>
                simp only [OracleFree, Bool.and_eq_true] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env xsE with _ | ⟨xs, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env initE with _ | ⟨acc₀, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalLoop r₂ O env step xs acc₀ with _ | ⟨res, r₃, q₃⟩; · simp [h3] at hev
                simp [h3] at hev; rcases hev with ⟨_, _, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env xsE xs r₁ q₁ hof.1.1 h1,
                  ihE (by omega) O env initE acc₀ r₂ q₂ hof.1.2 h2,
                  ihL (by omega) O env step xs acc₀ res r₃ q₃ hof.2 h3]; rfl
            | simProg cE aE bE =>
                simp only [OracleFree, Bool.and_eq_true] at hof; simp only [evalOW] at hev
                rcases h1 : evalOW fuel' O env cE with _ | ⟨c, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ O env aE with _ | ⟨a, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalOW r₂ O env bE with _ | ⟨bud, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev; rcases hev with ⟨_, _, rfl⟩
                rw [ihE (Nat.lt_succ_self fuel') O env cE c r₁ q₁ hof.1.1 h1,
                  ihE (by omega) O env aE a r₂ q₂ hof.1.2 h2,
                  ihE (by omega) O env bE bud r₃ q₃ hof.2 h3]; rfl
      · intro O env step xs acc v r q hof hev
        cases xs with
        | nil => simp [evalLoop] at hev; exact hev.2.2
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ fuel' =>
                simp only [evalLoop] at hev
                rcases h1 : evalOW fuel' O ([b] :: acc :: env) step with _ | ⟨acc', r₁, q₁⟩
                · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalLoop r₁ O env step rest acc' with _ | ⟨res, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨_, _, rfl⟩
                rw [(ih fuel' (Nat.lt_succ_self fuel')).1 O _ step acc' r₁ q₁ hof h1,
                  (ih r₁ (by omega)).2 O env step rest acc' res r₂ q₂ hof h2]; rfl

/-- Oracle-free `evalOW` is completely independent of the oracle and logs zero queries. -/
theorem evalOW_oracleFree {fuel : Nat} {O₁ O₂ : Lang} {env : List Word} {p : OWProg}
    (hof : OracleFree p = true) :
    evalOW fuel O₁ env p = evalOW fuel O₂ env p ∧
    ∀ v r q, evalOW fuel O₁ env p = some (v, r, q) → q = [] := by
  have hq : ∀ O v r q, evalOW fuel O env p = some (v, r, q) → q = [] :=
    fun O v r q h => (evalOW_and_loop_oracleFree_qlog fuel).1 O env p v r q hof h
  refine ⟨?_, hq O₁⟩
  rcases h1 : evalOW fuel O₁ env p with _ | ⟨v, r, q⟩
  · rcases h2 : evalOW fuel O₂ env p with _ | ⟨v, r, q⟩
    · rfl
    · have hnil := hq O₂ v r q h2; subst hnil
      have h1' := evalOW_oracle_ext (O₂ := O₁) h2 (by simp); rw [h1] at h1'; cases h1'
  · have hnil := hq O₁ v r q h1; subst hnil; exact (evalOW_oracle_ext h1 (by simp)).symm

/-- Scope-closedness: if `ClosedAt k p = true` and `env₁.take k = env₂.take k`,
`evalOW` and `evalLoop` produce identical results. -/
theorem evalOW_and_loop_closedAt (fuel : Nat) :
    (∀ k O env₁ env₂ p, ClosedAt k p = true → env₁.take k = env₂.take k →
      evalOW fuel O env₁ p = evalOW fuel O env₂ p) ∧
    (∀ k O env₁ env₂ step xs acc, ClosedAt (k + 2) step = true → env₁.take k = env₂.take k →
      evalLoop fuel O env₁ step xs acc = evalLoop fuel O env₂ step xs acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro k O env₁ env₂ p hcl henv
        cases fuel with
        | zero => simp [evalOW]
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var idx =>
                simp only [ClosedAt, decide_eq_true_eq] at hcl
                have hget : env₁[idx]? = env₂[idx]? := by
                  have h1 : (env₁.take k)[idx]? = env₁[idx]? := List.getElem?_take_of_lt hcl
                  have h2 : (env₂.take k)[idx]? = env₂[idx]? := List.getElem?_take_of_lt hcl
                  rw [← h1, henv, h2]
                simp [evalOW, hget]
            | const _ => simp [evalOW]
            | unary _ e | oracleQuery e =>
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ e hcl henv]
            | binary _ e₁ e₂ =>
                simp only [ClosedAt, Bool.and_eq_true] at hcl
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ e₁ hcl.1 henv]
                rcases evalOW fuel' O env₂ e₁ with _ | ⟨v₁, r₁, q₁⟩; · rfl
                dsimp only; split
                · rename_i hr₁; rw [ihE (by omega) k O env₁ env₂ e₂ hcl.2 henv]
                · rfl
            | ite c t f =>
                simp only [ClosedAt, Bool.and_eq_true] at hcl
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ c hcl.1.1 henv]
                rcases evalOW fuel' O env₂ c with _ | ⟨vc, r₁, q₁⟩; · rfl
                dsimp only; split
                · rename_i hr₁
                  have hbr : ClosedAt k (if isTrueHead vc then t else f) = true := by
                    split_ifs <;> [exact hcl.1.2; exact hcl.2]
                  rw [ihE (by omega) k O env₁ env₂ _ hbr henv]
                · rfl
            | letE vE body =>
                simp only [ClosedAt, Bool.and_eq_true] at hcl
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ vE hcl.1 henv]
                rcases evalOW fuel' O env₂ vE with _ | ⟨val, r₁, q₁⟩; · rfl
                dsimp only; split
                · rename_i hr₁
                  rw [ihE (by omega) (k + 1) O (val :: env₁) (val :: env₂) body hcl.2 (by simp [henv])]
                · rfl
            | loopBits xsE initE step =>
                simp only [ClosedAt, Bool.and_eq_true] at hcl
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ xsE hcl.1.1 henv]
                rcases evalOW fuel' O env₂ xsE with _ | ⟨xs, r₁, q₁⟩; · rfl
                dsimp only; split; swap; · rfl
                rename_i hr₁; rw [ihE (by omega) k O env₁ env₂ initE hcl.1.2 henv]
                rcases evalOW r₁ O env₂ initE with _ | ⟨acc₀, r₂, q₂⟩; · rfl
                dsimp only; split
                · rename_i hr₂; rw [ihL (by omega) k O env₁ env₂ step xs acc₀ hcl.2 henv]
                · rfl
            | simProg cE aE bE =>
                simp only [ClosedAt, Bool.and_eq_true] at hcl
                simp only [evalOW, ihE (Nat.lt_succ_self fuel') k O env₁ env₂ cE hcl.1.1 henv]
                rcases evalOW fuel' O env₂ cE with _ | ⟨c, r₁, q₁⟩; · rfl
                dsimp only; split; swap; · rfl
                rename_i hr₁; rw [ihE (by omega) k O env₁ env₂ aE hcl.1.2 henv]
                rcases evalOW r₁ O env₂ aE with _ | ⟨a, r₂, q₂⟩; · rfl
                dsimp only; split
                · rename_i hr₂; rw [ihE (by omega) k O env₁ env₂ bE hcl.2 henv]
                · rfl
      · intro k O env₁ env₂ step xs acc hcl henv
        cases xs with
        | nil => simp [evalLoop]
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop]
            | succ fuel' =>
                have henv' : ([b] :: acc :: env₁).take (k + 2) = ([b] :: acc :: env₂).take (k + 2) := by simp [henv]
                simp only [evalLoop, (ih fuel' (Nat.lt_succ_self fuel')).1 (k + 2) O _ _ step hcl henv']
                rcases evalOW fuel' O ([b] :: acc :: env₂) step with _ | ⟨acc', r₁, q₁⟩; · rfl
                dsimp only; split
                · rename_i hr₁; rw [(ih r₁ (by omega)).2 k O env₁ env₂ step rest acc' hcl henv]
                · rfl

/-- A `Closed1` program evaluates identically on `v :: env` and on `[v]`. -/
theorem evalOW_closed1 {fuel : Nat} {O : Lang} {v : Word} {env : List Word} {p : OWProg}
    (hcl : Closed1 p = true) :
    evalOW fuel O (v :: env) p = evalOW fuel O [v] p :=
  (evalOW_and_loop_closedAt fuel).1 1 O (v :: env) [v] p hcl rfl

/-- Generalized `loopBits` fold runner carrying a step invariant `Inv acc`. -/
theorem evalLoop_foldl_inv {O : Lang} {env : List Word} {step : OWProg}
    (stepFn : Word → Bool → Word) (Inv : Word → Prop) (B : Nat)
    (hstep : ∀ (b : Bool) (acc : Word), Inv acc →
      Inv (stepFn acc b) ∧
      ∃ r, evalOW B O ([b] :: acc :: env) step = some (stepFn acc b, r, [])) :
    ∀ (xs acc : Word), Inv acc →
      Inv (xs.foldl stepFn acc) ∧
      ∃ r, evalLoop (xs.length * (B + 1)) O env step xs acc =
        some (xs.foldl stepFn acc, r, [])
  | [], acc, hinv => ⟨hinv, 0, by simp [evalLoop]⟩
  | b :: rest, acc, hinv => by
      obtain ⟨hinv', r₁, hr₁⟩ := hstep b acc hinv
      have hr₁_le := evalOW_fuel_le hr₁
      obtain ⟨hinv_end, r₂, hr₂⟩ :=
        evalLoop_foldl_inv stepFn Inv B hstep rest (stepFn acc b) hinv'
      have hfuel : (b :: rest).length * (B + 1) = (B + rest.length * (B + 1)) + 1 := by
        simp [Nat.succ_mul]; omega
      refine ⟨by simpa using hinv_end, ?_⟩
      rw [hfuel]
      have h1 := evalOW_fuel_mono (fuel' := B + rest.length * (B + 1)) (by omega) hr₁
      rw [show r₁ + (B + rest.length * (B + 1) - B) = r₁ + rest.length * (B + 1) by omega] at h1
      have h2 := evalLoop_fuel_mono (fuel' := r₁ + rest.length * (B + 1)) (by omega) hr₂
      refine ⟨r₂ + (r₁ + rest.length * (B + 1) - rest.length * (B + 1)), ?_⟩
      simp only [evalLoop, h1, show r₁ + rest.length * (B + 1) ≤ B + rest.length * (B + 1) by omega,
        ↓reduceDIte, h2, List.nil_append, List.foldl_cons]

/-- Generalized `loopBits` fold runner for oracle-free loop bodies with uniform per-step fuel `B`. -/
theorem evalLoop_foldl_bound {O : Lang} {env : List Word} {step : OWProg}
    (stepFn : Word → Bool → Word) (B : Nat)
    (hstep : ∀ (b : Bool) (acc : Word),
      ∃ r, evalOW B O ([b] :: acc :: env) step = some (stepFn acc b, r, []))
    (xs acc : Word) :
    ∃ r, evalLoop (xs.length * (B + 1)) O env step xs acc =
      some (xs.foldl stepFn acc, r, []) :=
  (evalLoop_foldl_inv stepFn (fun _ => True) B
    (fun b a _ => ⟨trivial, hstep b a⟩) xs acc trivial).2

/-- Syntactic oracle inlining: replaces every `oracleQuery q` in `p` with
`.letE (inlineOracle sub q) sub`. -/
def inlineOracle (sub : OWProg) : OWProg → OWProg
  | .var idx => .var idx
  | .const w => .const w
  | .unary op e => .unary op (inlineOracle sub e)
  | .binary op e₁ e₂ => .binary op (inlineOracle sub e₁) (inlineOracle sub e₂)
  | .ite c t f => .ite (inlineOracle sub c) (inlineOracle sub t) (inlineOracle sub f)
  | .letE v body => .letE (inlineOracle sub v) (inlineOracle sub body)
  | .loopBits xs init step =>
      .loopBits (inlineOracle sub xs) (inlineOracle sub init) (inlineOracle sub step)
  | .oracleQuery q => .letE (inlineOracle sub q) sub
  | .simProg c a b => .simProg (inlineOracle sub c) (inlineOracle sub a) (inlineOracle sub b)

/-- `inlineOracle` preserves `ClosedAt k` whenever `sub` is `Closed1`. -/
theorem closedAt_inlineOracle {sub : OWProg} (hsub : Closed1 sub = true) :
    ∀ {k : Nat} (p : OWProg), ClosedAt k p = true → ClosedAt k (inlineOracle sub p) = true
  | _, .var _, h => h
  | _, .const _, _ => rfl
  | _, .unary _ e, h => closedAt_inlineOracle hsub e h
  | _, .binary _ e₁ e₂, h => by
      simp only [ClosedAt, Bool.and_eq_true, inlineOracle] at h ⊢
      exact ⟨closedAt_inlineOracle hsub e₁ h.1, closedAt_inlineOracle hsub e₂ h.2⟩
  | _, .ite c t f, h | _, .simProg c t f, h => by
      simp only [ClosedAt, Bool.and_eq_true, inlineOracle] at h ⊢
      exact ⟨⟨closedAt_inlineOracle hsub c h.1.1, closedAt_inlineOracle hsub t h.1.2⟩,
        closedAt_inlineOracle hsub f h.2⟩
  | _, .letE v body, h => by
      simp only [ClosedAt, Bool.and_eq_true, inlineOracle] at h ⊢
      exact ⟨closedAt_inlineOracle hsub v h.1, closedAt_inlineOracle hsub body h.2⟩
  | _, .loopBits xs init step, h => by
      simp only [ClosedAt, Bool.and_eq_true, inlineOracle] at h ⊢
      exact ⟨⟨closedAt_inlineOracle hsub xs h.1.1, closedAt_inlineOracle hsub init h.1.2⟩,
        closedAt_inlineOracle hsub step h.2⟩
  | _, .oracleQuery q, h => by
      simp only [ClosedAt, Bool.and_eq_true, inlineOracle] at h ⊢
      exact ⟨closedAt_inlineOracle hsub q h, closedAt_mono (by omega) sub hsub⟩

/-- `inlineOracle` produces an `OracleFree` program whenever `sub` is `OracleFree`. -/
theorem oracleFree_inlineOracle {sub : OWProg} (hsub : OracleFree sub = true) :
    ∀ (p : OWProg), OracleFree (inlineOracle sub p) = true
  | .var _ | .const _ => rfl
  | .unary _ e => oracleFree_inlineOracle hsub e
  | .binary _ e₁ e₂ | .letE e₁ e₂ => by
      simp [OracleFree, inlineOracle, oracleFree_inlineOracle hsub e₁, oracleFree_inlineOracle hsub e₂]
  | .ite c t f | .loopBits c t f | .simProg c t f => by
      simp [OracleFree, inlineOracle, oracleFree_inlineOracle hsub c,
        oracleFree_inlineOracle hsub t, oracleFree_inlineOracle hsub f]
  | .oracleQuery q => by simp [OracleFree, inlineOracle, oracleFree_inlineOracle hsub q, hsub]

/-- General oracle-querying step runner for `.binary`. -/
theorem runQ_binary {t₁ t₂ : Nat} {O : Lang} {env : List Word} {e₁ e₂ : OWProg}
    {v₁ v₂ : Word} {r₁ r₂ : Nat} {q₁ q₂ : List Word} (op : BinOp)
    (h₁ : evalOW t₁ O env e₁ = some (v₁, r₁, q₁))
    (h₂ : evalOW t₂ O env e₂ = some (v₂, r₂, q₂)) :
    ∃ r, evalOW (t₁ + t₂ + binOpCost op v₁ v₂ + 1) O env (.binary op e₁ e₂) =
      some (evalBinOp op v₁ v₂, r, q₁ ++ q₂) := by
  have hle₁ := evalOW_fuel_le h₁; set c := binOpCost op v₁ v₂
  have hm1 := evalOW_fuel_mono (fuel' := t₁ + t₂ + c) (by omega) h₁
  rw [show r₁ + (t₁ + t₂ + c - t₁) = r₁ + t₂ + c by omega] at hm1
  have hm2 := evalOW_fuel_mono (fuel' := r₁ + t₂ + c) (by omega) h₂
  refine ⟨r₂ + (r₁ + t₂ + c - t₂) - c, ?_⟩
  simp only [evalOW, hm1, show r₁ + t₂ + c ≤ t₁ + t₂ + c by omega, ↓reduceDIte, hm2]
  simp only [show binOpCost op v₁ v₂ ≤ r₂ + (r₁ + t₂ + c - t₂) by omega, ↓reduceIte]; rfl

/-- General oracle-querying step runner for `.ite`. -/
theorem runQ_ite {tc tb : Nat} {O : Lang} {env : List Word} {c t f : OWProg}
    {vc vb : Word} {r₁ r₂ : Nat} {q₁ q₂ : List Word}
    (hc : evalOW tc O env c = some (vc, r₁, q₁))
    (hb : evalOW tb O env (if isTrueHead vc then t else f) = some (vb, r₂, q₂)) :
    ∃ r, evalOW (tc + tb + 1) O env (.ite c t f) = some (vb, r, q₁ ++ q₂) := by
  have hle₁ := evalOW_fuel_le hc
  have hm1 := evalOW_fuel_mono (fuel' := tc + tb) (by omega) hc
  rw [show r₁ + (tc + tb - tc) = r₁ + tb by omega] at hm1
  have hm2 := evalOW_fuel_mono (fuel' := r₁ + tb) (by omega) hb
  exact ⟨_, by simp only [evalOW, hm1, show r₁ + tb ≤ tc + tb by omega, ↓reduceDIte, hm2]; rfl⟩

/-- General oracle-querying step runner for `.letE`. -/
theorem runQ_letE {tv tb : Nat} {O : Lang} {env : List Word} {vE body : OWProg}
    {val res : Word} {r₁ r₂ : Nat} {q₁ q₂ : List Word}
    (hv : evalOW tv O env vE = some (val, r₁, q₁))
    (hb : evalOW tb O (val :: env) body = some (res, r₂, q₂)) :
    ∃ r, evalOW (tv + tb + 1) O env (.letE vE body) = some (res, r, q₁ ++ q₂) := by
  have hle₁ := evalOW_fuel_le hv
  have hm1 := evalOW_fuel_mono (fuel' := tv + tb) (by omega) hv
  rw [show r₁ + (tv + tb - tv) = r₁ + tb by omega] at hm1
  have hm2 := evalOW_fuel_mono (fuel' := r₁ + tb) (by omega) hb
  exact ⟨_, by simp only [evalOW, hm1, show r₁ + tb ≤ tv + tb by omega, ↓reduceDIte, hm2]; rfl⟩

/-- General oracle-querying step runner for `.loopBits`. -/
theorem runQ_loopBits {tx ti tl : Nat} {O : Lang} {env : List Word} {xsE initE step : OWProg}
    {xs acc₀ res : Word} {r₁ r₂ r₃ : Nat} {q₁ q₂ q₃ : List Word}
    (hx : evalOW tx O env xsE = some (xs, r₁, q₁))
    (hi : evalOW ti O env initE = some (acc₀, r₂, q₂))
    (hl : evalLoop tl O env step xs acc₀ = some (res, r₃, q₃)) :
    ∃ r, evalOW (tx + ti + tl + 1) O env (.loopBits xsE initE step) =
      some (res, r, q₁ ++ q₂ ++ q₃) := by
  have hle₁ := evalOW_fuel_le hx; have hle₂ := evalOW_fuel_le hi
  have hm1 := evalOW_fuel_mono (fuel' := tx + ti + tl) (by omega) hx
  rw [show r₁ + (tx + ti + tl - tx) = r₁ + ti + tl by omega] at hm1
  have hm2 := evalOW_fuel_mono (fuel' := r₁ + ti + tl) (by omega) hi
  rw [show r₂ + (r₁ + ti + tl - ti) = r₂ + r₁ + tl by omega] at hm2
  have hm3 := evalLoop_fuel_mono (fuel' := r₂ + r₁ + tl) (by omega) hl
  exact ⟨_, by simp only [evalOW, hm1, show r₁ + ti + tl ≤ tx + ti + tl by omega,
    ↓reduceDIte, hm2, show r₂ + r₁ + tl ≤ tx + ti + tl by omega, hm3]; rfl⟩

/-- General oracle-querying step runner for `.simProg`. -/
theorem runQ_simProg {tc ta tb : Nat} {O : Lang} {env : List Word} {cE aE bE : OWProg}
    {c a bud : Word} {r₁ r₂ r₃ : Nat} {q₁ q₂ q₃ : List Word}
    (hc : evalOW tc O env cE = some (c, r₁, q₁))
    (ha : evalOW ta O env aE = some (a, r₂, q₂))
    (hb : evalOW tb O env bE = some (bud, r₃, q₃)) :
    ∃ r, evalOW (tc + ta + tb + bud.length + 1) O env (.simProg cE aE bE) =
      some (match evalOW bud.length (fun _ => false) [a] (decodeProg (bitsToNat c)) with
        | none => [] | some (res, _, _) => true :: res, r, q₁ ++ q₂ ++ q₃) := by
  have hle₁ := evalOW_fuel_le hc; have hle₂ := evalOW_fuel_le ha; have hle₃ := evalOW_fuel_le hb
  set tot := tc + ta + tb + bud.length
  have hm1 := evalOW_fuel_mono (fuel' := tot) (by omega) hc
  rw [show r₁ + (tot - tc) = r₁ + ta + tb + bud.length by omega] at hm1
  have hm2 := evalOW_fuel_mono (fuel' := r₁ + ta + tb + bud.length) (by omega) ha
  rw [show r₂ + (r₁ + ta + tb + bud.length - ta) = r₂ + r₁ + tb + bud.length by omega] at hm2
  have hm3 := evalOW_fuel_mono (fuel' := r₂ + r₁ + tb + bud.length) (by omega) hb
  rw [show r₃ + (r₂ + r₁ + tb + bud.length - tb) = r₃ + r₂ + r₁ + bud.length by omega] at hm3
  refine ⟨r₃ + r₂ + r₁ + bud.length - bud.length, ?_⟩
  simp only [evalOW, hm1, show r₁ + ta + tb + bud.length ≤ tot by omega, ↓reduceDIte,
    hm2, show r₂ + r₁ + tb + bud.length ≤ tot by omega, hm3]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]

/-- General oracle-querying step runner for one `evalLoop` iteration. -/
theorem runQ_evalLoop_cons {t₁ t₂ : Nat} {O : Lang} {env : List Word} {step : OWProg}
    {b : Bool} {rest acc acc' res : Word} {r₁ r₂ : Nat} {q₁ q₂ : List Word}
    (h₁ : evalOW t₁ O ([b] :: acc :: env) step = some (acc', r₁, q₁))
    (h₂ : evalLoop t₂ O env step rest acc' = some (res, r₂, q₂)) :
    ∃ r, evalLoop (t₁ + t₂ + 1) O env step (b :: rest) acc = some (res, r, q₁ ++ q₂) := by
  have hle₁ := evalOW_fuel_le h₁
  have hm1 := evalOW_fuel_mono (fuel' := t₁ + t₂) (by omega) h₁
  rw [show r₁ + (t₁ + t₂ - t₁) = r₁ + t₂ by omega] at hm1
  have hm2 := evalLoop_fuel_mono (fuel' := r₁ + t₂) (by omega) h₂
  exact ⟨_, by simp only [evalLoop, hm1, show r₁ + t₂ ≤ t₁ + t₂ by omega, ↓reduceDIte, hm2]; rfl⟩

/-- Soundness and explicit step-overhead theorem for `inlineOracle`: replacing every oracle
call to `B` by `sub` (computing `[B w]` relative to `C` in `S` steps for `|w| ≤ M`) simulates
`p^B` relative to `C` with multiplicative step overhead `S + 4`. -/
theorem evalOW_and_loop_inlineOracle (B C : Lang) (sub : OWProg) (hsub : Closed1 sub = true)
    (M S : Nat)
    (hsub_run : ∀ w : Word, w.length ≤ M →
      ∃ r q, evalOW S C [w] sub = some ([B w], r, q)) (fuel : Nat) :
    (∀ env p v r q, evalOW fuel B env p = some (v, r, q) →
      (∀ w ∈ q, w.length ≤ M) →
      ∃ r' q', evalOW ((fuel - r) * (S + 4) + 1) C env (inlineOracle sub p) =
        some (v, r', q')) ∧
    (∀ env step xs acc v r q, evalLoop fuel B env step xs acc = some (v, r, q) →
      (∀ w ∈ q, w.length ≤ M) →
      ∃ r' q', evalLoop ((fuel - r) * (S + 4) + 1) C env (inlineOracle sub step) xs acc =
        some (v, r', q')) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro env p v r q hev hM
        cases fuel with
        | zero => simp [evalOW] at hev
        | succ fuel' =>
            have ihE := fun {m} (hm : m < fuel' + 1) => (ih m hm).1
            have ihL := fun {m} (hm : m < fuel' + 1) => (ih m hm).2
            cases p with
            | var _ =>
                simp [evalOW] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                rw [show fuel' + 1 - fuel' = 1 by omega, Nat.one_mul]
                exact ⟨S + 4, [], by simp [inlineOracle, evalOW]⟩
            | const w =>
                simp only [evalOW] at hev; split at hev <;> simp at hev
                rename_i hle; rcases hev with ⟨rfl, rfl, rfl⟩
                have hge : w.length + 1 ≤ (fuel' + 1 - (fuel' - w.length)) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - (fuel' - w.length) = w.length + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge (by simp [evalOW] :
                  evalOW (w.length + 1) C env (.const w) = some (w, 0, []))⟩
            | unary op e =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp [h1] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₁ := evalOW_fuel_le h1
                obtain ⟨r', q', hr'⟩ := ihE (Nat.lt_succ_self fuel') env e v₁ r₁ q₁ h1 hM
                have hge : (fuel' - r₁) * (S + 4) + 1 + 1 ≤ (fuel' + 1 - r₁) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₁ = (fuel' - r₁) + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge (by simp [evalOW, hr'] :
                  evalOW ((fuel' - r₁) * (S + 4) + 1 + 1) C env (.unary op (inlineOracle sub e)) =
                    some (evalUnaryOp op v₁, r', q'))⟩
            | oracleQuery e =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env e with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp [h1] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₁ := evalOW_fuel_le h1
                obtain ⟨r', q', hr'⟩ := ihE (Nat.lt_succ_self fuel') env e v₁ r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨rs, qs, hrs⟩ := hsub_run v₁ (hM v₁ (by simp))
                have hrs' : evalOW S C (v₁ :: env) sub = some ([B v₁], rs, qs) := by rw [evalOW_closed1 hsub]; exact hrs
                obtain ⟨r0, hr0⟩ := runQ_letE hr' hrs'
                have hge : (fuel' - r₁) * (S + 4) + 1 + S + 1 ≤ (fuel' + 1 - r₁) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₁ = (fuel' - r₁) + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
            | binary op e₁ e₂ =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env e₁ with _ | ⟨v₁, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ B env e₂ with _ | ⟨v₂, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev <;> simp at hev
                rename_i hcost; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₂ := evalOW_fuel_le h2
                have hlt : fuel' < fuel' + 1 := Nat.lt_succ_self fuel'
                obtain ⟨r'₁, q'₁, h'₁⟩ := ihE hlt env e₁ v₁ r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ := ihE (by omega) env e₂ v₂ r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r0, hr0⟩ := runQ_binary op h'₁ h'₂
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) + binOpCost op v₁ v₂ + 1 ≤
                    (fuel' + 1 - (r₂ - binOpCost op v₁ v₂)) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - (r₂ - binOpCost op v₁ v₂) =
                    (fuel' - r₁) + (r₁ - r₂) + binOpCost op v₁ v₂ + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
            | ite c t f =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env c with _ | ⟨vc, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ B env (if isTrueHead vc then t else f) with _ | ⟨vb, r₂, q₂⟩
                · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₂ := evalOW_fuel_le h2
                obtain ⟨r'₁, q'₁, h'₁⟩ := ihE (by omega) env c vc r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ := ihE (by omega) env _ vb r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                have hbr : inlineOracle sub (if isTrueHead vc then t else f) =
                    if isTrueHead vc then inlineOracle sub t else inlineOracle sub f := by split_ifs <;> rfl
                rw [hbr] at h'₂; obtain ⟨r0, hr0⟩ := runQ_ite h'₁ h'₂
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) + 1 ≤
                    (fuel' + 1 - r₂) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₂ = (fuel' - r₁) + (r₁ - r₂) + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
            | letE vE body =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env vE with _ | ⟨val, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ B (val :: env) body with _ | ⟨vb, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₂ := evalOW_fuel_le h2
                obtain ⟨r'₁, q'₁, h'₁⟩ := ihE (by omega) env vE val r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ := ihE (by omega) (val :: env) body vb r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r0, hr0⟩ := runQ_letE h'₁ h'₂
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) + 1 ≤
                    (fuel' + 1 - r₂) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₂ = (fuel' - r₁) + (r₁ - r₂) + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
            | loopBits xsE initE step =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env xsE with _ | ⟨xs, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ B env initE with _ | ⟨acc₀, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalLoop r₂ B env step xs acc₀ with _ | ⟨res, r₃, q₃⟩; · simp [h3] at hev
                simp [h3] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hr₂' := evalOW_fuel_le h2; have hr₃ := evalLoop_fuel_le h3
                obtain ⟨r'₁, q'₁, h'₁⟩ := ihE (by omega) env xsE xs r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ := ihE (by omega) env initE acc₀ r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₃, q'₃, h'₃⟩ := ihL (by omega) env step xs acc₀ res r₃ q₃ h3 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r0, hr0⟩ := runQ_loopBits h'₁ h'₂ h'₃
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) +
                    ((r₂ - r₃) * (S + 4) + 1) + 1 ≤ (fuel' + 1 - r₃) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₃ = (fuel' - r₁) + (r₁ - r₂) + (r₂ - r₃) + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
            | simProg cE aE bE =>
                simp only [evalOW] at hev
                rcases h1 : evalOW fuel' B env cE with _ | ⟨c, r₁, q₁⟩; · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalOW r₁ B env aE with _ | ⟨a, r₂, q₂⟩; · simp [h2] at hev
                simp only [h2] at hev; split at hev; swap; · simp at hev
                rename_i hr₂
                rcases h3 : evalOW r₂ B env bE with _ | ⟨bud, r₃, q₃⟩; · simp [h3] at hev
                simp only [h3] at hev; split at hev <;> simp at hev
                rename_i h3'; rcases h3' with ⟨hb, hr₃⟩; rcases hev with ⟨rfl, rfl, rfl⟩
                have hr₂' := evalOW_fuel_le h2; have hr₃' := evalOW_fuel_le h3
                obtain ⟨r'₁, q'₁, h'₁⟩ := ihE (by omega) env cE c r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ := ihE (by omega) env aE a r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₃, q'₃, h'₃⟩ := ihE (by omega) env bE bud r₃ q₃ h3 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r0, hr0⟩ := runQ_simProg h'₁ h'₂ h'₃
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) +
                    ((r₂ - r₃) * (S + 4) + 1) + bud.length + 1 ≤
                    (fuel' + 1 - (r₃ - bud.length)) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - (r₃ - bud.length) =
                    (fuel' - r₁) + (r₁ - r₂) + (r₂ - r₃) + bud.length + 1 by omega]; nlinarith
                exact ⟨_, _, evalOW_fuel_mono hge hr0⟩
      · intro env step xs acc v r q hev hM
        cases xs with
        | nil => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨1, [], by simp [evalLoop]⟩
        | cons b rest =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ fuel' =>
                simp only [evalLoop] at hev
                rcases h1 : evalOW fuel' B ([b] :: acc :: env) step with _ | ⟨acc', r₁, q₁⟩
                · simp [h1] at hev
                simp only [h1] at hev; split at hev; swap; · simp at hev
                rename_i hr₁
                rcases h2 : evalLoop r₁ B env step rest acc' with _ | ⟨res, r₂, q₂⟩; · simp [h2] at hev
                simp [h2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩; have hr₂ := evalLoop_fuel_le h2
                obtain ⟨r'₁, q'₁, h'₁⟩ :=
                  (ih fuel' (Nat.lt_succ_self fuel')).1 _ step acc' r₁ q₁ h1 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r'₂, q'₂, h'₂⟩ :=
                  (ih r₁ (by omega)).2 env step rest acc' res r₂ q₂ h2 (fun w hw => hM w (by simp [hw]))
                obtain ⟨r0, hr0⟩ := runQ_evalLoop_cons h'₁ h'₂
                have hge : ((fuel' - r₁) * (S + 4) + 1) + ((r₁ - r₂) * (S + 4) + 1) + 1 ≤
                    (fuel' + 1 - r₂) * (S + 4) + 1 := by
                  rw [show fuel' + 1 - r₂ = (fuel' - r₁) + (r₁ - r₂) + 1 by omega]; nlinarith
                exact ⟨_, _, evalLoop_fuel_mono hge hr0⟩

/-! ## Section 3: Concrete Complexity Classes `PolyFn`, `InP`, `InNP`, and `InE` -/

/-- Convenience inequality: `(n + 1) ^ a ≤ (n + 1) ^ b` for `a ≤ b`. -/
theorem succ_pow_le_succ_pow {n a b : Nat} (h : a ≤ b) : (n + 1) ^ a ≤ (n + 1) ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos n) h

/-- Every polynomial `c * (n + 1) ^ k` is dominated by `2 ^ (C * (n + 1))` for a uniform `C`. -/
theorem exists_exp_dominating_poly (c k : Nat) :
    ∃ C : Nat, ∀ n : Nat, c * (n + 1) ^ k ≤ 2 ^ (C * (n + 1)) := by
  refine ⟨c + k + 1, fun n => ?_⟩
  have h1 : n + 1 ≤ 2 ^ (n + 1) := by have := Nat.lt_two_pow_self (n := n + 1); omega
  have h2 : c ≤ 2 ^ c := by have := Nat.lt_two_pow_self (n := c); omega
  have hpow : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul 2 (n + 1) k).symm
      _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
  calc c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ (k * (n + 1)) := Nat.mul_le_mul h2 hpow
    _ = 2 ^ (c + k * (n + 1)) := (Nat.pow_add 2 c (k * (n + 1))).symm
    _ ≤ 2 ^ ((c + k + 1) * (n + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith

/-- Polynomial composition envelope: `c₁ * (c₂ * (n + 1)^k₂ + 1)^k₁ ≤ C * (n + 1)^(k₁ * k₂)`. -/
theorem poly_comp_envelope (c₁ k₁ c₂ k₂ n : Nat) :
    c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ ≤ c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₁ * k₂) := by
  have hpos : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow k₂ (n + 1) (Nat.succ_pos n)
  have hbase : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by nlinarith
  calc c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁
      ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = c₁ * ((c₂ + 1) ^ k₁ * ((n + 1) ^ k₂) ^ k₁) := by rw [Nat.mul_pow]
    _ = c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₁ * k₂) := by
        rw [← Nat.pow_mul, Nat.mul_comm k₂ k₁, Nat.mul_assoc]

/-- Monotonicity wrapper for oracle-free `evalOW` existence judgments. -/
theorem run_mono {t t' : Nat} {O : Lang} {env : List Word} {p : OWProg} {v : Word}
    (hle : t ≤ t') (h : ∃ r, evalOW t O env p = some (v, r, [])) :
    ∃ r, evalOW t' O env p = some (v, r, []) :=
  let ⟨_, hr⟩ := h; ⟨_, evalOW_fuel_mono hle hr⟩

/-- `1`-step runner for `.var idx`. -/
theorem run_var (O : Lang) (env : List Word) (idx : Nat) :
    ∃ r, evalOW 1 O env (.var idx) = some (env[idx]?.getD [], r, []) :=
  ⟨0, by simp [evalOW]⟩

/-- `(w.length + 1)`-step runner for `.const w`. -/
theorem run_const (O : Lang) (env : List Word) (w : Word) :
    ∃ r, evalOW (w.length + 1) O env (.const w) = some (w, r, []) :=
  ⟨0, by simp [evalOW]⟩

/-- Step runner for `.unary op e`. -/
theorem run_unary {t : Nat} {O : Lang} {env : List Word} {e : OWProg} {v : Word} (op : UnaryOp)
    (h : ∃ r, evalOW t O env e = some (v, r, [])) :
    ∃ r, evalOW (t + 1) O env (.unary op e) = some (evalUnaryOp op v, r, []) :=
  let ⟨r, hr⟩ := h; ⟨r, by simp [evalOW, hr]⟩

/-- Step runner for `.binary op e₁ e₂`. -/
theorem run_binary {t₁ t₂ : Nat} {O : Lang} {env : List Word} {e₁ e₂ : OWProg} {v₁ v₂ : Word}
    (op : BinOp) (h₁ : ∃ r, evalOW t₁ O env e₁ = some (v₁, r, []))
    (h₂ : ∃ r, evalOW t₂ O env e₂ = some (v₂, r, [])) :
    ∃ r, evalOW (t₁ + t₂ + binOpCost op v₁ v₂ + 1) O env (.binary op e₁ e₂) =
      some (evalBinOp op v₁ v₂, r, []) :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; by simpa using runQ_binary op hr₁ hr₂

/-- Step runner for `.ite c t f`. -/
theorem run_ite {tc tb : Nat} {O : Lang} {env : List Word} {c t f : OWProg} {vc vb : Word}
    (hc : ∃ r, evalOW tc O env c = some (vc, r, []))
    (hb : ∃ r, evalOW tb O env (if isTrueHead vc then t else f) = some (vb, r, [])) :
    ∃ r, evalOW (tc + tb + 1) O env (.ite c t f) = some (vb, r, []) :=
  let ⟨_, hr₁⟩ := hc; let ⟨_, hr₂⟩ := hb; by simpa using runQ_ite hr₁ hr₂

/-- Step runner for `.letE vE body`. -/
theorem run_letE {tv tb : Nat} {O : Lang} {env : List Word} {vE body : OWProg} {val res : Word}
    (hv : ∃ r, evalOW tv O env vE = some (val, r, []))
    (hb : ∃ r, evalOW tb O (val :: env) body = some (res, r, [])) :
    ∃ r, evalOW (tv + tb + 1) O env (.letE vE body) = some (res, r, []) :=
  let ⟨_, hr₁⟩ := hv; let ⟨_, hr₂⟩ := hb; by simpa using runQ_letE hr₁ hr₂

/-- Step runner for `.loopBits xsE initE step`. -/
theorem run_loopBits {tx ti tl : Nat} {O : Lang} {env : List Word} {xsE initE step : OWProg}
    {xs acc₀ res : Word}
    (hx : ∃ r, evalOW tx O env xsE = some (xs, r, []))
    (hi : ∃ r, evalOW ti O env initE = some (acc₀, r, []))
    (hl : ∃ r, evalLoop tl O env step xs acc₀ = some (res, r, [])) :
    ∃ r, evalOW (tx + ti + tl + 1) O env (.loopBits xsE initE step) = some (res, r, []) :=
  let ⟨_, hr₁⟩ := hx; let ⟨_, hr₂⟩ := hi; let ⟨_, hr₃⟩ := hl; by simpa using runQ_loopBits hr₁ hr₂ hr₃

/-- Step runner for `.simProg cE aE bE`. -/
theorem run_simProg {tc ta tb : Nat} {O : Lang} {env : List Word} {cE aE bE : OWProg}
    {c a bud : Word}
    (hc : ∃ r, evalOW tc O env cE = some (c, r, []))
    (ha : ∃ r, evalOW ta O env aE = some (a, r, []))
    (hb : ∃ r, evalOW tb O env bE = some (bud, r, [])) :
    ∃ r, evalOW (tc + ta + tb + bud.length + 1) O env (.simProg cE aE bE) =
      some (match evalOW bud.length (fun _ => false) [a] (decodeProg (bitsToNat c)) with
        | none => [] | some (res, _, _) => true :: res, r, []) :=
  let ⟨_, hr₁⟩ := hc; let ⟨_, hr₂⟩ := ha; let ⟨_, hr₃⟩ := hb; by simpa using runQ_simProg hr₁ hr₂ hr₃

/-- Concrete polynomial-time oracle-free `OWProg` transducer witness for `f : Word → Word`. -/
structure PolyTimeWitness (f : Word → Word) where
  -- Finite `OWProg` program implementing `f`.
  prog : OWProg
  -- Leading polynomial coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  -- Syntactic oracle-freeness certificate.
  oracleFree : OracleFree prog = true
  -- Syntactic single-argument closedness certificate.
  closed1 : Closed1 prog = true
  -- Exact fueled correctness within `coeff * (|x| + 1) ^ deg` steps.
  spec : ∀ x : Word, ∃ r,
    evalOW (coeff * (x.length + 1) ^ deg) (fun _ => false) [x] prog = some (f x, r, [])

/-- Uniform polynomial-time word computability (`FP`) over `OWProg`. -/
def PolyFn (f : Word → Word) : Prop := Nonempty (PolyTimeWitness f)

/-- Extensionality for `PolyFn`. -/
theorem polyFn_of_eq {f g : Word → Word} (hf : PolyFn f) (heq : ∀ x, f x = g x) : PolyFn g :=
  let ⟨w⟩ := hf
  ⟨⟨w.prog, w.coeff, w.deg, w.oracleFree, w.closed1, fun x => by simpa [heq x] using w.spec x⟩⟩

/-- Every `PolyFn` obeys an explicit polynomial output-length bound. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff + 1, max w.deg 1, fun x => ?_⟩
  obtain ⟨r, hr⟩ := w.spec x
  obtain ⟨_, hlen, _⟩ := evalOW_bounds hr; simp only [envMax_singleton] at hlen
  have h1 : x.length + 1 ≤ (x.length + 1) ^ max w.deg 1 := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := max w.deg 1) (Nat.le_max_right _ _)
  have h2 : w.coeff * (x.length + 1) ^ w.deg ≤ w.coeff * (x.length + 1) ^ max w.deg 1 :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _))
  have : (f x).length ≤ x.length + w.coeff * (x.length + 1) ^ w.deg := by omega
  nlinarith

/-- Identity function `x ↦ x` is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨⟨.var 0, 1, 0, rfl, rfl, fun x => run_var _ [x] 0⟩⟩

/-- Every constant function `x ↦ w` is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) :=
  ⟨⟨.const w, w.length + 1, 0, rfl, rfl, fun x => by simpa using run_const _ [x] w⟩⟩

/-- Closure of `PolyFn` under any unary primitive `op : UnaryOp`. -/
theorem polyFn_unary (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨w⟩
  refine ⟨⟨.unary op w.prog, w.coeff + 1, w.deg, w.oracleFree, w.closed1, fun x => ?_⟩⟩
  have h1 := Nat.one_le_pow w.deg (x.length + 1) (Nat.succ_pos _)
  exact run_mono (by nlinarith) (run_unary op (w.spec x))

/-- `consBit` closure for `PolyFn`. -/
theorem polyFn_consBit (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) := polyFn_unary (.consBit b) hf
/-- `headBit` closure for `PolyFn`. -/
theorem polyFn_headBit {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  polyFn_of_eq (polyFn_unary .headBit hf) fun x => by cases f x <;> rfl
/-- `tailW` closure for `PolyFn`. -/
theorem polyFn_tailW {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => (f x).tail) := polyFn_unary .tailW hf
/-- `isNil` closure for `PolyFn`. -/
theorem polyFn_isNil {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [(f x).isEmpty]) := polyFn_unary .isNil hf
/-- `fstWord` closure for `PolyFn`. -/
theorem polyFn_fst {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => fstWord (f x)) := polyFn_unary .fstW hf
/-- `sndWord` closure for `PolyFn`. -/
theorem polyFn_snd {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => sndWord (f x)) := polyFn_unary .sndW hf

/-- Closure of `PolyFn` under any binary primitive `op : BinOp`. -/
theorem polyFn_binary (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let d := max (max wf.deg wg.deg) 1
  let C := 3 * wf.coeff + 2 * wg.coeff + 4
  refine ⟨⟨.binary op wf.prog wg.prog, C, d, by simp [OracleFree, wf.oracleFree, wg.oracleFree],
    by simp [Closed1, ClosedAt, wf.closed1, wg.closed1], fun x => ?_⟩⟩
  obtain ⟨r₁, hr₁⟩ := wf.spec x; obtain ⟨r₂, hr₂⟩ := wg.spec x
  obtain ⟨_, hlen₁, _⟩ := evalOW_bounds hr₁; obtain ⟨_, hlen₂, _⟩ := evalOW_bounds hr₂
  simp only [envMax_singleton] at hlen₁ hlen₂
  have hcost : binOpCost op (f x) (g x) ≤ 2 * (f x).length + (g x).length := by
    cases op with
    | eqWord => simp [binOpCost]
    | appendW => simp [binOpCost]; omega
    | pairW => simp [binOpCost]
  have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hx : x.length + 1 ≤ (x.length + 1) ^ d := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := d) (Nat.le_max_right _ _)
  have ht1 : wf.coeff * (x.length + 1) ^ wf.deg ≤ wf.coeff * (x.length + 1) ^ d :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have ht2 : wg.coeff * (x.length + 1) ^ wg.deg ≤ wg.coeff * (x.length + 1) ^ d :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hf0 : (f x).length ≤ x.length + wf.coeff * (x.length + 1) ^ wf.deg := by omega
  have hg0 : (g x).length ≤ x.length + wg.coeff * (x.length + 1) ^ wg.deg := by omega
  have hfl : (f x).length ≤ (wf.coeff + 1) * (x.length + 1) ^ d := by nlinarith
  have hgl : (g x).length ≤ (wg.coeff + 1) * (x.length + 1) ^ d := by nlinarith
  exact run_mono (by dsimp only [C]; nlinarith) (run_binary op ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩)

/-- Equality test closure for `PolyFn`. -/
theorem polyFn_eqWord {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) := polyFn_binary .eqWord hf hg
/-- Word concatenation closure for `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := polyFn_binary .appendW hf hg
/-- Self-delimiting pair closure for `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := polyFn_binary .pairW hf hg

/-- Conditional branching closure for `PolyFn`. -/
theorem polyFn_ite {c t f : Word → Word} (hc : PolyFn c) (ht : PolyFn t) (hf : PolyFn f) :
    PolyFn (fun x => if isTrueHead (c x) then t x else f x) := by
  rcases hc with ⟨wc⟩; rcases ht with ⟨wt⟩; rcases hf with ⟨wf⟩
  let d := max wc.deg (max wt.deg wf.deg)
  let C := wc.coeff + wt.coeff + wf.coeff + 1
  refine ⟨⟨.ite wc.prog wt.prog wf.prog, C, d,
    by simp [OracleFree, wc.oracleFree, wt.oracleFree, wf.oracleFree],
    by simp [Closed1, ClosedAt, wc.closed1, wt.closed1, wf.closed1], fun x => ?_⟩⟩
  have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := Nat.mul_le_mul_left wc.coeff
    (succ_pow_le_succ_pow (n := x.length) (b := d) (Nat.le_max_left wc.deg (max wt.deg wf.deg)))
  have h2 := Nat.mul_le_mul_left wt.coeff
    (succ_pow_le_succ_pow (n := x.length) (b := d)
      (Nat.le_trans (Nat.le_max_left wt.deg wf.deg) (Nat.le_max_right wc.deg _)))
  have h3 := Nat.mul_le_mul_left wf.coeff
    (succ_pow_le_succ_pow (n := x.length) (b := d)
      (Nat.le_trans (Nat.le_max_right wt.deg wf.deg) (Nat.le_max_right wc.deg _)))
  cases hb : isTrueHead (c x) with
  | true =>
      have hrun := run_ite (f := wf.prog) (wc.spec x) (by simpa [hb] using wt.spec x)
      simp only [↓reduceIte]
      exact run_mono (by dsimp only [C]; nlinarith) hrun
  | false =>
      have hrun := run_ite (t := wt.prog) (wc.spec x) (by simpa [hb] using wf.spec x)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact run_mono (by dsimp only [C]; nlinarith) hrun

/-- Composition closure for `PolyFn`: if `f` and `g` are in `PolyFn`, so is `f ∘ g`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let dg := max wg.deg 1
  let d := max dg (wf.deg * dg)
  let C := wg.coeff + wf.coeff * (wg.coeff + 2) ^ wf.deg + 1
  refine ⟨⟨.letE wg.prog wf.prog, C, d, by simp [OracleFree, wg.oracleFree, wf.oracleFree],
    by simp [Closed1, ClosedAt, wg.closed1, closedAt_mono (by omega : 1 ≤ 2) wf.prog wf.closed1],
    fun x => ?_⟩⟩
  obtain ⟨r₁, hr₁⟩ := wg.spec x; obtain ⟨r₂, hr₂⟩ := wf.spec (g x)
  obtain ⟨_, hlen, _⟩ := evalOW_bounds hr₁; simp only [envMax_singleton] at hlen
  have hr₂' : evalOW (wf.coeff * ((g x).length + 1) ^ wf.deg) (fun _ => false) [g x, x] wf.prog =
      some (f (g x), r₂, []) := by rw [evalOW_closed1 wf.closed1]; exact hr₂
  have hx : x.length + 1 ≤ (x.length + 1) ^ dg := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := dg) (Nat.le_max_right _ _)
  have hg' : wg.coeff * (x.length + 1) ^ wg.deg ≤ wg.coeff * (x.length + 1) ^ dg :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _))
  have hgx0 : (g x).length ≤ x.length + wg.coeff * (x.length + 1) ^ wg.deg := by omega
  have hgx_len : (g x).length ≤ (wg.coeff + 1) * (x.length + 1) ^ dg := by nlinarith
  have htf_le : wf.coeff * ((g x).length + 1) ^ wf.deg ≤
      wf.coeff * (wg.coeff + 2) ^ wf.deg * (x.length + 1) ^ (wf.deg * dg) :=
    Nat.le_trans
      (Nat.mul_le_mul_left wf.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right hgx_len 1) wf.deg))
      (poly_comp_envelope wf.coeff wf.deg (wg.coeff + 1) dg x.length)
  have htg' : wg.coeff * (x.length + 1) ^ wg.deg ≤ wg.coeff * (x.length + 1) ^ d :=
    Nat.mul_le_mul_left _
      (succ_pow_le_succ_pow (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have htf' : wf.coeff * (wg.coeff + 2) ^ wf.deg * (x.length + 1) ^ (wf.deg * dg) ≤
      wf.coeff * (wg.coeff + 2) ^ wf.deg * (x.length + 1) ^ d :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_right _ _))
  have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact run_mono (by dsimp only [C]; nlinarith) (run_letE ⟨r₁, hr₁⟩ ⟨r₂, hr₂'⟩)

/-- General polynomial-time bounded-loop combinator: if `xs`, `init`, and `stepFn` are in
`PolyFn` and `Inv x acc` enforces a polynomial size bound on the accumulator throughout the loop,
then `x ↦ (xs x).foldl (stepFn x) (init x)` is in `PolyFn`. -/
theorem polyFn_boundedLoop {xs init : Word → Word} {stepFn : Word → Word → Bool → Word}
    (hxs : PolyFn xs) (hinit : PolyFn init)
    (hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))))
    (Inv : Word → Word → Prop) (c_s k_s : Nat)
    (hinv_len : ∀ x acc, Inv x acc → acc.length ≤ c_s * (x.length + 1) ^ k_s)
    (hinv_init : ∀ x, Inv x (init x))
    (hinv_step : ∀ x acc b, Inv x acc → Inv x (stepFn x acc b)) :
    PolyFn (fun x => (xs x).foldl (stepFn x) (init x)) := by
  rcases hxs with ⟨wxs⟩; rcases hinit with ⟨wini⟩; rcases hstep with ⟨wst⟩
  let stepProg : OWProg := .letE (.pairE (.var 2) (.pairE (.var 1) (.var 0))) wst.prog
  let p : OWProg := .loopBits wxs.prog wini.prog stepProg
  have hof : OracleFree p = true := by
    simp [p, stepProg, OracleFree, wxs.oracleFree, wini.oracleFree, wst.oracleFree]
  have hcl : Closed1 p = true := by
    have hst : ClosedAt 4 wst.prog = true := closedAt_mono (by omega) wst.prog wst.closed1
    simp [p, stepProg, Closed1, ClosedAt, wxs.closed1, wini.closed1, hst]
  let dxs := max wxs.deg 1
  let ds := max k_s 1
  let Acoeff := 2 * c_s + 4
  let Bdeg := max ds (wst.deg * ds)
  let Bcoeff := wst.coeff * (Acoeff + 1) ^ wst.deg + 4 * c_s + 16
  let dTot := max (dxs + Bdeg) wini.deg
  let Ctot := wxs.coeff + wini.coeff + (wxs.coeff + 1) * (Bcoeff + 1) + 2
  refine ⟨⟨p, Ctot, dTot, hof, hcl, fun x => ?_⟩⟩
  let B := Bcoeff * (x.length + 1) ^ Bdeg
  have hstep_run : ∀ (b : Bool) (acc : Word), Inv x acc →
      Inv x (stepFn x acc b) ∧
      ∃ r, evalOW B (fun _ => false) [[b], acc, x] stepProg = some (stepFn x acc b, r, []) := by
    intro b acc hinv
    refine ⟨hinv_step x acc b hinv, ?_⟩
    let arg := pairWord x (pairWord acc [b])
    have harg_prog := run_binary .pairW (run_var (fun _ => false) [[b], acc, x] 2)
      (run_binary .pairW (run_var (fun _ => false) [[b], acc, x] 1)
        (run_var (fun _ => false) [[b], acc, x] 0))
    obtain ⟨rst, hrst⟩ := wst.spec arg
    have hst_val : evalOW (wst.coeff * (arg.length + 1) ^ wst.deg) (fun _ => false)
        (arg :: [[b], acc, x]) wst.prog = some (stepFn x acc b, rst, []) := by
      rw [evalOW_closed1 wst.closed1]
      have hb : isTrueHead [b] = b := by cases b <;> rfl
      simpa [arg, hb] using hrst
    have hrun := run_letE (by simpa [evalBinOp, arg] using harg_prog) ⟨rst, hst_val⟩
    have hacc_le : acc.length ≤ c_s * (x.length + 1) ^ ds :=
      Nat.le_trans (hinv_len x acc hinv) (Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _)))
    have hx_le : x.length + 1 ≤ (x.length + 1) ^ ds := by
      simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := ds) (Nat.le_max_right _ _)
    have harg_le : arg.length ≤ Acoeff * (x.length + 1) ^ ds := by
      dsimp only [arg, Acoeff]; simp only [pairWord_length, List.length_singleton]; nlinarith
    have hst_le : wst.coeff * (arg.length + 1) ^ wst.deg ≤
        wst.coeff * (Acoeff + 1) ^ wst.deg * (x.length + 1) ^ (wst.deg * ds) :=
      Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right harg_le 1) _))
        (poly_comp_envelope wst.coeff wst.deg Acoeff ds x.length)
    have hp1 : (x.length + 1) ^ (wst.deg * ds) ≤ (x.length + 1) ^ Bdeg :=
      succ_pow_le_succ_pow (Nat.le_max_right _ _)
    have hp2 : (x.length + 1) ^ ds ≤ (x.length + 1) ^ Bdeg :=
      succ_pow_le_succ_pow (Nat.le_max_left _ _)
    have h1B : 1 ≤ (x.length + 1) ^ Bdeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact run_mono (by
      simp only [binOpCost, pairWord_length, List.length_singleton, B, Bcoeff]
      have := Nat.mul_le_mul_left (wst.coeff * (Acoeff + 1) ^ wst.deg) hp1
      nlinarith) hrun
  obtain ⟨_, hl⟩ := evalLoop_foldl_inv (stepFn x) (Inv x) B hstep_run (xs x) (init x) (hinv_init x)
  obtain ⟨rxs, hrxs⟩ := wxs.spec x
  obtain ⟨_, hxsl, _⟩ := evalOW_bounds hrxs; simp only [envMax_singleton] at hxsl
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ dxs := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := dxs) (Nat.le_max_right _ _)
  have hxs_t : wxs.coeff * (x.length + 1) ^ wxs.deg ≤ wxs.coeff * (x.length + 1) ^ dxs :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _))
  have hxs0 : (xs x).length ≤ x.length + wxs.coeff * (x.length + 1) ^ wxs.deg := by omega
  have hxs_len : (xs x).length ≤ (wxs.coeff + 1) * (x.length + 1) ^ dxs := by nlinarith
  have hB1 : B + 1 ≤ (Bcoeff + 1) * (x.length + 1) ^ Bdeg := by
    have := Nat.one_le_pow Bdeg (x.length + 1) (Nat.succ_pos _)
    dsimp only [B]; nlinarith
  have hmul : (xs x).length * (B + 1) ≤ (wxs.coeff + 1) * (Bcoeff + 1) * (x.length + 1) ^ (dxs + Bdeg) := by
    calc (xs x).length * (B + 1)
        ≤ ((wxs.coeff + 1) * (x.length + 1) ^ dxs) * ((Bcoeff + 1) * (x.length + 1) ^ Bdeg) :=
          Nat.mul_le_mul hxs_len hB1
      _ = (wxs.coeff + 1) * (Bcoeff + 1) * (x.length + 1) ^ (dxs + Bdeg) := by
          rw [Nat.pow_add]; ring
  have h1d : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpt1 : (x.length + 1) ^ (dxs + Bdeg) ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_max_left _ _)
  have hpt2 : (x.length + 1) ^ dxs ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hpt3 : (x.length + 1) ^ wini.deg ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_max_right _ _)
  have hrun := run_loopBits ⟨rxs, hrxs⟩ (wini.spec x) hl
  exact run_mono (by
    have := Nat.mul_le_mul_left ((wxs.coeff + 1) * (Bcoeff + 1)) hpt1
    have := Nat.mul_le_mul_left wxs.coeff hpt2
    have := Nat.mul_le_mul_left wini.coeff hpt3
    dsimp only [Ctot]; nlinarith) hrun

/-- Boolean negation closure for `PolyFn` single-bit outputs. -/
theorem polyFn_notBool {f : Lang} (hf : PolyFn (fun x => [f x])) : PolyFn (fun x => [!f x]) :=
  polyFn_of_eq (polyFn_ite hf (polyFn_const [false]) (polyFn_const [true]))
    fun x => by cases f x <;> rfl

/-- Boolean conjunction closure for `PolyFn` single-bit outputs. -/
theorem polyFn_andBool {f g : Lang} (hf : PolyFn (fun x => [f x])) (hg : PolyFn (fun x => [g x])) :
    PolyFn (fun x => [f x && g x]) :=
  polyFn_of_eq (polyFn_ite hf hg (polyFn_const [false])) fun x => by cases f x <;> cases g x <;> rfl

/-- Boolean disjunction closure for `PolyFn` single-bit outputs. -/
theorem polyFn_orBool {f g : Lang} (hf : PolyFn (fun x => [f x])) (hg : PolyFn (fun x => [g x])) :
    PolyFn (fun x => [f x || g x]) :=
  polyFn_of_eq (polyFn_ite hf (polyFn_const [true]) hg) fun x => by cases f x <;> cases g x <;> rfl

/-- Enumerate all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Every word of length `n` belongs to `wordsOfLen n`. -/
theorem mem_wordsOfLen {n : Nat} {w : Word} (h : w.length = n) : w ∈ wordsOfLen n := by
  induction n generalizing w with
  | zero => cases w with | nil => simp [wordsOfLen] | cons _ _ => simp at h
  | succ n ih =>
      cases w with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          cases b <;> simp [wordsOfLen, ih h]

/-- Enumerate all binary words of length strictly less than `N`. -/
def wordsLt : Nat → List Word
  | 0 => []
  | N + 1 => wordsOfLen N ++ wordsLt N

/-- Every word of length `< N` belongs to `wordsLt N`. -/
theorem mem_wordsLt {N : Nat} {w : Word} (h : w.length < N) : w ∈ wordsLt N := by
  induction N with
  | zero => omega
  | succ N ih =>
      simp only [wordsLt, List.mem_append]
      by_cases heq : w.length = N
      · exact Or.inl (mem_wordsOfLen heq)
      · exact Or.inr (ih (by omega))

/-- Patching a `PolyFn` on any finite list of inputs preserves `PolyFn`. -/
theorem polyFn_patch_list {f g : Word → Word} (hf : PolyFn f) :
    ∀ (ws : List Word), (∀ x, x ∉ ws → f x = g x) → PolyFn g
  | [], h => polyFn_of_eq hf fun x => h x (by simp)
  | w :: ws, h => by
      let g' : Word → Word := fun x => if x == w then f x else g x
      have hg' : PolyFn g' :=
        polyFn_patch_list hf ws fun x hx => by
          dsimp only [g']; split_ifs with heq
          · rfl
          · exact h x (by simp [hx, beq_iff_eq.not.mp heq])
      exact polyFn_of_eq
        (polyFn_ite (polyFn_eqWord polyFn_id (polyFn_const w)) (polyFn_const (g w)) hg')
        fun x => by
          dsimp only [g', isTrueHead]
          cases hxw : (x == w) with
          | true => simp [beq_iff_eq.mp hxw]
          | false => simp

/-- Patching a `PolyFn` on all inputs of length `< N` preserves `PolyFn`. -/
theorem polyFn_finite_patch {f g : Word → Word} (hf : PolyFn f) (N : Nat)
    (h : ∀ x : Word, N ≤ x.length → f x = g x) : PolyFn g :=
  polyFn_patch_list hf (wordsLt N) fun x hx =>
    h x (Nat.le_of_not_lt fun hlt => hx (mem_wordsLt hlt))

/-- `PolyFn` testing whether all bits in `sndWord z` are `true` (`all id`). -/
theorem polyFn_snd_all_true : PolyFn (fun z => [(sndWord z).all id]) := by
  have hloop := polyFn_boundedLoop
    (xs := sndWord) (init := fun _ => [true])
    (stepFn := fun _ acc b => if b then acc else [false])
    (polyFn_snd polyFn_id) (polyFn_const [true])
    (polyFn_ite (polyFn_snd (polyFn_snd polyFn_id))
      (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_const [false]))
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ _ h => by simp [h]) (fun _ => by simp)
    (fun _ acc b h => by cases b <;> simp [h])
  have hfold : ∀ (bs : Word) (a : Bool),
      bs.foldl (fun acc b => if b then acc else [false]) [a] = [a && bs.all id] := by
    intro bs; induction bs with | nil => intro a; simp | cons b bs ih => intro a; cases b <;> simp [ih]
  exact polyFn_of_eq hloop fun z => by simp [hfold (sndWord z) true]

/-- `PolyFn` testing whether any bit in `sndWord z` is `true` (`any id`). -/
theorem polyFn_snd_any_true : PolyFn (fun z => [(sndWord z).any id]) := by
  have hloop := polyFn_boundedLoop
    (xs := sndWord) (init := fun _ => [false])
    (stepFn := fun _ acc b => if b then [true] else acc)
    (polyFn_snd polyFn_id) (polyFn_const [false])
    (polyFn_ite (polyFn_snd (polyFn_snd polyFn_id))
      (polyFn_const [true]) (polyFn_fst (polyFn_snd polyFn_id)))
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ _ h => by simp [h]) (fun _ => by simp)
    (fun _ acc b h => by cases b <;> simp [h])
  have hfold : ∀ (bs : Word) (a : Bool),
      bs.foldl (fun acc b => if b then [true] else acc) [a] = [a || bs.any id] := by
    intro bs; induction bs with | nil => intro a; simp | cons b bs ih => intro a; cases b <;> simp [ih]
  exact polyFn_of_eq hloop fun z => by simp [hfold (sndWord z) false]

/-- `PolyFn` reversing a bitstring `w ↦ w.reverse`. -/
theorem polyFn_reverse : PolyFn (fun w => w.reverse) := by
  have hloop := polyFn_boundedLoop
    (xs := fun w => w) (init := fun w => pairWord w [])
    (stepFn := fun _ acc _ =>
      if (fstWord acc).isEmpty then acc
      else pairWord (fstWord acc).tail (isTrueHead (fstWord acc) :: sndWord acc))
    polyFn_id (polyFn_pair polyFn_id (polyFn_const []))
    (by
      let accE := polyFn_fst (polyFn_snd polyFn_id)
      exact polyFn_of_eq
        (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
          (polyFn_pair (polyFn_tailW (polyFn_fst accE))
            (polyFn_ite (polyFn_fst accE)
              (polyFn_consBit true (polyFn_snd accE))
              (polyFn_consBit false (polyFn_snd accE)))))
        fun z => by
          cases hem : (fstWord (fstWord (sndWord z))).isEmpty with
          | true => simp [isTrueHead]
          | false =>
              cases hhd : isTrueHead (fstWord (fstWord (sndWord z))) <;>
                simp [isTrueHead])
    (fun w acc => (fstWord acc).length + (sndWord acc).length ≤ w.length ∧
      acc = pairWord (fstWord acc) (sndWord acc)) 3 1
    (fun w acc h => by rw [h.2, pairWord_length]; simp only [Nat.pow_one]; omega)
    (fun w => by simp)
    (fun w acc _ h => by
      rcases h with ⟨hlen, heq⟩
      cases hf : fstWord acc with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          exact ⟨by simpa [hf] using hlen, by simpa [hf] using heq⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.length_cons]
          rw [hf, List.length_cons] at hlen; exact ⟨by omega, by simp⟩)
  have hfold : ∀ (k : Nat) (bs rem acc : Word), bs.length = k → rem.length ≤ k →
      bs.foldl (fun a _ => if (fstWord a).isEmpty then a
        else pairWord (fstWord a).tail (isTrueHead (fstWord a) :: sndWord a))
        (pairWord rem acc) = pairWord [] (rem.reverse ++ acc) := by
    intro k; induction k with
    | zero =>
        intro bs rem acc hb hr
        cases bs <;> cases rem <;> simp at hb hr ⊢
    | succ k ih =>
        intro bs rem acc hb hr
        cases bs with
        | nil => simp at hb
        | cons b bs =>
            cases rem with
            | nil =>
                simp only [List.foldl_cons, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
                exact ih bs [] acc (by simp at hb; omega) (by simp)
            | cons r rs =>
                have hr' : isTrueHead (r :: rs) = r := by cases r <;> rfl
                simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, hr']
                simpa [List.reverse_cons, List.append_assoc] using
                  ih bs rs (r :: acc) (by simp at hb; omega) (by simp at hr; omega)
  exact polyFn_of_eq (polyFn_snd hloop) fun w => by
    rw [hfold w.length w w [] rfl (Nat.le_refl _)]; simp

/-- Exact length additivity for `encodeWordList`. -/
theorem encodeWordList_append_length (a b : List Word) :
    (encodeWordList (a ++ b)).length = (encodeWordList a).length + (encodeWordList b).length := by
  induction a with
  | nil => simp
  | cons w ws ih => simp [ih]; omega

/-- Reversing a word list preserves `encodeWordList` length. -/
theorem encodeWordList_reverse_length (a : List Word) :
    (encodeWordList a.reverse).length = (encodeWordList a).length := by
  induction a with
  | nil => simp
  | cons w ws ih => simp [List.reverse_cons, encodeWordList_append_length, ih]; omega

private def wlRevStep (acc : Word) (_ : Bool) : Word :=
  if (fstWord acc).isEmpty then acc
  else pairWord (sndWord (fstWord acc)) (pairWord (fstWord (fstWord acc)) (sndWord acc))

private theorem wlRevStep_fold :
    ∀ (k : Nat) (bs : Word) (ws₁ ws₂ : List Word),
      bs.length = k → ws₁.length ≤ k →
      bs.foldl wlRevStep (pairWord (encodeWordList ws₁) (encodeWordList ws₂)) =
        pairWord [] (encodeWordList (ws₁.reverse ++ ws₂))
  | 0, [], [], ws₂, _, _ => by simp
  | 0, _ :: _, _, _, hlen, _ => by simp at hlen
  | 0, [], _ :: _, _, _, hle => by simp at hle
  | k + 1, [], _, _, hlen, _ => by simp at hlen
  | k + 1, b :: bs, [], ws₂, hlen, _ => by
      simp only [List.foldl_cons, wlRevStep, fstWord_pairWord, encodeWordList_nil,
        List.isEmpty_nil, ↓reduceIte]
      exact wlRevStep_fold k bs [] ws₂ (by simp at hlen; omega) (by simp)
  | k + 1, b :: bs, w :: ws₁, ws₂, hlen, hle => by
      simp only [List.foldl_cons, wlRevStep, encodeWordList_cons, fstWord_pairWord,
        sndWord_pairWord, pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, List.append_assoc] using
        wlRevStep_fold k bs ws₁ (w :: ws₂) (by simp at hlen; omega) (by simp at hle; omega)

/-- `PolyFn` reversing an encoded word list onto another:
`pairWord (encodeWordList ws₁) (encodeWordList ws₂) ↦ encodeWordList (ws₁.reverse ++ ws₂)`. -/
theorem polyFn_wordList_revAppend :
    PolyFn (fun z => sndWord ((fstWord z).foldl wlRevStep z)) := by
  let accE := polyFn_fst (polyFn_snd polyFn_id)
  have hstep : PolyFn (fun z => wlRevStep (fstWord (sndWord z)) (isTrueHead (sndWord (sndWord z)))) :=
    polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_snd (polyFn_fst accE))
          (polyFn_pair (polyFn_fst (polyFn_fst accE)) (polyFn_snd accE))))
      fun z => by
        dsimp only [wlRevStep]
        cases hem : (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  have hloop := polyFn_boundedLoop (stepFn := fun _ acc b => wlRevStep acc b)
    (polyFn_fst polyFn_id) polyFn_id hstep
    (fun z acc => (fstWord acc).length + (sndWord acc).length ≤ z.length ∧ acc.length ≤ 3 * z.length + 1)
    4 1
    (fun z acc h => by have := h.2; simp only [Nat.pow_one]; omega)
    (fun z => by
      refine ⟨?_, by omega⟩
      cases hu : unpairWord z with
      | none => simp [fstWord, sndWord, hu]
      | some p => simp only [fstWord, sndWord, hu]; rw [unpairWord_sound hu, pairWord_length]; omega)
    (fun z acc _ h => by
      simp only [wlRevStep]
      cases hem : (fstWord acc).isEmpty with
      | true => simpa [hem] using h
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            pairWord_length]
          cases hu : unpairWord (fstWord acc) with
          | none =>
              have hpos : 1 ≤ (fstWord acc).length := by
                cases hf : fstWord acc with | nil => rw [hf] at hem; simp at hem | cons _ _ => simp
              have h1 : fstWord (fstWord acc) = [] := by
                change (match unpairWord (fstWord acc) with | none => [] | some p => p.1) = []
                rw [hu]
              have h2 : sndWord (fstWord acc) = [] := by
                change (match unpairWord (fstWord acc) with | none => [] | some p => p.2) = []
                rw [hu]
              rw [h1, h2]; simp only [List.length_nil]; omega
          | some p =>
              have hp : (fstWord acc).length = 2 * p.1.length + p.2.length + 1 := by
                rw [unpairWord_sound hu, pairWord_length]
              have h1 : fstWord (fstWord acc) = p.1 := by
                change (match unpairWord (fstWord acc) with | none => [] | some q => q.1) = p.1
                rw [hu]
              have h2 : sndWord (fstWord acc) = p.2 := by
                change (match unpairWord (fstWord acc) with | none => [] | some q => q.2) = p.2
                rw [hu]
              rw [h1, h2]; omega)
  exact polyFn_snd hloop

/-- `PolyFn` closure for `List.flatMap` on encoded word lists. -/
theorem polyFn_wordList_flatMap {qs₁ qs₂ : Word → List Word}
    (h₁ : PolyFn (fun x => encodeWordList (qs₁ x)))
    (h₂ : PolyFn (fun x => encodeWordList (qs₂ x))) :
    PolyFn (fun x => encodeWordList ((qs₁ x).flatMap qs₂)) := by
  obtain ⟨c₁, k₁, hc₁⟩ := polyFn_length_bound h₁
  obtain ⟨c₂, k₂, hc₂⟩ := polyFn_length_bound h₂
  let stepFn : Word → Word → Bool → Word := fun _ a _ =>
    if (fstWord a).isEmpty then a
    else
      let q := fstWord (fstWord a)
      let z := pairWord (encodeWordList (qs₂ q)) (sndWord a)
      pairWord (sndWord (fstWord a)) (sndWord ((fstWord z).foldl wlRevStep z))
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let qE := polyFn_fst (polyFn_fst accE)
    let argE := polyFn_pair (polyFn_comp h₂ qE) (polyFn_snd accE)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_snd (polyFn_fst accE)) (polyFn_comp polyFn_wordList_revAppend argE)))
      fun z => by
        dsimp only [stepFn]
        cases hem : (fstWord (fstWord (sndWord z))).isEmpty <;> simp [isTrueHead]
  let Qcoeff := c₂ * (c₁ + 1) ^ k₂
  let Inv : Word → Word → Prop := fun x a =>
    ∃ ws accl : List Word, a = pairWord (encodeWordList ws) (encodeWordList accl) ∧
      (encodeWordList ws).length ≤ (encodeWordList (qs₁ x)).length ∧
      (encodeWordList accl).length ≤
        ((encodeWordList (qs₁ x)).length - (encodeWordList ws).length) *
          (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1)
  have hloop := polyFn_boundedLoop h₁ (polyFn_pair h₁ (polyFn_const [])) hstep
    Inv (3 * c₁ * (Qcoeff + 2) + 2) (k₁ + k₂ * k₁)
    (fun x a h => by
      rcases h with ⟨ws, accl, rfl, hws, hacc⟩
      have hx1 := hc₁ x
      have h1 : 1 ≤ (x.length + 1) ^ (k₁ + k₂ * k₁) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ (k₁ + k₂ * k₁) :=
        succ_pow_le_succ_pow (Nat.le_add_right _ _)
      have hmul : (encodeWordList (qs₁ x)).length * (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1) ≤
          c₁ * (Qcoeff + 1) * (x.length + 1) ^ (k₁ + k₂ * k₁) := by
        have hq : Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1 ≤ (Qcoeff + 1) * (x.length + 1) ^ (k₂ * k₁) := by
          have := Nat.one_le_pow (k₂ * k₁) (x.length + 1) (Nat.succ_pos _); nlinarith
        calc (encodeWordList (qs₁ x)).length * (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1)
            ≤ (c₁ * (x.length + 1) ^ k₁) * ((Qcoeff + 1) * (x.length + 1) ^ (k₂ * k₁)) :=
              Nat.mul_le_mul hx1 hq
          _ = c₁ * (Qcoeff + 1) * (x.length + 1) ^ (k₁ + k₂ * k₁) := by rw [Nat.pow_add]; ring
      have hsub : ((encodeWordList (qs₁ x)).length - (encodeWordList ws).length) *
          (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1) ≤
          (encodeWordList (qs₁ x)).length * (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      rw [pairWord_length]; nlinarith)
    (fun x => ⟨qs₁ x, [], rfl, Nat.le_refl _, by simp⟩)
    (fun x a _ h => by
      rcases h with ⟨ws, accl, rfl, hws, hacc⟩
      cases ws with
      | nil => exact ⟨[], accl, by simp [stepFn], hws, hacc⟩
      | cons q ws' =>
          have hne : (encodeWordList (q :: ws')).isEmpty = false := by simp
          have hw_le : q.length ≤ c₁ * (x.length + 1) ^ k₁ := by
            have h1 : q.length < (encodeWordList (q :: ws')).length := by simp; omega
            have h2 := hc₁ x; omega
          have hq_len : (encodeWordList (qs₂ q)).length ≤ Qcoeff * (x.length + 1) ^ (k₂ * k₁) :=
            Nat.le_trans (hc₂ q)
              (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw_le 1) _))
                (poly_comp_envelope c₂ k₂ c₁ k₁ x.length))
          have hrev : sndWord ((encodeWordList (qs₂ q)).foldl wlRevStep
              (pairWord (encodeWordList (qs₂ q)) (encodeWordList accl))) =
              encodeWordList ((qs₂ q).reverse ++ accl) := by
            have hf := wlRevStep_fold (encodeWordList (qs₂ q)).length (encodeWordList (qs₂ q))
              (qs₂ q) accl rfl (list_length_le_encodeWordList _)
            rw [hf]; simp
          refine ⟨ws', (qs₂ q).reverse ++ accl, by
            simp only [stepFn, encodeWordList_cons, fstWord_pairWord, sndWord_pairWord,
              pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, hrev], ?_, ?_⟩
          · simp only [encodeWordList_cons, pairWord_length] at hws ⊢; omega
          · rw [encodeWordList_append_length, encodeWordList_reverse_length]
            have hlt : (encodeWordList ws').length + 1 ≤ (encodeWordList (q :: ws')).length := by
              simp only [encodeWordList_cons, pairWord_length]; omega
            have hdiff : ((encodeWordList (qs₁ x)).length - (encodeWordList (q :: ws')).length) + 1 ≤
                (encodeWordList (qs₁ x)).length - (encodeWordList ws').length := by omega
            have hmul := Nat.mul_le_mul_right (Qcoeff * (x.length + 1) ^ (k₂ * k₁) + 1) hdiff
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  have hstep_nil : ∀ (accl : List Word) (b : Bool),
      stepFn [] (pairWord (encodeWordList []) (encodeWordList accl)) b =
        pairWord (encodeWordList []) (encodeWordList accl) := by
    intro accl b; simp [stepFn]
  have hstep_cons : ∀ (q : Word) (ws' accl : List Word) (b : Bool),
      stepFn [] (pairWord (encodeWordList (q :: ws')) (encodeWordList accl)) b =
        pairWord (encodeWordList ws') (encodeWordList ((qs₂ q).reverse ++ accl)) := by
    intro q ws' accl b
    have hf := wlRevStep_fold (encodeWordList (qs₂ q)).length (encodeWordList (qs₂ q))
      (qs₂ q) accl rfl (list_length_le_encodeWordList _)
    simp only [stepFn, encodeWordList_cons, fstWord_pairWord, sndWord_pairWord,
      pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, hf]
  have hfold : ∀ (k : Nat) (bs : Word) (ws accl : List Word),
      bs.length = k → ws.length ≤ k →
      bs.foldl (stepFn []) (pairWord (encodeWordList ws) (encodeWordList accl)) =
        pairWord [] (encodeWordList ((ws.flatMap qs₂).reverse ++ accl)) := by
    intro k; induction k with
    | zero => intro bs ws accl hb hw; cases bs <;> cases ws <;> simp at hb hw ⊢
    | succ k ih =>
        intro bs ws accl hb hw
        cases bs with
        | nil => simp at hb
        | cons b bs =>
            cases ws with
            | nil =>
                rw [List.foldl_cons, hstep_nil accl b]
                exact ih bs [] accl (by simp at hb; omega) (by simp)
            | cons q ws' =>
                rw [List.foldl_cons, hstep_cons q ws' accl b]
                simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using
                  ih bs ws' ((qs₂ q).reverse ++ accl) (by simp at hb; omega) (by simp at hw; omega)
  have hrev_fm : PolyFn (fun x => encodeWordList ((qs₁ x).flatMap qs₂).reverse) :=
    polyFn_of_eq (polyFn_snd hloop) fun x => by
      have hf := hfold (encodeWordList (qs₁ x)).length (encodeWordList (qs₁ x)) (qs₁ x) []
        rfl (list_length_le_encodeWordList _)
      simp only [encodeWordList_nil, List.append_nil] at hf
      have hst_eq : stepFn x = stepFn [] := rfl
      rw [hst_eq, hf]; simp
  have hfinal := polyFn_comp polyFn_wordList_revAppend (polyFn_pair hrev_fm (polyFn_const []))
  exact polyFn_of_eq hfinal fun x => by
    have hf := wlRevStep_fold (encodeWordList ((qs₁ x).flatMap qs₂).reverse).length
      (encodeWordList ((qs₁ x).flatMap qs₂).reverse) ((qs₁ x).flatMap qs₂).reverse []
      rfl (list_length_le_encodeWordList _)
    simp only [fstWord_pairWord, encodeWordList_nil] at hf ⊢; rw [hf]; simp

/-- Recursive slice evaluator for composing two truth-table reductions. -/
def sliceEvalList (qs₂ : Word → List Word) (ev₂ : Word → Word → Bool) :
    List Word → Word → Word
  | [], _ => []
  | q :: qs, bs =>
      let m := (qs₂ q).length
      ev₂ q (bs.take m) :: sliceEvalList qs₂ ev₂ qs (bs.drop m)

/-- `sliceEvalList` recovers `ws.map (fun q => ev₂ q ((qs₂ q).map C))` from `((ws.flatMap qs₂).map C)`. -/
theorem sliceEvalList_flatMap_map (qs₂ : Word → List Word) (ev₂ : Word → Word → Bool) (C : Lang) :
    ∀ ws : List Word,
      sliceEvalList qs₂ ev₂ ws ((ws.flatMap qs₂).map C) =
        ws.map (fun q => ev₂ q ((qs₂ q).map C))
  | [] => rfl
  | q :: qs => by
      simp only [List.flatMap_cons, List.map_append, sliceEvalList, List.map_cons]
      have hlen : ((qs₂ q).map C).length = (qs₂ q).length := List.length_map _
      rw [← hlen, List.take_left, List.drop_left, sliceEvalList_flatMap_map qs₂ ev₂ C qs]

private def splitWLStep (_ : Word) (a : Word) (_ : Bool) : Word :=
  if (fstWord a).isEmpty then a
  else if (sndWord (sndWord a)).isEmpty then pairWord (sndWord (fstWord a)) (sndWord a)
  else pairWord (sndWord (fstWord a))
    (pairWord (isTrueHead (sndWord (sndWord a)) :: fstWord (sndWord a)) (sndWord (sndWord a)).tail)

private theorem splitWLStep_fold :
    ∀ (k : Nat) (loopW : Word) (ws : List Word) (taken rem : Word),
      loopW.length = k → ws.length ≤ k →
      loopW.foldl (splitWLStep []) (pairWord (encodeWordList ws) (pairWord taken rem)) =
        pairWord [] (pairWord ((rem.take ws.length).reverse ++ taken) (rem.drop ws.length))
  | 0, [], [], taken, rem, _, _ => by simp
  | 0, _ :: _, _, _, _, hlen, _ => by simp at hlen
  | 0, [], _ :: _, _, _, _, hle => by simp at hle
  | k + 1, [], _, _, _, hlen, _ => by simp at hlen
  | k + 1, b :: bs, [], taken, rem, hlen, _ => by
      simp only [List.foldl_cons, splitWLStep, fstWord_pairWord, encodeWordList_nil,
        List.isEmpty_nil, ↓reduceIte]
      exact splitWLStep_fold k bs [] taken rem (by simp at hlen; omega) (by simp)
  | k + 1, b :: bs, w :: ws, taken, rem, hlen, hle => by
      cases rem with
      | nil =>
          simp only [List.foldl_cons, splitWLStep, encodeWordList_cons, fstWord_pairWord,
            sndWord_pairWord, pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          simpa using splitWLStep_fold k bs ws taken [] (by simp at hlen; omega) (by simp at hle; omega)
      | cons r rs =>
          have hr : isTrueHead (r :: rs) = r := by cases r <;> rfl
          simp only [List.foldl_cons, splitWLStep, encodeWordList_cons, fstWord_pairWord,
            sndWord_pairWord, pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
            hr, List.tail_cons]
          simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc] using
            splitWLStep_fold k bs ws (r :: taken) rs (by simp at hlen; omega) (by simp at hle; omega)

/-- `PolyFn` splitting a bitstring `bs` at `(decodeWordList wl).length`. -/
theorem polyFn_splitByWL :
    PolyFn (fun z =>
      let res := sndWord ((fstWord z).foldl (splitWLStep []) (pairWord (fstWord z) (pairWord [] (sndWord z))))
      pairWord (fstWord res).reverse (sndWord res)) := by
  let accE := polyFn_fst (polyFn_snd polyFn_id)
  have hstep : PolyFn (fun z => splitWLStep (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let remE := polyFn_snd (polyFn_snd accE)
    let pushE := polyFn_ite remE
      (polyFn_consBit true (polyFn_fst (polyFn_snd accE)))
      (polyFn_consBit false (polyFn_fst (polyFn_snd accE)))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_ite (polyFn_isNil remE)
          (polyFn_pair (polyFn_snd (polyFn_fst accE)) (polyFn_snd accE))
          (polyFn_pair (polyFn_snd (polyFn_fst accE)) (polyFn_pair pushE (polyFn_tailW remE)))))
      fun z => by
        dsimp only [splitWLStep]
        cases h1 : (fstWord (fstWord (sndWord z))).isEmpty with
        | true => simp [isTrueHead]
        | false =>
            cases h2 : (sndWord (sndWord (fstWord (sndWord z)))).isEmpty with
            | true => simp [isTrueHead]
            | false =>
                cases h3 : isTrueHead (sndWord (sndWord (fstWord (sndWord z)))) <;>
                  simp [isTrueHead]
  have hloop := polyFn_boundedLoop (polyFn_fst polyFn_id)
    (polyFn_pair (polyFn_fst polyFn_id) (polyFn_pair (polyFn_const []) (polyFn_snd polyFn_id))) hstep
    (fun z a => (fstWord a).length ≤ (fstWord z).length ∧
      (fstWord (sndWord a)).length + (sndWord (sndWord a)).length ≤ (sndWord z).length ∧
      (sndWord a).length ≤ 2 * (sndWord z).length + 1 ∧
      a.length ≤ 4 * z.length + 2)
    5 1
    (fun z a h => by have := h.2.2.2; simp only [Nat.pow_one]; omega)
    (fun z => by
      have hf := fstWord_length_le z; have hs := sndWord_length_le z
      refine ⟨by simp, by simp, by simp; omega, ?_⟩
      simp only [pairWord_length, List.length_nil]; omega)
    (fun z a _ h => by
      rcases h with ⟨h1, h2, h3, h4⟩
      dsimp only [splitWLStep]
      have hf := fstWord_length_le z; have hs := sndWord_length_le z
      have hsf := Nat.le_trans (sndWord_length_le _) h1
      cases hem : (fstWord a).isEmpty with
      | true => simpa [hem] using ⟨h1, h2, h3, h4⟩
      | false =>
          cases hrem : sndWord (sndWord a) with
          | nil =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
                fstWord_pairWord, sndWord_pairWord, pairWord_length]
              exact ⟨hsf, h2, h3, by omega⟩
          | cons r rs =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.length_cons, pairWord_length]
              rw [hrem, List.length_cons] at h2
              exact ⟨hsf, by omega, by omega, by omega⟩)
  exact polyFn_pair (polyFn_comp polyFn_reverse (polyFn_fst (polyFn_snd hloop)))
    (polyFn_snd (polyFn_snd hloop))

/-- `PolyFn` closure for truth-table slice evaluation (enabling transitivity of `RedTT` and `RedBTT`). -/
theorem polyFn_wordList_sliceEval {qs₁ qs₂ : Word → List Word} {ev₂ : Word → Word → Bool}
    (h₁ : PolyFn (fun x => encodeWordList (qs₁ x)))
    (h₂ : PolyFn (fun x => encodeWordList (qs₂ x)))
    (he₂ : PolyFn (fun z => [ev₂ (fstWord z) (sndWord z)])) :
    PolyFn (fun z => sliceEvalList qs₂ ev₂ (qs₁ (fstWord z)) (sndWord z)) := by
  let splitFn : Word → Word := fun z =>
    let res := sndWord ((fstWord z).foldl (splitWLStep []) (pairWord (fstWord z) (pairWord [] (sndWord z))))
    pairWord (fstWord res).reverse (sndWord res)
  have hsplit_eq : ∀ (ws : List Word) (bs : Word),
      splitFn (pairWord (encodeWordList ws) bs) = pairWord (bs.take ws.length) (bs.drop ws.length) := by
    intro ws bs
    dsimp only [splitFn]
    have hf := splitWLStep_fold (encodeWordList ws).length (encodeWordList ws) ws [] bs
      rfl (list_length_le_encodeWordList ws)
    simp only [fstWord_pairWord, sndWord_pairWord] at hf ⊢
    rw [hf]; simp
  let stepFn : Word → Word → Bool → Word := fun _ a _ =>
    if (fstWord a).isEmpty then a
    else
      let q := fstWord (fstWord a)
      let sp := splitFn (pairWord (encodeWordList (qs₂ q)) (sndWord (sndWord a)))
      pairWord (sndWord (fstWord a))
        (pairWord (ev₂ q (fstWord sp) :: fstWord (sndWord a)) (sndWord sp))
  have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
      (isTrueHead (sndWord (sndWord z)))) := by
    let accE := polyFn_fst (polyFn_snd polyFn_id)
    let qE := polyFn_fst (polyFn_fst accE)
    let spE := polyFn_comp polyFn_splitByWL (polyFn_pair (polyFn_comp h₂ qE) (polyFn_snd (polyFn_snd accE)))
    let bitE := polyFn_comp he₂ (polyFn_pair qE (polyFn_fst spE))
    let pushE := polyFn_ite bitE
      (polyFn_consBit true (polyFn_fst (polyFn_snd accE)))
      (polyFn_consBit false (polyFn_fst (polyFn_snd accE)))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
        (polyFn_pair (polyFn_snd (polyFn_fst accE)) (polyFn_pair pushE (polyFn_snd spE))))
      fun z => by
        dsimp only [stepFn, splitFn]
        cases h1 : (fstWord (fstWord (sndWord z))).isEmpty with
        | true => simp [isTrueHead]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, isTrueHead, fstWord_pairWord,
              sndWord_pairWord]
            cases ev₂ _ _ <;> rfl
  obtain ⟨c₁, k₁, hc₁⟩ := polyFn_length_bound h₁
  let Inv : Word → Word → Prop := fun z a =>
    ∃ (ws : List Word) (revOut remBs : Word),
      a = pairWord (encodeWordList ws) (pairWord revOut remBs) ∧
      (encodeWordList ws).length ≤ (encodeWordList (qs₁ (fstWord z))).length ∧
      revOut.length + ws.length ≤ (encodeWordList (qs₁ (fstWord z))).length ∧
      remBs.length ≤ (sndWord z).length
  have hloop := polyFn_boundedLoop
    (polyFn_comp h₁ (polyFn_fst polyFn_id))
    (polyFn_pair (polyFn_comp h₁ (polyFn_fst polyFn_id))
      (polyFn_pair (polyFn_const []) (polyFn_snd polyFn_id)))
    hstep Inv (4 * c₁ + 4) (max k₁ 1)
    (fun z a h => by
      rcases h with ⟨ws, revOut, remBs, rfl, hws, hrev, hrem⟩
      have hq1 : (encodeWordList (qs₁ (fstWord z))).length ≤ c₁ * (z.length + 1) ^ max k₁ 1 :=
        Nat.le_trans (hc₁ (fstWord z))
          (Nat.mul_le_mul_left _ (Nat.le_trans
            (Nat.pow_le_pow_left (Nat.add_le_add_right (fstWord_length_le z) 1) _)
            (succ_pow_le_succ_pow (Nat.le_max_left _ _))))
      have hz1 : z.length + 1 ≤ (z.length + 1) ^ max k₁ 1 := by
        simpa using succ_pow_le_succ_pow (n := z.length) (a := 1) (b := max k₁ 1) (Nat.le_max_right _ _)
      have hs := sndWord_length_le z
      simp only [pairWord_length]; nlinarith)
    (fun z => ⟨qs₁ (fstWord z), [], sndWord z, rfl, Nat.le_refl _,
      by simpa using list_length_le_encodeWordList (qs₁ (fstWord z)), Nat.le_refl _⟩)
    (fun z a _ h => by
      rcases h with ⟨ws, revOut, remBs, rfl, hws, hrev, hrem⟩
      cases ws with
      | nil => exact ⟨[], revOut, remBs, by simp [stepFn], hws, hrev, hrem⟩
      | cons q ws' =>
          refine ⟨ws', ev₂ q (remBs.take (qs₂ q).length) :: revOut, remBs.drop (qs₂ q).length,
            by simp [stepFn, hsplit_eq], ?_, ?_, by simp; omega⟩
          · simp only [encodeWordList_cons, pairWord_length] at hws ⊢; omega
          · simp at hrev ⊢; omega)
  have hstep_nil : ∀ (r1 r2 : Word) (b : Bool),
      stepFn [] (pairWord (encodeWordList []) (pairWord r1 r2)) b =
        pairWord (encodeWordList []) (pairWord r1 r2) := by
    intro r1 r2 b; simp [stepFn]
  have hstep_cons : ∀ (q : Word) (ws' : List Word) (r1 r2 : Word) (b : Bool),
      stepFn [] (pairWord (encodeWordList (q :: ws')) (pairWord r1 r2)) b =
        pairWord (encodeWordList ws')
          (pairWord (ev₂ q (r2.take (qs₂ q).length) :: r1) (r2.drop (qs₂ q).length)) := by
    intro q ws' r1 r2 b; simp [stepFn, hsplit_eq]
  have hfold : ∀ (k : Nat) (loopW : Word) (ws : List Word) (revOut remBs : Word),
      loopW.length = k → ws.length ≤ k →
      loopW.foldl (stepFn []) (pairWord (encodeWordList ws) (pairWord revOut remBs)) =
        pairWord [] (pairWord ((sliceEvalList qs₂ ev₂ ws remBs).reverse ++ revOut)
          (remBs.drop (ws.flatMap qs₂).length)) := by
    intro k; induction k with
    | zero => intro l ws r1 r2 hl hw; cases l <;> cases ws <;> simp [sliceEvalList] at hl hw ⊢
    | succ k ih =>
        intro l ws r1 r2 hl hw
        cases l with
        | nil => simp at hl
        | cons b bs =>
            cases ws with
            | nil =>
                rw [List.foldl_cons, hstep_nil r1 r2 b]
                exact ih bs [] r1 r2 (by simp at hl; omega) (by simp)
            | cons q ws' =>
                rw [List.foldl_cons, hstep_cons q ws' r1 r2 b]
                simpa [sliceEvalList, List.reverse_cons, List.append_assoc, List.flatMap_cons,
                  List.drop_drop, Nat.add_comm] using
                  ih bs ws' (ev₂ q (r2.take (qs₂ q).length) :: r1) (r2.drop (qs₂ q).length)
                    (by simp at hl; omega) (by simp at hw; omega)
  exact polyFn_of_eq (polyFn_comp polyFn_reverse (polyFn_fst (polyFn_snd hloop))) fun z => by
    have hf := hfold (encodeWordList (qs₁ (fstWord z))).length
      (encodeWordList (qs₁ (fstWord z))) (qs₁ (fstWord z)) [] (sndWord z)
      rfl (list_length_le_encodeWordList _)
    have hst : stepFn z = stepFn [] := rfl
    rw [hst, hf]; simp

/-- Polynomial-time decision class `P`: languages whose indicator `x ↦ [L x]` is in `PolyFn`. -/
def InP (L : Lang) : Prop := PolyFn (fun x => [L x])

/-- Nondeterministic polynomial time `NP`: languages with a polynomial-length witness and a
concrete `InP` verifier over `pairWord x w`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (c_w k_w : Nat), InP V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c_w * (x.length + 1) ^ k_w ∧ V (pairWord x w) = true

/-- Concrete exponential-time (`DTIME(2^{O(n)})`) oracle-free `OWProg` decider witness for `L`. -/
structure ExpTimeWitness (L : Lang) where
  -- Finite `OWProg` program deciding `L`.
  prog : OWProg
  -- Linear exponent constant `c` in step budget `2 ^ (c * (|x| + 1))`.
  coeff : Nat
  -- Syntactic oracle-freeness certificate.
  oracleFree : OracleFree prog = true
  -- Syntactic single-argument closedness certificate.
  closed1 : Closed1 prog = true
  -- Exact fueled correctness within `2 ^ (coeff * (|x| + 1))` steps.
  spec : ∀ x : Word, ∃ r,
    evalOW (2 ^ (coeff * (x.length + 1))) (fun _ => false) [x] prog = some ([L x], r, [])

/-- Concrete deterministic exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop := Nonempty (ExpTimeWitness L)

/-- Helper lifting any `c * 2 ^ (d * (|x| + 1))` oracle-free `OWProg` decider into `InE`. -/
theorem inE_of_evalOW_bound {L : Lang} (p : OWProg) (c d : Nat)
    (hof : OracleFree p = true) (hcl : Closed1 p = true)
    (hspec : ∀ x : Word, ∃ r,
      evalOW (c * 2 ^ (d * (x.length + 1))) (fun _ => false) [x] p = some ([L x], r, [])) :
    InE L := by
  refine ⟨⟨p, c + d, hof, hcl, fun x => ?_⟩⟩
  have hc : c ≤ 2 ^ c := by have := Nat.lt_two_pow_self (n := c); omega
  have hge : c * 2 ^ (d * (x.length + 1)) ≤ 2 ^ ((c + d) * (x.length + 1)) := by
    calc c * 2 ^ (d * (x.length + 1))
        ≤ 2 ^ c * 2 ^ (d * (x.length + 1)) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (c + d * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((c + d) * (x.length + 1)) := by apply Nat.pow_le_pow_right (by decide); nlinarith
  exact run_mono hge (hspec x)

/-- Every `InP` language belongs to `InNP`. -/
theorem inP_imp_inNP {L : Lang} (hL : InP L) : InNP L :=
  ⟨fun z => L (fstWord z), 0, 0, polyFn_comp hL (polyFn_fst polyFn_id), fun x =>
    ⟨fun hx => ⟨[], by simp, by simpa using hx⟩, fun ⟨_, _, h⟩ => by simpa using h⟩⟩

/-- Every `InP` language belongs to `InE`. -/
theorem inP_imp_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨w⟩
  obtain ⟨C, hC⟩ := exists_exp_dominating_poly w.coeff w.deg
  exact ⟨⟨w.prog, C, w.oracleFree, w.closed1, fun x => run_mono (hC x.length) (w.spec x)⟩⟩

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := polyFn_notBool hL

/-- `InE` is closed under complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (complLang L) := by
  rcases hL with ⟨w⟩
  let p : OWProg := .ite w.prog (.const [false]) (.const [true])
  refine inE_of_evalOW_bound p 4 w.coeff (by simp [p, OracleFree, w.oracleFree])
    (by simp [p, Closed1, ClosedAt, w.closed1]) fun x => ?_
  have h1 : 1 ≤ 2 ^ (w.coeff * (x.length + 1)) := Nat.one_le_pow _ _ (by decide)
  cases hx : L x with
  | true =>
      have hr : ∃ r, evalOW (2 ^ (w.coeff * (x.length + 1)) + ([false].length + 1) + 1)
          (fun _ => false) [x] p = some ([complLang L x], r, []) := by
        simpa [p, complLang, hx] using run_ite (f := .const [true]) (by simpa [hx] using w.spec x)
          (by simpa [isTrueHead] using run_const (fun _ => false) [x] [false])
      exact run_mono (by simp only [List.length_singleton]; omega) hr
  | false =>
      have hr : ∃ r, evalOW (2 ^ (w.coeff * (x.length + 1)) + ([true].length + 1) + 1)
          (fun _ => false) [x] p = some ([complLang L x], r, []) := by
        simpa [p, complLang, hx] using run_ite (t := .const [false]) (by simpa [hx] using w.spec x)
          (by simpa [isTrueHead] using run_const (fun _ => false) [x] [true])
      exact run_mono (by simp only [List.length_singleton]; omega) hr

/-- `InP` is closed downward under `PolyFn` precomposition. -/
theorem inP_comp_polyFn {L : Lang} {f : Word → Word} (hL : InP L) (hf : PolyFn f) :
    InP (fun x => L (f x)) := polyFn_comp hL hf

/-! ## Section 4: Concrete Polynomial-Time Reducibility Hierarchy & Lattice -/

/-- Many-one (Karp) polynomial-time reducibility `A ≤_m^p B`. -/
def RedM (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Single-query truth-table polynomial-time reducibility `A ≤_{1-tt}^p B`. -/
def Red1TT (A B : Lang) : Prop :=
  ∃ (q : Word → Word) (ev : Word → Bool → Bool),
    PolyFn q ∧ PolyFn (fun z => [ev (fstWord z) (isTrueHead (sndWord z))]) ∧
    ∀ x : Word, A x = ev x (B (q x))

/-- Bounded `k`-query non-adaptive polynomial-time truth-table reducibility `A ≤_{k-tt}^p B`. -/
def RedKTT (k : Nat) (A B : Lang) : Prop :=
  ∃ (qs : Word → List Word) (ev : Word → Word → Bool),
    PolyFn (fun x => encodeWordList (qs x)) ∧
    PolyFn (fun z => [ev (fstWord z) (sndWord z)]) ∧
    (∀ x : Word, (qs x).length ≤ k) ∧
    ∀ x : Word, A x = ev x ((qs x).map B)

/-- Bounded truth-table polynomial-time reducibility `A ≤_{btt}^p B` (`∃ k, A ≤_{k-tt}^p B`). -/
def RedBTT (A B : Lang) : Prop := ∃ k : Nat, RedKTT k A B

/-- Bounded `k`-query conjunctive truth-table reducibility `A ≤_{k-ctt}^p B`. -/
def RedKCTT (k : Nat) (A B : Lang) : Prop :=
  ∃ qs : Word → List Word,
    PolyFn (fun x => encodeWordList (qs x)) ∧
    (∀ x : Word, (qs x).length ≤ k) ∧
    ∀ x : Word, A x = ((qs x).map B).all id

/-- Unbounded polynomial-time conjunctive truth-table reducibility `A ≤_{ctt}^p B`. -/
def RedCTT (A B : Lang) : Prop :=
  ∃ qs : Word → List Word,
    PolyFn (fun x => encodeWordList (qs x)) ∧
    ∀ x : Word, A x = ((qs x).map B).all id

/-- Bounded `k`-query disjunctive truth-table reducibility `A ≤_{k-dtt}^p B`. -/
def RedKDTT (k : Nat) (A B : Lang) : Prop :=
  ∃ qs : Word → List Word,
    PolyFn (fun x => encodeWordList (qs x)) ∧
    (∀ x : Word, (qs x).length ≤ k) ∧
    ∀ x : Word, A x = ((qs x).map B).any id

/-- Unbounded polynomial-time disjunctive truth-table reducibility `A ≤_{dtt}^p B`. -/
def RedDTT (A B : Lang) : Prop :=
  ∃ qs : Word → List Word,
    PolyFn (fun x => encodeWordList (qs x)) ∧
    ∀ x : Word, A x = ((qs x).map B).any id

/-- Unbounded non-adaptive polynomial-time truth-table reducibility `A ≤_{tt}^p B`. -/
def RedTT (A B : Lang) : Prop :=
  ∃ (qs : Word → List Word) (ev : Word → Word → Bool),
    PolyFn (fun x => encodeWordList (qs x)) ∧
    PolyFn (fun z => [ev (fstWord z) (sndWord z)]) ∧
    ∀ x : Word, A x = ev x ((qs x).map B)

/-- Adaptive polynomial-time Turing (Cook) reducibility `A ≤_T^p B` via concrete oracle `OWProg`. -/
def RedT (A B : Lang) : Prop :=
  ∃ (p : OWProg) (c k : Nat), Closed1 p = true ∧
    ∀ x : Word, ∃ r q, evalOW (c * (x.length + 1) ^ k) B [x] p = some ([A x], r, q)

/-- `≤_m^p ⊆ ≤_{1-tt}^p`. -/
theorem redM_imp_red1TT {A B : Lang} (h : RedM A B) : Red1TT A B := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨f, fun _ b => b, hf, ?_, hspec⟩
  exact polyFn_of_eq (polyFn_ite (polyFn_snd polyFn_id) (polyFn_const [true]) (polyFn_const [false]))
    fun z => by cases isTrueHead (sndWord z) <;> rfl

/-- `≤_{1-tt}^p ⊆ ≤_{k-tt}^p` for every `k ≥ 1`. -/
theorem red1TT_imp_redKTT {k : Nat} (hk : 1 ≤ k) {A B : Lang} (h : Red1TT A B) : RedKTT k A B := by
  rcases h with ⟨q, ev, hq, hev, hspec⟩
  refine ⟨fun x => [q x], fun x bs => ev x (isTrueHead bs),
    polyFn_pair hq (polyFn_const []), hev, fun _ => by simpa using hk, fun x => ?_⟩
  have hb : isTrueHead [B (q x)] = B (q x) := by cases B (q x) <;> rfl
  simpa [hb] using hspec x

/-- `≤_{1-tt}^p` coincides exactly with `≤_{1-tt}^p` (`RedKTT 1`). -/
theorem redKTT_one_iff_red1TT {A B : Lang} : RedKTT 1 A B ↔ Red1TT A B := by
  constructor
  · rintro ⟨qs, ev, hqs, hev, hlen, hspec⟩
    let q' : Word → Word := fun x => fstWord (encodeWordList (qs x))
    let ev' : Word → Bool → Bool := fun x b =>
      if (encodeWordList (qs x)).isEmpty then ev x [] else ev x [b]
    refine ⟨q', ev', polyFn_fst hqs, ?_, fun x => ?_⟩
    · exact polyFn_of_eq
        (polyFn_ite (polyFn_isNil (polyFn_comp hqs (polyFn_fst polyFn_id)))
          (polyFn_comp hev (polyFn_pair (polyFn_fst polyFn_id) (polyFn_const [])))
          (polyFn_comp hev (polyFn_pair (polyFn_fst polyFn_id)
            (polyFn_ite (polyFn_snd polyFn_id) (polyFn_const [true]) (polyFn_const [false])))))
        fun z => by
          dsimp only [ev']
          cases hem : (encodeWordList (qs (fstWord z))).isEmpty with
          | true => simp [isTrueHead]
          | false => cases hb : isTrueHead (sndWord z) <;> simp [isTrueHead]
    · have hl := hlen x
      cases hq : qs x with
      | nil => simp [q', ev', hq, hspec x]
      | cons q₀ rest =>
          cases rest with
          | nil => simp [q', ev', hq, hspec x]
          | cons _ _ => simp [hq] at hl
  · exact red1TT_imp_redKTT (Nat.le_refl 1)

/-- Monotonicity of `RedKTT k` in the query bound `k`. -/
theorem redKTT_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A B : Lang} (h : RedKTT k₁ A B) : RedKTT k₂ A B :=
  let ⟨qs, ev, h1, h2, hlen, hspec⟩ := h
  ⟨qs, ev, h1, h2, fun x => Nat.le_trans (hlen x) hk, hspec⟩

/-- `≤_{k-tt}^p ⊆ ≤_{btt}^p`. -/
theorem redKTT_imp_redBTT {k : Nat} {A B : Lang} (h : RedKTT k A B) : RedBTT A B := ⟨k, h⟩

/-- `≤_{btt}^p ⊆ ≤_{tt}^p`. -/
theorem redBTT_imp_redTT {A B : Lang} (h : RedBTT A B) : RedTT A B :=
  let ⟨_, qs, ev, h1, h2, _, hspec⟩ := h; ⟨qs, ev, h1, h2, hspec⟩

/-- `≤_m^p ⊆ ≤_{k-ctt}^p` for every `k ≥ 1`. -/
theorem redM_imp_redKCTT {k : Nat} (hk : 1 ≤ k) {A B : Lang} (h : RedM A B) : RedKCTT k A B :=
  let ⟨f, hf, hspec⟩ := h
  ⟨fun x => [f x], polyFn_pair hf (polyFn_const []), fun _ => by simpa using hk, fun x => by simpa using hspec x⟩

/-- Monotonicity of `RedKCTT k` in `k`. -/
theorem redKCTT_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A B : Lang} (h : RedKCTT k₁ A B) : RedKCTT k₂ A B :=
  let ⟨qs, h1, hlen, hspec⟩ := h; ⟨qs, h1, fun x => Nat.le_trans (hlen x) hk, hspec⟩

/-- `≤_{k-ctt}^p ⊆ ≤_{ctt}^p`. -/
theorem redKCTT_imp_redCTT {k : Nat} {A B : Lang} (h : RedKCTT k A B) : RedCTT A B :=
  let ⟨qs, h1, _, hspec⟩ := h; ⟨qs, h1, hspec⟩

/-- `≤_{k-ctt}^p ⊆ ≤_{k-tt}^p`. -/
theorem redKCTT_imp_redKTT {k : Nat} {A B : Lang} (h : RedKCTT k A B) : RedKTT k A B :=
  let ⟨qs, h1, hlen, hspec⟩ := h; ⟨qs, fun _ bs => bs.all id, h1, polyFn_snd_all_true, hlen, hspec⟩

/-- `≤_{ctt}^p ⊆ ≤_{tt}^p`. -/
theorem redCTT_imp_redTT {A B : Lang} (h : RedCTT A B) : RedTT A B :=
  let ⟨qs, h1, hspec⟩ := h; ⟨qs, fun _ bs => bs.all id, h1, polyFn_snd_all_true, hspec⟩

/-- `≤_m^p ⊆ ≤_{ctt}^p`. -/
theorem redM_imp_redCTT {A B : Lang} (h : RedM A B) : RedCTT A B :=
  redKCTT_imp_redCTT (redM_imp_redKCTT (Nat.le_refl 1) h)

/-- `≤_m^p ⊆ ≤_{k-dtt}^p` for every `k ≥ 1`. -/
theorem redM_imp_redKDTT {k : Nat} (hk : 1 ≤ k) {A B : Lang} (h : RedM A B) : RedKDTT k A B :=
  let ⟨f, hf, hspec⟩ := h
  ⟨fun x => [f x], polyFn_pair hf (polyFn_const []), fun _ => by simpa using hk, fun x => by simpa using hspec x⟩

/-- Monotonicity of `RedKDTT k` in `k`. -/
theorem redKDTT_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A B : Lang} (h : RedKDTT k₁ A B) : RedKDTT k₂ A B :=
  let ⟨qs, h1, hlen, hspec⟩ := h; ⟨qs, h1, fun x => Nat.le_trans (hlen x) hk, hspec⟩

/-- `≤_{k-dtt}^p ⊆ ≤_{dtt}^p`. -/
theorem redKDTT_imp_redDTT {k : Nat} {A B : Lang} (h : RedKDTT k A B) : RedDTT A B :=
  let ⟨qs, h1, _, hspec⟩ := h; ⟨qs, h1, hspec⟩

/-- `≤_{k-dtt}^p ⊆ ≤_{k-tt}^p`. -/
theorem redKDTT_imp_redKTT {k : Nat} {A B : Lang} (h : RedKDTT k A B) : RedKTT k A B :=
  let ⟨qs, h1, hlen, hspec⟩ := h; ⟨qs, fun _ bs => bs.any id, h1, polyFn_snd_any_true, hlen, hspec⟩

/-- `≤_{dtt}^p ⊆ ≤_{tt}^p`. -/
theorem redDTT_imp_redTT {A B : Lang} (h : RedDTT A B) : RedTT A B :=
  let ⟨qs, h1, hspec⟩ := h; ⟨qs, fun _ bs => bs.any id, h1, polyFn_snd_any_true, hspec⟩

/-- `≤_m^p ⊆ ≤_{dtt}^p`. -/
theorem redM_imp_redDTT {A B : Lang} (h : RedM A B) : RedDTT A B :=
  redKDTT_imp_redDTT (redM_imp_redKDTT (Nat.le_refl 1) h)

private def queryStepProg : OWProg :=
  .ite (.isNil (.fstE (.var 1))) (.var 1)
    (.pairE (.sndE (.fstE (.var 1)))
      (.ite (.oracleQuery (.fstE (.fstE (.var 1))))
        (.consBit true (.sndE (.var 1))) (.consBit false (.sndE (.var 1)))))

private theorem queryStepProg_eval (B : Lang) (env : List Word) (b : Bool) (ws : List Word) (ans : Word)
    (M : Nat) (hws : (encodeWordList ws).length ≤ M) (hans : ans.length ≤ M) :
    ∃ r qlog, evalOW (3 * M + 20) B ([b] :: pairWord (encodeWordList ws) ans :: env) queryStepProg =
      some (match ws with
        | [] => pairWord [] ans
        | q :: ws' => pairWord (encodeWordList ws') (B q :: ans), r, qlog) := by
  have hv1 : evalOW 1 B ([b] :: pairWord (encodeWordList ws) ans :: env) (.var 1) =
      some (pairWord (encodeWordList ws) ans, 0, []) := by simp [evalOW]
  have hnil : evalOW 3 B ([b] :: pairWord (encodeWordList ws) ans :: env) (.isNil (.fstE (.var 1))) =
      some ([(encodeWordList ws).isEmpty], 0, []) := by simp [evalOW, evalUnaryOp]
  cases ws with
  | nil =>
      obtain ⟨r, hr⟩ := runQ_ite (f := .pairE (.sndE (.fstE (.var 1)))
        (.ite (.oracleQuery (.fstE (.fstE (.var 1))))
          (.consBit true (.sndE (.var 1))) (.consBit false (.sndE (.var 1)))))
        hnil (by simpa [isTrueHead] using hv1)
      exact ⟨_, _, evalOW_fuel_mono (by omega) hr⟩
  | cons q ws' =>
      have hsf : evalOW 3 B ([b] :: pairWord (encodeWordList (q :: ws')) ans :: env) (.sndE (.fstE (.var 1))) =
          some (encodeWordList ws', 0, []) := by simp [evalOW, evalUnaryOp]
      have hoq : evalOW 4 B ([b] :: pairWord (encodeWordList (q :: ws')) ans :: env)
          (.oracleQuery (.fstE (.fstE (.var 1)))) = some ([B q], 0, [q]) := by simp [evalOW, evalUnaryOp]
      have hpush : ∃ r qlog, evalOW 8 B ([b] :: pairWord (encodeWordList (q :: ws')) ans :: env)
          (.ite (.oracleQuery (.fstE (.fstE (.var 1))))
            (.consBit true (.sndE (.var 1))) (.consBit false (.sndE (.var 1)))) =
          some (B q :: ans, r, qlog) := by
        cases hBq : B q with
        | true =>
            have ht : evalOW 3 B ([b] :: pairWord (encodeWordList (q :: ws')) ans :: env)
                (.consBit true (.sndE (.var 1))) = some (true :: ans, 0, []) := by
              simp [evalOW, evalUnaryOp]
            obtain ⟨r, hr⟩ := runQ_ite (f := .consBit false (.sndE (.var 1)))
              (by simpa [hBq] using hoq) (by simpa [isTrueHead] using ht)
            exact ⟨_, _, hr⟩
        | false =>
            have hf : evalOW 3 B ([b] :: pairWord (encodeWordList (q :: ws')) ans :: env)
                (.consBit false (.sndE (.var 1))) = some (false :: ans, 0, []) := by
              simp [evalOW, evalUnaryOp]
            obtain ⟨r, hr⟩ := runQ_ite (t := .consBit true (.sndE (.var 1)))
              (by simpa [hBq] using hoq) (by simpa [isTrueHead] using hf)
            exact ⟨_, _, hr⟩
      obtain ⟨rp, qp, hp⟩ := hpush
      obtain ⟨r2, hr2⟩ := runQ_binary .pairW hsf hp
      obtain ⟨r3, hr3⟩ := runQ_ite (t := .var 1) hnil (by simpa [isTrueHead] using hr2)
      have hws' : (encodeWordList ws').length ≤ M := by
        simp only [encodeWordList_cons, pairWord_length] at hws; omega
      exact ⟨_, _, evalOW_fuel_mono (by simp only [binOpCost, List.length_cons]; omega) hr3⟩

private theorem queryLoop_eval (B : Lang) (env : List Word) (M : Nat) :
    ∀ (k : Nat) (loopW : Word) (ws : List Word) (ans : Word),
      loopW.length = k → ws.length ≤ k → (encodeWordList ws).length ≤ M →
      ans.length + ws.length ≤ M →
      ∃ r qlog, evalLoop (k * (3 * M + 21)) B env queryStepProg loopW
        (pairWord (encodeWordList ws) ans) =
        some (pairWord [] ((ws.map B).reverse ++ ans), r, qlog)
  | 0, [], [], ans, _, _, _, _ => ⟨0, [], by simp [evalLoop]⟩
  | 0, _ :: _, _, _, hl, _, _, _ => by simp at hl
  | 0, [], _ :: _, _, _, hw, _, _ => by simp at hw
  | k + 1, [], _, _, hl, _, _, _ => by simp at hl
  | k + 1, b :: bs, [], ans, hl, _, hws, hans => by
      obtain ⟨r1, q1, h1⟩ := queryStepProg_eval B env b [] ans M hws (by simpa using hans)
      obtain ⟨r2, q2, h2⟩ := queryLoop_eval B env M k bs [] ans
        (by simp at hl; omega) (by simp) hws hans
      obtain ⟨r, hr⟩ := runQ_evalLoop_cons h1 h2
      have hf : (k + 1) * (3 * M + 21) = (3 * M + 20) + k * (3 * M + 21) + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨_, _, by simpa [hf] using hr⟩
  | k + 1, b :: bs, q :: ws', ans, hl, hw, hws, hans => by
      have hws' : (encodeWordList ws').length ≤ M := by
        simp only [encodeWordList_cons, pairWord_length] at hws; omega
      obtain ⟨r1, q1, h1⟩ := queryStepProg_eval B env b (q :: ws') ans M hws (by omega)
      obtain ⟨r2, q2, h2⟩ := queryLoop_eval B env M k bs ws' (B q :: ans)
        (by simp at hl; omega) (by simp at hw; omega) hws' (by simp at hans ⊢; omega)
      obtain ⟨r, hr⟩ := runQ_evalLoop_cons h1 h2
      have hf : (k + 1) * (3 * M + 21) = (3 * M + 20) + k * (3 * M + 21) + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨_, _, by simpa [hf, List.reverse_cons, List.append_assoc] using hr⟩

/-- `≤_{tt}^p ⊆ ≤_T^p`: every non-adaptive polynomial truth-table reduction compiles to a concrete
polynomial-time oracle `OWProg`. -/
theorem redTT_imp_redT {A B : Lang} (h : RedTT A B) : RedT A B := by
  rcases h with ⟨qs, ev, ⟨wqs⟩, ⟨wev⟩, hspec⟩
  rcases polyFn_reverse with ⟨wrev⟩
  let loopE : OWProg := .loopBits (.var 0) (.pairE (.var 0) (.const [])) queryStepProg
  let bodyE : OWProg :=
    .letE (.letE (.sndE loopE) wrev.prog) (.letE (.pairE (.var 2) (.var 0)) wev.prog)
  let p : OWProg := .letE wqs.prog bodyE
  have hcl : Closed1 p = true := by
    have hqstep : ClosedAt 4 queryStepProg = true := rfl
    have hrev : ClosedAt 3 wrev.prog = true := closedAt_mono (by omega) _ wrev.closed1
    have hev' : ClosedAt 4 wev.prog = true := closedAt_mono (by omega) _ wev.closed1
    simp [p, bodyE, loopE, Closed1, ClosedAt, wqs.closed1, hqstep, hrev, hev']
  let dq := max wqs.deg 1
  let Mcoeff := wqs.coeff + 1
  let dRev := wrev.deg * dq
  let dEv := wev.deg * dq
  let dTot := max (max (2 * dq) dRev) dEv
  let Ctot := wqs.coeff + 4 * Mcoeff ^ 2 + 24 * Mcoeff +
    wrev.coeff * (Mcoeff + 1) ^ wrev.deg +
    wev.coeff * (2 + Mcoeff + 2) ^ wev.deg + 4 * Mcoeff + 32
  refine ⟨p, Ctot, dTot, hcl, fun x => ?_⟩
  let wl := encodeWordList (qs x)
  obtain ⟨rq, hrq⟩ := wqs.spec x
  have hrqB : evalOW (wqs.coeff * (x.length + 1) ^ wqs.deg) B [x] wqs.prog = some (wl, rq, []) := by
    rw [(evalOW_oracleFree wqs.oracleFree (O₂ := fun _ => false)).1]; exact hrq
  obtain ⟨_, hwl_b, _⟩ := evalOW_bounds hrq; simp only [envMax_singleton] at hwl_b
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ dq := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := dq) (Nat.le_max_right _ _)
  have hqt : wqs.coeff * (x.length + 1) ^ wqs.deg ≤ wqs.coeff * (x.length + 1) ^ dq :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _))
  have hwl0 : wl.length ≤ x.length + wqs.coeff * (x.length + 1) ^ wqs.deg := by
    dsimp only [wl]; omega
  have hwl_le : wl.length ≤ Mcoeff * (x.length + 1) ^ dq := by dsimp only [Mcoeff]; nlinarith
  obtain ⟨ri, hri⟩ := runQ_binary .pairW
    (by simp [evalOW] : evalOW 1 B [wl, x] (.var 0) = some (wl, 0, []))
    (by simp [evalOW] : evalOW 1 B [wl, x] (.const []) = some ([], 0, []))
  obtain ⟨rl, ql, hrl⟩ := queryLoop_eval B [wl, x] wl.length wl.length wl (qs x) []
    rfl (list_length_le_encodeWordList _) (Nat.le_refl _) (by simpa using list_length_le_encodeWordList _)
  obtain ⟨rlp, hrlp⟩ := runQ_loopBits
    (by simp [evalOW] : evalOW 1 B [wl, x] (.var 0) = some (wl, 0, [])) hri hrl
  have hsnd : evalOW (1 + (1 + 1 + binOpCost .pairW wl [] + 1) + wl.length * (3 * wl.length + 21) + 1 + 1)
      B [wl, x] (.sndE loopE) = some (((qs x).map B).reverse, rlp, ([] ++ [] ++ ql)) := by
    simp only [OWProg.sndE, evalOW, loopE, hrlp, evalUnaryOp, sndWord_pairWord, List.append_nil]
  obtain ⟨rrev, hrrev⟩ := wrev.spec ((qs x).map B).reverse
  have hrrev' : evalOW (wrev.coeff * (((qs x).map B).reverse.length + 1) ^ wrev.deg)
      B (((qs x).map B).reverse :: wl :: [x]) wrev.prog = some ((qs x).map B, rrev, []) := by
    rw [evalOW_closed1 wrev.closed1, (evalOW_oracleFree wrev.oracleFree (O₂ := fun _ => false)).1]
    simpa using hrrev
  obtain ⟨r1, hr1⟩ := runQ_letE hsnd hrrev'
  obtain ⟨rpair, hrpair⟩ := runQ_binary .pairW
    (by simp [evalOW] : evalOW 1 B [(qs x).map B, wl, x] (.var 2) = some (x, 0, []))
    (by simp [evalOW] : evalOW 1 B [(qs x).map B, wl, x] (.var 0) = some ((qs x).map B, 0, []))
  obtain ⟨rev, hrev⟩ := wev.spec (pairWord x ((qs x).map B))
  have hrev' : evalOW (wev.coeff * ((pairWord x ((qs x).map B)).length + 1) ^ wev.deg)
      B (pairWord x ((qs x).map B) :: (qs x).map B :: wl :: [x]) wev.prog = some ([A x], rev, []) := by
    rw [evalOW_closed1 wev.closed1, (evalOW_oracleFree wev.oracleFree (O₂ := fun _ => false)).1]
    simpa [hspec x] using hrev
  obtain ⟨r2, hr2⟩ := runQ_letE hrpair hrev'
  obtain ⟨r3, hr3⟩ := runQ_letE hr1 hr2
  obtain ⟨r4, hr4⟩ := runQ_letE hrqB hr3
  have hans_le : ((qs x).map B).length ≤ Mcoeff * (x.length + 1) ^ dq := by
    simp only [List.length_map]; exact Nat.le_trans (list_length_le_encodeWordList _) hwl_le
  have hpair_le : (pairWord x ((qs x).map B)).length ≤ (2 + Mcoeff + 1) * (x.length + 1) ^ dq := by
    simp only [pairWord_length]; nlinarith
  have hsq : wl.length * wl.length ≤ Mcoeff ^ 2 * (x.length + 1) ^ (2 * dq) := by
    calc wl.length * wl.length
        ≤ (Mcoeff * (x.length + 1) ^ dq) * (Mcoeff * (x.length + 1) ^ dq) := Nat.mul_le_mul hwl_le hwl_le
      _ = Mcoeff ^ 2 * (x.length + 1) ^ (2 * dq) := by rw [two_mul, Nat.pow_add]; ring
  have hrev_t : wrev.coeff * (((qs x).map B).reverse.length + 1) ^ wrev.deg ≤
      wrev.coeff * (Mcoeff + 1) ^ wrev.deg * (x.length + 1) ^ dRev := by
    rw [List.length_reverse]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hans_le 1) _))
      (poly_comp_envelope wrev.coeff wrev.deg Mcoeff dq x.length)
  have hev_t : wev.coeff * ((pairWord x ((qs x).map B)).length + 1) ^ wev.deg ≤
      wev.coeff * (2 + Mcoeff + 2) ^ wev.deg * (x.length + 1) ^ dEv :=
    Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hpair_le 1) _))
      (poly_comp_envelope wev.coeff wev.deg (2 + Mcoeff + 1) dq x.length)
  have h1d : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hdq : (x.length + 1) ^ dq ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_trans (by omega : dq ≤ 2 * dq)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have h2dq : (x.length + 1) ^ (2 * dq) ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hdrev : (x.length + 1) ^ dRev ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hdev : (x.length + 1) ^ dEv ≤ (x.length + 1) ^ dTot :=
    succ_pow_le_succ_pow (Nat.le_max_right _ _)
  refine ⟨_, _, evalOW_fuel_mono ?_ hr4⟩
  simp only [binOpCost, List.length_nil]
  have := Nat.mul_le_mul_left (Mcoeff ^ 2) h2dq
  have := Nat.mul_le_mul_left Mcoeff hdq
  have := Nat.mul_le_mul_left wqs.coeff hdq
  have := Nat.mul_le_mul_left (wrev.coeff * (Mcoeff + 1) ^ wrev.deg) hdrev
  have := Nat.mul_le_mul_left (wev.coeff * (2 + Mcoeff + 2) ^ wev.deg) hdev
  dsimp only [Ctot]; nlinarith

/-- Reflexivity of `≤_m^p`. -/
theorem redM_refl (A : Lang) : RedM A A := ⟨id, polyFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem redM_trans {A B C : Lang} (h₁ : RedM A B) (h₂ : RedM B C) : RedM A C :=
  let ⟨f, hf, hsf⟩ := h₁; let ⟨g, hg, hsg⟩ := h₂
  ⟨fun x => g (f x), polyFn_comp hg hf, fun x => by rw [hsf, hsg]⟩

/-- Reflexivity of `≤_{1-tt}^p`. -/
theorem red1TT_refl (A : Lang) : Red1TT A A := redM_imp_red1TT (redM_refl A)

/-- Transitivity of `≤_{1-tt}^p`. -/
theorem red1TT_trans {A B C : Lang} (h₁ : Red1TT A B) (h₂ : Red1TT B C) : Red1TT A C := by
  rcases h₁ with ⟨q₁, ev₁, hq₁, hev₁, hs₁⟩; rcases h₂ with ⟨q₂, ev₂, hq₂, hev₂, hs₂⟩
  refine ⟨fun x => q₂ (q₁ x), fun x b => ev₁ x (ev₂ (q₁ x) b), polyFn_comp hq₂ hq₁, ?_,
    fun x => by rw [hs₁, hs₂]⟩
  have hinner := polyFn_comp hev₂ (polyFn_pair (polyFn_comp hq₁ (polyFn_fst polyFn_id)) (polyFn_snd polyFn_id))
  exact polyFn_of_eq (polyFn_comp hev₁ (polyFn_pair (polyFn_fst polyFn_id) hinner)) fun z => by
    have hb : isTrueHead [ev₂ (q₁ (fstWord z)) (isTrueHead (sndWord z))] =
        ev₂ (q₁ (fstWord z)) (isTrueHead (sndWord z)) := by cases ev₂ _ _ <;> rfl
    simp [hb]

/-- Reflexivity of `≤_{btt}^p`. -/
theorem redBTT_refl (A : Lang) : RedBTT A A :=
  redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1) (red1TT_refl A))

/-- Transitivity of `≤_{btt}^p`. -/
theorem redBTT_trans {A B C : Lang} (h₁ : RedBTT A B) (h₂ : RedBTT B C) : RedBTT A C := by
  rcases h₁ with ⟨k₁, qs₁, ev₁, hq₁, he₁, hl₁, hs₁⟩
  rcases h₂ with ⟨k₂, qs₂, ev₂, hq₂, he₂, hl₂, hs₂⟩
  refine ⟨k₁ * k₂, fun x => (qs₁ x).flatMap qs₂,
    fun x bs => ev₁ x (sliceEvalList qs₂ ev₂ (qs₁ x) bs),
    polyFn_wordList_flatMap hq₁ hq₂,
    polyFn_of_eq (polyFn_comp he₁ (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_wordList_sliceEval hq₁ hq₂ he₂))) (fun z => by simp),
    fun x => ?_, fun x => by
      dsimp only; rw [hs₁, sliceEvalList_flatMap_map]; congr 1
      exact List.map_congr_left fun q _ => hs₂ q⟩
  calc ((qs₁ x).flatMap qs₂).length
      = ((qs₁ x).map (fun q => (qs₂ q).length)).sum := List.length_flatMap
    _ ≤ (qs₁ x).length * k₂ := by
        induction (qs₁ x) with
        | nil => simp
        | cons q ws ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
            Nat.one_mul]; have := hl₂ q; omega
    _ ≤ k₁ * k₂ := Nat.mul_le_mul_right k₂ (hl₁ x)

/-- Reflexivity of `≤_{ctt}^p`. -/
theorem redCTT_refl (A : Lang) : RedCTT A A := redM_imp_redCTT (redM_refl A)

/-- Transitivity of `≤_{ctt}^p`. -/
theorem redCTT_trans {A B C : Lang} (h₁ : RedCTT A B) (h₂ : RedCTT B C) : RedCTT A C := by
  rcases h₁ with ⟨qs₁, hq₁, hs₁⟩; rcases h₂ with ⟨qs₂, hq₂, hs₂⟩
  refine ⟨fun x => (qs₁ x).flatMap qs₂, polyFn_wordList_flatMap hq₁ hq₂, fun x => ?_⟩
  dsimp only; rw [hs₁]
  induction (qs₁ x) with
  | nil => simp
  | cons q ws ih => simp [List.flatMap_cons, List.map_append, hs₂ q, ih]

/-- Reflexivity of `≤_{dtt}^p`. -/
theorem redDTT_refl (A : Lang) : RedDTT A A := redM_imp_redDTT (redM_refl A)

/-- Transitivity of `≤_{dtt}^p`. -/
theorem redDTT_trans {A B C : Lang} (h₁ : RedDTT A B) (h₂ : RedDTT B C) : RedDTT A C := by
  rcases h₁ with ⟨qs₁, hq₁, hs₁⟩; rcases h₂ with ⟨qs₂, hq₂, hs₂⟩
  refine ⟨fun x => (qs₁ x).flatMap qs₂, polyFn_wordList_flatMap hq₁ hq₂, fun x => ?_⟩
  dsimp only; rw [hs₁]
  induction (qs₁ x) with
  | nil => simp
  | cons q ws ih => simp [List.flatMap_cons, List.map_append, hs₂ q, ih]

/-- Reflexivity of `≤_{tt}^p`. -/
theorem redTT_refl (A : Lang) : RedTT A A := redBTT_imp_redTT (redBTT_refl A)

/-- Transitivity of `≤_{tt}^p`. -/
theorem redTT_trans {A B C : Lang} (h₁ : RedTT A B) (h₂ : RedTT B C) : RedTT A C := by
  rcases h₁ with ⟨qs₁, ev₁, hq₁, he₁, hs₁⟩; rcases h₂ with ⟨qs₂, ev₂, hq₂, he₂, hs₂⟩
  refine ⟨fun x => (qs₁ x).flatMap qs₂, fun x bs => ev₁ x (sliceEvalList qs₂ ev₂ (qs₁ x) bs),
    polyFn_wordList_flatMap hq₁ hq₂,
    polyFn_of_eq (polyFn_comp he₁ (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_wordList_sliceEval hq₁ hq₂ he₂))) (fun z => by simp),
    fun x => by dsimp only; rw [hs₁, sliceEvalList_flatMap_map]; congr 1; exact List.map_congr_left fun q _ => hs₂ q⟩

/-- Reflexivity of `≤_T^p`. -/
theorem redT_refl (A : Lang) : RedT A A :=
  ⟨.oracleQuery (.var 0), 2, 0, rfl, fun x => ⟨0, [x], by simp [evalOW]⟩⟩

private theorem inlineOracle_poly {A B C : Lang} {p₁ p₂ : OWProg} {c₁ k₁ c₂ k₂ : Nat}
    (hcl₂ : Closed1 p₂ = true)
    (hs₁ : ∀ x : Word, ∃ r q, evalOW (c₁ * (x.length + 1) ^ k₁) B [x] p₁ = some ([A x], r, q))
    (hs₂ : ∀ w : Word, ∃ r q, evalOW (c₂ * (w.length + 1) ^ k₂) C [w] p₂ = some ([B w], r, q)) :
    ∃ Ctot dTot : Nat, ∀ x : Word, ∃ r q,
      evalOW (Ctot * (x.length + 1) ^ dTot) C [x] (inlineOracle p₂ p₁) = some ([A x], r, q) := by
  let d₁ := max k₁ 1; let dTot := d₁ + k₂ * d₁; let Mcoeff := c₁ + 1
  let Scoeff := c₂ * (Mcoeff + 1) ^ k₂; let Ctot := c₁ * (Scoeff + 4) + 1
  refine ⟨Ctot, dTot, fun x => ?_⟩
  obtain ⟨r₁, q₁, hr₁⟩ := hs₁ x
  obtain ⟨_, _, hqM⟩ := evalOW_bounds hr₁; simp only [envMax_singleton] at hqM
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ d₁ := by
    simpa using succ_pow_le_succ_pow (n := x.length) (a := 1) (b := d₁) (Nat.le_max_right _ _)
  have ht1 : c₁ * (x.length + 1) ^ k₁ ≤ c₁ * (x.length + 1) ^ d₁ :=
    Nat.mul_le_mul_left _ (succ_pow_le_succ_pow (Nat.le_max_left _ _))
  let M := Mcoeff * (x.length + 1) ^ d₁; let S := Scoeff * (x.length + 1) ^ (k₂ * d₁)
  have hsub_run : ∀ w : Word, w.length ≤ M → ∃ r q, evalOW S C [w] p₂ = some ([B w], r, q) := fun w hw => by
    obtain ⟨rw_, qw, hrw⟩ := hs₂ w
    have hle : c₂ * (w.length + 1) ^ k₂ ≤ S :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) _))
        (poly_comp_envelope c₂ k₂ Mcoeff d₁ x.length)
    exact ⟨_, _, evalOW_fuel_mono hle hrw⟩
  obtain ⟨r', q', hr'⟩ := (evalOW_and_loop_inlineOracle B C p₂ hcl₂ M S hsub_run _).1
    [x] p₁ [A x] r₁ q₁ hr₁ (fun w hw => by
      have hw0 : w.length ≤ x.length + c₁ * (x.length + 1) ^ k₁ := by have := hqM w hw; omega
      dsimp only [M, Mcoeff]; nlinarith)
  have h1s : 1 ≤ (x.length + 1) ^ (k₂ * d₁) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1t : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hbound : (c₁ * (x.length + 1) ^ k₁ - r₁) * (S + 4) + 1 ≤ Ctot * (x.length + 1) ^ dTot := by
    have hsub : c₁ * (x.length + 1) ^ k₁ - r₁ ≤ c₁ * (x.length + 1) ^ d₁ := by omega
    have hs4 : S + 4 ≤ (Scoeff + 4) * (x.length + 1) ^ (k₂ * d₁) := by dsimp only [S]; nlinarith
    calc (c₁ * (x.length + 1) ^ k₁ - r₁) * (S + 4) + 1
        ≤ (c₁ * (x.length + 1) ^ d₁) * ((Scoeff + 4) * (x.length + 1) ^ (k₂ * d₁)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hsub hs4) 1
      _ = c₁ * (Scoeff + 4) * (x.length + 1) ^ dTot + 1 := by dsimp only [dTot]; rw [Nat.pow_add]; ring
      _ ≤ Ctot * (x.length + 1) ^ dTot := by dsimp only [Ctot]; nlinarith
  exact ⟨_, _, evalOW_fuel_mono hbound hr'⟩

/-- Transitivity of `≤_T^p` via syntactic oracle inlining (`inlineOracle`). -/
theorem redT_trans {A B C : Lang} (h₁ : RedT A B) (h₂ : RedT B C) : RedT A C := by
  rcases h₁ with ⟨p₁, c₁, k₁, hcl₁, hs₁⟩; rcases h₂ with ⟨p₂, c₂, k₂, hcl₂, hs₂⟩
  obtain ⟨Ctot, dTot, hrun⟩ := inlineOracle_poly hcl₂ hs₁ hs₂
  exact ⟨inlineOracle p₂ p₁, Ctot, dTot, closedAt_inlineOracle hcl₂ p₁ hcl₁, hrun⟩

/-- Left-composition `RedM` with `RedKTT k` preserves the exact query bound `k`. -/
theorem redM_comp_redKTT {k : Nat} {A B C : Lang} (h₁ : RedM A B) (h₂ : RedKTT k B C) :
    RedKTT k A C := by
  rcases h₁ with ⟨f, hf, hsf⟩; rcases h₂ with ⟨qs, ev, hq, hev, hlen, hs⟩
  exact ⟨fun x => qs (f x), fun x bs => ev (f x) bs, polyFn_comp hq hf,
    polyFn_of_eq (polyFn_comp hev (polyFn_pair (polyFn_comp hf (polyFn_fst polyFn_id))
      (polyFn_snd polyFn_id))) (fun z => by simp),
    fun x => hlen (f x), fun x => by rw [hsf, hs]⟩

/-- Left-composition `RedM` with `RedKCTT k`. -/
theorem redM_comp_redKCTT {k : Nat} {A B C : Lang} (h₁ : RedM A B) (h₂ : RedKCTT k B C) :
    RedKCTT k A C :=
  let ⟨f, hf, hsf⟩ := h₁; let ⟨qs, hq, hlen, hs⟩ := h₂
  ⟨fun x => qs (f x), polyFn_comp hq hf, fun x => hlen (f x), fun x => by rw [hsf, hs]⟩

/-- Left-composition `RedM` with `RedKDTT k`. -/
theorem redM_comp_redKDTT {k : Nat} {A B C : Lang} (h₁ : RedM A B) (h₂ : RedKDTT k B C) :
    RedKDTT k A C :=
  let ⟨f, hf, hsf⟩ := h₁; let ⟨qs, hq, hlen, hs⟩ := h₂
  ⟨fun x => qs (f x), polyFn_comp hq hf, fun x => hlen (f x), fun x => by rw [hsf, hs]⟩

/-- Complementation invariance: every language `1-tt`-reduces to its complement. -/
theorem complLang_red1TT (A : Lang) : Red1TT A (complLang A) := by
  refine ⟨id, fun _ b => !b, polyFn_id, ?_, fun x => by simp [complLang]⟩
  exact polyFn_of_eq (polyFn_ite (polyFn_snd polyFn_id) (polyFn_const [false]) (polyFn_const [true]))
    fun z => by cases isTrueHead (sndWord z) <;> rfl

/-- Right-complementation invariance for `≤_{1-tt}^p`. -/
theorem red1TT_compl_right {A B : Lang} (h : Red1TT A B) : Red1TT A (complLang B) :=
  red1TT_trans h (complLang_red1TT B)

/-- Right-complementation invariance for `≤_{k-tt}^p`. -/
theorem redKTT_compl_right {k : Nat} {A B : Lang} (h : RedKTT k A B) : RedKTT k A (complLang B) := by
  rcases h with ⟨qs, ev, hq, hev, hlen, hs⟩
  have hflip : PolyFn (fun w : Word => w.map (!·)) := by
    let stepFn : Word → Word → Bool → Word := fun _ acc _ =>
      if (fstWord acc).isEmpty then acc
      else pairWord (fstWord acc).tail ((!isTrueHead (fstWord acc)) :: sndWord acc)
    have hstep : PolyFn (fun z => stepFn (fstWord z) (fstWord (sndWord z))
        (isTrueHead (sndWord (sndWord z)))) := by
      let accE := polyFn_fst (polyFn_snd polyFn_id)
      exact polyFn_of_eq
        (polyFn_ite (polyFn_isNil (polyFn_fst accE)) accE
          (polyFn_pair (polyFn_tailW (polyFn_fst accE))
            (polyFn_ite (polyFn_fst accE)
              (polyFn_consBit false (polyFn_snd accE))
              (polyFn_consBit true (polyFn_snd accE)))))
        fun z => by
          dsimp only [stepFn]
          cases (fstWord (fstWord (sndWord z))).isEmpty with
          | true => simp [isTrueHead]
          | false => cases isTrueHead (fstWord (fstWord (sndWord z))) <;> simp [isTrueHead]
    have hloop := polyFn_boundedLoop polyFn_id (polyFn_pair polyFn_id (polyFn_const [])) hstep
      (fun w acc => (fstWord acc).length + (sndWord acc).length ≤ w.length ∧
        acc = pairWord (fstWord acc) (sndWord acc)) 3 1
      (fun w acc h => by rw [h.2, pairWord_length]; simp only [Nat.pow_one]; omega)
      (fun w => by simp)
      (fun w acc _ h => by
        rcases h with ⟨hl, heq⟩; dsimp only [stepFn]
        cases hf : fstWord acc with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ⟨by simpa [hf] using hl, by simpa [hf] using heq⟩
        | cons b bs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
              sndWord_pairWord, List.tail_cons, List.length_cons]
            rw [hf, List.length_cons] at hl; exact ⟨by omega, by simp⟩)
    have hfold : ∀ (m : Nat) (bs rem acc : Word), bs.length = m → rem.length ≤ m →
        bs.foldl (stepFn []) (pairWord rem acc) = pairWord [] ((rem.map (!·)).reverse ++ acc) := by
      intro m; induction m with
      | zero => intro bs rem acc hb hr; cases bs <;> cases rem <;> simp at hb hr ⊢
      | succ m ih =>
          intro bs rem acc hb hr
          cases bs with
          | nil => simp at hb
          | cons b bs =>
              cases rem with
              | nil =>
                  have hnil : stepFn [] (pairWord [] acc) b = pairWord [] acc := by simp [stepFn]
                  rw [List.foldl_cons, hnil]; exact ih bs [] acc (by simp at hb; omega) (by simp)
              | cons r rs =>
                  have hr' : isTrueHead (r :: rs) = r := by cases r <;> rfl
                  have hcs : stepFn [] (pairWord (r :: rs) acc) b = pairWord rs ((!r) :: acc) := by
                    simp [stepFn, hr']
                  rw [List.foldl_cons, hcs]
                  simpa [List.reverse_cons, List.append_assoc] using
                    ih bs rs ((!r) :: acc) (by simp at hb; omega) (by simp at hr; omega)
    exact polyFn_of_eq (polyFn_comp polyFn_reverse (polyFn_snd hloop)) fun w => by
      have hf := hfold w.length w w [] rfl (Nat.le_refl _)
      have hst : stepFn w = stepFn [] := rfl; rw [hst, hf]; simp
  refine ⟨qs, fun x bs => ev x (bs.map (!·)), hq,
    polyFn_of_eq (polyFn_comp hev (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_comp hflip (polyFn_snd polyFn_id)))) (fun z => by simp),
    hlen, fun x => by rw [hs x]; congr 1; simp [complLang]⟩

/-- Right-complementation invariance for `≤_{btt}^p`, `≤_{tt}^p`, and `≤_T^p`. -/
theorem redBTT_compl_right {A B : Lang} (h : RedBTT A B) : RedBTT A (complLang B) :=
  let ⟨k, hk⟩ := h; ⟨k, redKTT_compl_right hk⟩

/-- Right-complementation invariance for `≤_{tt}^p`. -/
theorem redTT_compl_right {A B : Lang} (h : RedTT A B) : RedTT A (complLang B) :=
  redTT_trans h (redBTT_imp_redTT (redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1) (complLang_red1TT B))))

/-- Right-complementation invariance for `≤_T^p`. -/
theorem redT_compl_right {A B : Lang} (h : RedT A B) : RedT A (complLang B) :=
  redT_trans h (redTT_imp_redT (redBTT_imp_redTT
    (redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1) (complLang_red1TT B)))))

private theorem not_all_map_eq_any_compl (B : Lang) :
    ∀ ws : List Word, (!((ws.map B).all id)) = ((ws.map (complLang B)).any id)
  | [] => rfl
  | w :: ws => by
      have ih := not_all_map_eq_any_compl B ws
      simp only [List.map_cons, List.all_cons, List.any_cons, id_eq, Bool.not_and, complLang, ih]

/-- Exact De Morgan duality between `≤_{k-ctt}^p` and `≤_{k-dtt}^p`. -/
theorem redKCTT_compl_iff_redKDTT {k : Nat} {A B : Lang} :
    RedKCTT k A B ↔ RedKDTT k (complLang A) (complLang B) := by
  constructor
  · rintro ⟨qs, hq, hlen, hs⟩
    exact ⟨qs, hq, hlen, fun x => by simp only [complLang, hs x, not_all_map_eq_any_compl]⟩
  · rintro ⟨qs, hq, hlen, hs⟩
    exact ⟨qs, hq, hlen, fun x => by
      have h1 := congrArg (!·) (hs x)
      rw [← not_all_map_eq_any_compl] at h1
      simpa [complLang] using h1⟩

/-- Exact De Morgan duality between `≤_{ctt}^p` and `≤_{dtt}^p`. -/
theorem redCTT_compl_iff_redDTT {A B : Lang} :
    RedCTT A B ↔ RedDTT (complLang A) (complLang B) := by
  constructor
  · rintro ⟨qs, hq, hs⟩
    exact ⟨qs, hq, fun x => by simp only [complLang, hs x, not_all_map_eq_any_compl]⟩
  · rintro ⟨qs, hq, hs⟩
    exact ⟨qs, hq, fun x => by
      have h1 := congrArg (!·) (hs x)
      rw [← not_all_map_eq_any_compl] at h1
      simpa [complLang] using h1⟩

/-- `InP` is closed downward under adaptive polynomial-time Turing reductions `≤_T^p`. -/
theorem inP_closed_under_redT {A B : Lang} (hred : RedT A B) (hB : InP B) : InP A := by
  rcases hred with ⟨p₁, c₁, k₁, hcl₁, hs₁⟩; rcases hB with ⟨wB⟩
  obtain ⟨Ctot, dTot, hrun⟩ := inlineOracle_poly (C := fun _ => false) wB.closed1 hs₁
    (fun w => let ⟨r, hr⟩ := wB.spec w; ⟨r, [], hr⟩)
  have hof := oracleFree_inlineOracle wB.oracleFree p₁
  refine ⟨⟨inlineOracle wB.prog p₁, Ctot, dTot, hof, closedAt_inlineOracle wB.closed1 p₁ hcl₁,
    fun x => ?_⟩⟩
  obtain ⟨r, q, hr⟩ := hrun x
  have hqnil := (evalOW_and_loop_oracleFree_qlog _).1 _ _ _ _ _ _ hof hr
  exact ⟨r, by simpa [hqnil] using hr⟩

/-! ## Section 5: Concrete Hardness and Completeness Degrees -/

/-- `A` is `R`-hard for complexity class `C` iff every `B ∈ C` satisfies `R B A`. -/
def IsHard (C : Lang → Prop) (R : Lang → Lang → Prop) (A : Lang) : Prop :=
  ∀ B : Lang, C B → R B A

/-- `A` is `R`-complete for complexity class `C` iff `A ∈ C` and `A` is `R`-hard for `C`. -/
def IsComplete (C : Lang → Prop) (R : Lang → Lang → Prop) (A : Lang) : Prop :=
  C A ∧ IsHard C R A

/-- Monotonicity of `IsHard` under reducibility inclusion. -/
theorem isHard_mono {C : Lang → Prop} {R₁ R₂ : Lang → Lang → Prop}
    (himp : ∀ X Y, R₁ X Y → R₂ X Y) {A : Lang} (h : IsHard C R₁ A) : IsHard C R₂ A :=
  fun B hB => himp B A (h B hB)

/-- Monotonicity of `IsComplete` under reducibility inclusion. -/
theorem isComplete_mono {C : Lang → Prop} {R₁ R₂ : Lang → Lang → Prop}
    (himp : ∀ X Y, R₁ X Y → R₂ X Y) {A : Lang} (h : IsComplete C R₁ A) : IsComplete C R₂ A :=
  ⟨h.1, isHard_mono himp h.2⟩

/-- Completeness transfer from a `RedM`-hard language `K` across any `RedM`-left-closed `R`. -/
theorem isComplete_of_redM_hard {C : Lang → Prop} {R : Lang → Lang → Prop} {K A : Lang}
    (hK : IsHard C RedM K) (hA : C A)
    (hcomp : ∀ X Y Z, RedM X Y → R Y Z → R X Z) (hKA : R K A) : IsComplete C R A :=
  ⟨hA, fun B hB => hcomp B K A (hK B hB) hKA⟩

/-- Exact complement duality between `ctt`-completeness and `dtt`-completeness in any
complement-closed class `C` (in particular `InE`). -/
theorem isComplete_redCTT_iff_compl_redDTT {C : Lang → Prop}
    (hC_compl : ∀ L, C L → C (complLang L)) {A : Lang} :
    IsComplete C RedCTT A ↔ IsComplete C RedDTT (complLang A) := by
  have hcc : ∀ L : Lang, complLang (complLang L) = L := fun L => by funext x; simp [complLang]
  constructor
  · rintro ⟨hA, hhard⟩
    refine ⟨hC_compl A hA, fun B hB => ?_⟩
    have h1 := hhard (complLang B) (hC_compl B hB)
    simpa [hcc] using (redCTT_compl_iff_redDTT.mp h1)
  · rintro ⟨hA, hhard⟩
    refine ⟨by simpa [hcc] using hC_compl (complLang A) hA, fun B hB => ?_⟩
    exact redCTT_compl_iff_redDTT.mpr (hhard (complLang B) (hC_compl B hB))

end PNP.Watanabe87PolyReducibilityCore
