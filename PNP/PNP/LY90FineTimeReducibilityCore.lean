/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine-Grained Time-Bounded Cook and Karp Reducibility Core (Longpré–Young 1990)

This module builds the concrete clocked computation and fine-grained reducibility foundation for
formalizing Luc Longpré and Paul Young (1990), *"Cook reducibility is faster than Karp
reducibility in NP"* (*Journal of Computer and System Sciences* **41**(3):389–401,
`doi:10.1016/0022-0000(90)90026-h`; preliminary version in *3rd IEEE Structure in Complexity
Theory*, pp. 293–302, 1988, `doi:10.1109/sct.1988.5288`).

## Contents

1. **Binary Words & Self-Delimiting Pairing (Section 1):**
   Binary words `Word := List Bool`, self-delimiting unary prefixes (`unary`, `parseUnary`),
   pairing (`encPair`, `decPair`, `pairLeft`, `pairRight`), pure unary numerals (`natToUnary`),
   and canonical Boolean readout (`toBool`).
2. **Concrete Clocked Word Programs (`WordProg` / `OracleWordProg`) & Enumeration (Section 2):**
   A 14-constructor pure-functional bit-cost word machine (`WordProg`) with an explicit injective
   enumeration `encodeProg`/`decodeProg` (`decodeProg_encodeProg`), embedded into a 15-constructor
   oracle machine `OracleWordProg` whose `query` instruction explicitly charges `q.length + 1`
   steps per query. Proves strict step positivity, fuel boundedness, the physical output-length
   bound `y.length ≤ x.length + steps`, exact fuel monotonicity, and determinism. Defines
   `RunsIn`, `ComputesIn`, `DecidesIn`, `InDTIME`, `InP`, `InNP`, `InE`, and `InEXP` directly over
   `WordProg` with zero vacuous wrappers.
3. **Time-Bounded Karp (`ManyOneRedIn`) & Cook (`PolyTuringRedIn` / `CookRedIn`) Reductions
   (Section 3):**
   Proves exact composition laws for `ManyOneRedIn` and `PolyTuringRedIn` (via `substOracle`),
   embeds `ManyOneRedIn` into `PolyTuringRedIn`, proves the time-transfer impossibility principle
   (`karp_beats_lower_bound_impossible`), and establishes the `DTIME` Karp-collapse lemma
   (`inDTIME_manyOneRedIn_singletonOne`), demonstrating why escaping `DTIME(n^k)` is essential for
   separating Cook and Karp reduction times.
4. **Longpré–Young Prefix-Witness Oracle, Interval Padding & Combinators (Section 4):**
   Defines `ly90PrefixOracle` and `ly90IntervalPad`, proves `NP` preservation under polynomial
   padding (`ly90IntervalPad_inNP`) and prefix-witness closure (`ly90PrefixOracle_inNP`), proves
   `¬ InP` preservation (`ly90IntervalPad_not_inP`), and supplies verified `WordProg` combinators
   (`mkPairProg`, `notBoolProg`, `xorBoolOracle`, `allTrueProg`, `toUnaryLenProg`,
   `pow2UnaryProg`).
-/

namespace PNP.LY90

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Codecs -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- Self-delimiting unary prefix encoding `n` as `n` `true` bits terminated by one `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parses a leading `unary n` prefix, returning `(n, rest)` or `none` if no `false` occurs. -/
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
      simpa only [unary, List.replicate_succ, List.cons_append, parseUnary, Option.map_some] using
        congrArg (Option.map fun p : Nat × Word => (p.1 + 1, p.2)) ih

/-- Soundness of `parseUnary`: returning `some (n, rest)` forces `xs = unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          obtain ⟨rfl, rfl⟩ : n = 0 ∧ rest = xs := by simpa [parseUnary, eq_comm] using h
          simp [unary]
      | true =>
          rcases hp : parseUnary xs with _ | ⟨m, r⟩ <;> simp [parseUnary, hp] at h
          rcases h with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hp)

/-- Self-delimiting pair encoding of two binary words: `unary u.length ++ u ++ v`. -/
def encPair (u v : Word) : Word := unary u.length ++ u ++ v

/-- Exact bit-length of `encPair u v`. -/
@[simp] theorem encPair_length (u v : Word) :
    (encPair u v).length = 2 * u.length + 1 + v.length := by
  simp [encPair, unary]
  omega

/-- Decodes a self-delimiting pair `encPair u v` back into `(u, v)`. -/
def decPair (w : Word) : Option (Word × Word) :=
  match parseUnary w with
  | none => none
  | some (k, rest) =>
      if k ≤ rest.length then some (rest.take k, rest.drop k) else none

/-- `decPair` is a left inverse to `encPair`. -/
@[simp] theorem decPair_encPair (u v : Word) : decPair (encPair u v) = some (u, v) := by
  unfold decPair encPair
  rw [List.append_assoc, parseUnary_append]
  simp

/-- Soundness of `decPair`: `decPair w = some (u, v)` implies `w = encPair u v`. -/
theorem decPair_sound {w u v : Word} (h : decPair w = some (u, v)) : w = encPair u v := by
  unfold decPair at h
  cases hp : parseUnary w with
  | none => simp [hp] at h
  | some p =>
      obtain ⟨k, rest⟩ := p
      simp only [hp] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : (rest.take k).length = k := by simp [List.length_take, Nat.min_eq_left hle]
      rw [parseUnary_sound hp, encPair, hlen, List.append_assoc, List.take_append_drop]

/-- Total left projection from a self-delimiting pair (returns `[]` on malformed input). -/
def pairLeft (w : Word) : Word :=
  match decPair w with
  | some (u, _) => u
  | none => []

/-- Total right projection from a self-delimiting pair (returns `[]` on malformed input). -/
def pairRight (w : Word) : Word :=
  match decPair w with
  | some (_, v) => v
  | none => []

/-- Left projection recovers `u` from `encPair u v`. -/
@[simp] theorem pairLeft_encPair (u v : Word) : pairLeft (encPair u v) = u := by
  simp [pairLeft]

/-- Right projection recovers `v` from `encPair u v`. -/
@[simp] theorem pairRight_encPair (u v : Word) : pairRight (encPair u v) = v := by
  simp [pairRight]

/-- `pairLeft w` is never longer than `w`. -/
theorem pairLeft_length_le (w : Word) : (pairLeft w).length ≤ w.length := by
  unfold pairLeft decPair
  cases hp : parseUnary w with
  | none => simp
  | some p =>
      obtain ⟨k, rest⟩ := p
      have hw := parseUnary_sound hp
      dsimp only
      split_ifs with hle
      · rw [hw]; simp [unary]
      · simp

/-- `pairRight w` is never longer than `w`. -/
theorem pairRight_length_le (w : Word) : (pairRight w).length ≤ w.length := by
  unfold pairRight decPair
  cases hp : parseUnary w with
  | none => simp
  | some p =>
      obtain ⟨k, rest⟩ := p
      have hw := parseUnary_sound hp
      dsimp only
      split_ifs with hle
      · rw [hw]; simp [unary]; omega
      · simp

/-- Pure unary tally encoding of `n` as `n` copies of `true`. -/
def natToUnary (n : Nat) : Word := List.replicate n true

/-- Length of `natToUnary n` is `n`. -/
@[simp] theorem natToUnary_length (n : Nat) : (natToUnary n).length = n := by
  simp [natToUnary]

/-- Canonical Boolean decision readout of a word: `true` iff the leading bit is `true`. -/
def toBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Canonical 1-bit word encoding a Boolean decision. -/
def boolWord (b : Bool) : Word := [b]

/-- `toBool (boolWord b) = b`. -/
@[simp] theorem toBool_boolWord (b : Bool) : toBool (boolWord b) = b := by
  cases b <;> rfl

/-- Canonical singleton language `{[true]}` used for `DTIME` Karp-collapse sharpness. -/
def singletonOne (w : Word) : Bool := decide (w = [true])

/-- `singletonOne [true] = true` and `singletonOne [false] = false`. -/
@[simp] theorem singletonOne_boolWord (b : Bool) : singletonOne (boolWord b) = b := by
  cases b <;> rfl

/-! ## Section 2: Concrete Clocked `WordProg` / `OracleWordProg` & Enumeration -/

/-- Concrete 14-constructor pure-functional bit-cost word machine syntax.
Every operation pays explicit bit-length step costs, and `sim` provides a metered
universal interpreter whose simulated budget must be explicitly materialized in unary. -/
inductive WordProg : Type where
  | id : WordProg
  | const (w : Word) : WordProg
  | cons (b : Bool) (p : WordProg) : WordProg
  | tail (p : WordProg) : WordProg
  | rev (p : WordProg) : WordProg
  | comp (p₁ p₂ : WordProg) : WordProg
  | append (p₁ p₂ : WordProg) : WordProg
  | branch (cond pNil pF pT : WordProg) : WordProg
  | eq (p₁ p₂ : WordProg) : WordProg
  | unaryLen (p : WordProg) : WordProg
  | pairL (p : WordProg) : WordProg
  | pairR (p : WordProg) : WordProg
  | iter (step : WordProg) : WordProg
  | sim (pCode pInp pBudget : WordProg) : WordProg
  deriving DecidableEq, Repr

/-- Concrete clocked oracle word machine extending `WordProg` with an explicit `query`
instruction that charges `q.length + 1` steps per oracle call. -/
inductive OracleWordProg : Type where
  | id : OracleWordProg
  | const (w : Word) : OracleWordProg
  | cons (b : Bool) (p : OracleWordProg) : OracleWordProg
  | tail (p : OracleWordProg) : OracleWordProg
  | rev (p : OracleWordProg) : OracleWordProg
  | comp (p₁ p₂ : OracleWordProg) : OracleWordProg
  | append (p₁ p₂ : OracleWordProg) : OracleWordProg
  | branch (cond pNil pF pT : OracleWordProg) : OracleWordProg
  | eq (p₁ p₂ : OracleWordProg) : OracleWordProg
  | unaryLen (p : OracleWordProg) : OracleWordProg
  | pairL (p : OracleWordProg) : OracleWordProg
  | pairR (p : OracleWordProg) : OracleWordProg
  | iter (step : OracleWordProg) : OracleWordProg
  | sim (pCode pInp pBudget : OracleWordProg) : OracleWordProg
  | query (p : OracleWordProg) : OracleWordProg
  deriving DecidableEq, Repr

/-- Embeds any pure `WordProg` into `OracleWordProg` without oracle queries. -/
def embedProg : WordProg → OracleWordProg
  | .id => .id
  | .const w => .const w
  | .cons b p => .cons b (embedProg p)
  | .tail p => .tail (embedProg p)
  | .rev p => .rev (embedProg p)
  | .comp p₁ p₂ => .comp (embedProg p₁) (embedProg p₂)
  | .append p₁ p₂ => .append (embedProg p₁) (embedProg p₂)
  | .branch c pN pF pT => .branch (embedProg c) (embedProg pN) (embedProg pF) (embedProg pT)
  | .eq p₁ p₂ => .eq (embedProg p₁) (embedProg p₂)
  | .unaryLen p => .unaryLen (embedProg p)
  | .pairL p => .pairL (embedProg p)
  | .pairR p => .pairR (embedProg p)
  | .iter p => .iter (embedProg p)
  | .sim c i b => .sim (embedProg c) (embedProg i) (embedProg b)

/-- Encodes a binary word injectively into `Nat` via Cantor pairing. -/
def encodeWord : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 2 else 1) (encodeWord bs) + 1

/-- Left inverse to `encodeWord`. -/
def decodeWord : Nat → Word
  | 0 => []
  | n + 1 =>
      let p := Nat.unpair n
      have _ : p.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      (p.1 == 2) :: decodeWord p.2
termination_by n => n

/-- `decodeWord` is an exact left inverse to `encodeWord`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  induction w with
  | nil => simp [encodeWord, decodeWord]
  | cons b bs ih =>
      unfold encodeWord decodeWord
      simp only [Nat.unpair_pair]
      cases b <;> simp [ih]

/-- Encodes a `WordProg` injectively into `Nat` via Cantor pairing with tag-shifted payload. -/
def encodeProg : WordProg → Nat
  | .id => 0
  | .const w => 14 * encodeWord w + 1
  | .cons b p => 14 * Nat.pair (if b then 1 else 0) (encodeProg p) + 2
  | .tail p => 14 * encodeProg p + 3
  | .rev p => 14 * encodeProg p + 4
  | .comp p₁ p₂ => 14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 5
  | .append p₁ p₂ => 14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 6
  | .branch c pN pF pT =>
      14 * Nat.pair (Nat.pair (encodeProg c) (encodeProg pN))
        (Nat.pair (encodeProg pF) (encodeProg pT)) + 7
  | .eq p₁ p₂ => 14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 8
  | .unaryLen p => 14 * encodeProg p + 9
  | .pairL p => 14 * encodeProg p + 10
  | .pairR p => 14 * encodeProg p + 11
  | .iter p => 14 * encodeProg p + 12
  | .sim c i b =>
      14 * Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg b)) + 13

/-- Total decoder `Nat → WordProg` inverting `encodeProg` on every program. -/
def decodeProg (n : Nat) : WordProg :=
  if h0 : n = 0 then .id
  else
    let q := n / 14
    let r := n % 14
    have hq : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    match r with
    | 0 => .id
    | 1 => .const (decodeWord q)
    | 2 =>
        let p := Nat.unpair q
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .cons (p.1 == 1) (decodeProg p.2)
    | 3 => .tail (decodeProg q)
    | 4 => .rev (decodeProg q)
    | 5 =>
        let p := Nat.unpair q
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .comp (decodeProg p.1) (decodeProg p.2)
    | 6 =>
        let p := Nat.unpair q
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .append (decodeProg p.1) (decodeProg p.2)
    | 7 =>
        let p := Nat.unpair q
        let p1 := Nat.unpair p.1
        let p2 := Nat.unpair p.2
        have h11 : p1.1 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_left_le _)) hq
        have h12 : p1.2 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_left_le _)) hq
        have h21 : p2.1 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hq
        have h22 : p2.2 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hq
        .branch (decodeProg p1.1) (decodeProg p1.2) (decodeProg p2.1) (decodeProg p2.2)
    | 8 =>
        let p := Nat.unpair q
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .eq (decodeProg p.1) (decodeProg p.2)
    | 9 => .unaryLen (decodeProg q)
    | 10 => .pairL (decodeProg q)
    | 11 => .pairR (decodeProg q)
    | 12 => .iter (decodeProg q)
    | _ =>
        let p := Nat.unpair q
        let p2 := Nat.unpair p.2
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h21 : p2.1 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hq
        have h22 : p2.2 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hq
        .sim (decodeProg p.1) (decodeProg p2.1) (decodeProg p2.2)
termination_by n

/-- `decodeProg` is an exact left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : WordProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | id => simp [encodeProg, decodeProg]
  | const w =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeWord w + 1) / 14 = encodeWord w := by omega
      have hmod : (14 * encodeWord w + 1) % 14 = 1 := by omega
      simp [hdiv, hmod]
  | cons b p ih =>
      rw [encodeProg, decodeProg]
      have hne : 14 * Nat.pair (if b then 1 else 0) (encodeProg p) + 2 ≠ 0 := by omega
      have hdiv : (14 * Nat.pair (if b then 1 else 0) (encodeProg p) + 2) / 14 =
          Nat.pair (if b then 1 else 0) (encodeProg p) := by omega
      have hmod : (14 * Nat.pair (if b then 1 else 0) (encodeProg p) + 2) % 14 = 2 := by omega
      simp only [hne, ↓reduceDIte, hdiv, hmod, Nat.unpair_pair, ih]
      cases b <;> rfl
  | tail p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 3) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 3) % 14 = 3 := by omega
      simp [hdiv, hmod, ih]
  | rev p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 4) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 4) % 14 = 4 := by omega
      simp [hdiv, hmod, ih]
  | comp p₁ p₂ ih₁ ih₂ =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 5) / 14 =
          Nat.pair (encodeProg p₁) (encodeProg p₂) := by omega
      have hmod : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 5) % 14 = 5 := by omega
      simp [hdiv, hmod, ih₁, ih₂]
  | append p₁ p₂ ih₁ ih₂ =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 6) / 14 =
          Nat.pair (encodeProg p₁) (encodeProg p₂) := by omega
      have hmod : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 6) % 14 = 6 := by omega
      simp [hdiv, hmod, ih₁, ih₂]
  | branch c pN pF pT ihc ihN ihF ihT =>
      rw [encodeProg, decodeProg]
      set m := Nat.pair (Nat.pair (encodeProg c) (encodeProg pN))
        (Nat.pair (encodeProg pF) (encodeProg pT))
      have hdiv : (14 * m + 7) / 14 = m := by omega
      have hmod : (14 * m + 7) % 14 = 7 := by omega
      simp [hdiv, hmod, m, ihc, ihN, ihF, ihT]
  | eq p₁ p₂ ih₁ ih₂ =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 8) / 14 =
          Nat.pair (encodeProg p₁) (encodeProg p₂) := by omega
      have hmod : (14 * Nat.pair (encodeProg p₁) (encodeProg p₂) + 8) % 14 = 8 := by omega
      simp [hdiv, hmod, ih₁, ih₂]
  | unaryLen p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 9) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 9) % 14 = 9 := by omega
      simp [hdiv, hmod, ih]
  | pairL p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 10) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 10) % 14 = 10 := by omega
      simp [hdiv, hmod, ih]
  | pairR p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 11) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 11) % 14 = 11 := by omega
      simp [hdiv, hmod, ih]
  | iter p ih =>
      rw [encodeProg, decodeProg]
      have hdiv : (14 * encodeProg p + 12) / 14 = encodeProg p := by omega
      have hmod : (14 * encodeProg p + 12) % 14 = 12 := by omega
      simp [hdiv, hmod, ih]
  | sim c i b ihc ihi ihb =>
      rw [encodeProg, decodeProg]
      set m := Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg b))
      have hdiv : (14 * m + 13) / 14 = m := by omega
      have hmod : (14 * m + 13) % 14 = 13 := by omega
      simp [hdiv, hmod, m, ihc, ihi, ihb]

/-- Helper enforcing the exact step budget `cost ≤ fuel`. -/
def guardSteps (fuel cost : Nat) (y : Word) : Option (Word × Nat) :=
  if cost ≤ fuel then some (y, cost) else none

/-- `guardSteps` returns `some (y, t)` iff `cost ≤ fuel ∧ t = cost`. -/
@[simp] theorem guardSteps_eq_some {fuel cost : Nat} {y out : Word} {t : Nat} :
    guardSteps fuel cost y = some (out, t) ↔ cost ≤ fuel ∧ out = y ∧ t = cost := by
  unfold guardSteps
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

private theorem lex_of_le_lt {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ hb

/-- Exact fuel-metered operational semantics of `OracleWordProg` relative to oracle `O`.
Every `query` pays `q.length + 1` steps for writing and reading query `q`, and `sim` runs
pure `WordProg` code `decodeProg code.length` for exact unary budget `bud.length`. -/
def evalOracleProg (O : Word → Bool) (fuel : Nat) (p : OracleWordProg) (x : Word) :
    Option (Word × Nat) :=
  match p with
  | .id => guardSteps fuel 1 x
  | .const w => guardSteps fuel (w.length + 1) w
  | .cons b p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + 1) (b :: r.1)
  | .tail p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + 1) r.1.tail
  | .rev p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + r.1.length + 1) r.1.reverse
  | .comp p₁ p₂ =>
      match evalOracleProg O fuel p₁ x with
      | none => none
      | some r₁ =>
          match evalOracleProg O (fuel - r₁.2) p₂ r₁.1 with
          | none => none
          | some r₂ => guardSteps fuel (r₁.2 + r₂.2) r₂.1
  | .append p₁ p₂ =>
      match evalOracleProg O fuel p₁ x with
      | none => none
      | some r₁ =>
          match evalOracleProg O (fuel - r₁.2) p₂ x with
          | none => none
          | some r₂ => guardSteps fuel (r₁.2 + r₂.2 + r₁.1.length + r₂.1.length + 1) (r₁.1 ++ r₂.1)
  | .branch cond pNil pF pT =>
      match evalOracleProg O fuel cond x with
      | none => none
      | some rc =>
          match rc.1 with
          | [] =>
              match evalOracleProg O (fuel - rc.2 - 1) pNil x with
              | none => none
              | some rb => guardSteps fuel (rc.2 + rb.2 + 1) rb.1
          | false :: _ =>
              match evalOracleProg O (fuel - rc.2 - 1) pF x with
              | none => none
              | some rb => guardSteps fuel (rc.2 + rb.2 + 1) rb.1
          | true :: _ =>
              match evalOracleProg O (fuel - rc.2 - 1) pT x with
              | none => none
              | some rb => guardSteps fuel (rc.2 + rb.2 + 1) rb.1
  | .eq p₁ p₂ =>
      match evalOracleProg O fuel p₁ x with
      | none => none
      | some r₁ =>
          match evalOracleProg O (fuel - r₁.2) p₂ x with
          | none => none
          | some r₂ =>
              guardSteps fuel (r₁.2 + r₂.2 + min r₁.1.length r₂.1.length + 1) [decide (r₁.1 = r₂.1)]
  | .unaryLen p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + r.1.length + 1) (unary r.1.length)
  | .pairL p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + r.1.length + 1) (pairLeft r.1)
  | .pairR p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + r.1.length + 1) (pairRight r.1)
  | .iter step =>
      match x with
      | [] => guardSteps fuel 1 []
      | false :: bs => guardSteps fuel 1 (false :: bs)
      | true :: bs =>
          if h0 : fuel = 0 then none
          else
            match evalOracleProg O (fuel - 1) step (true :: bs) with
            | none => none
            | some r₁ =>
                match evalOracleProg O (fuel - 1 - r₁.2) (.iter step) r₁.1 with
                | none => none
                | some r₂ => guardSteps fuel (1 + r₁.2 + r₂.2) r₂.1
  | .sim pCode pInp pBudget =>
      match evalOracleProg O fuel pCode x with
      | none => none
      | some rc =>
          match evalOracleProg O (fuel - rc.2) pInp x with
          | none => none
          | some ri =>
              match evalOracleProg O (fuel - rc.2 - ri.2) pBudget x with
              | none => none
              | some rb =>
                  let rem := fuel - rc.2 - ri.2 - rb.2
                  if hbud : rb.1.length < rem then
                    have _ : rb.1.length < fuel := by omega
                    match evalOracleProg (fun _ => false) rb.1.length
                        (embedProg (decodeProg rc.1.length)) ri.1 with
                    | some rs =>
                        guardSteps fuel
                          (rc.2 + ri.2 + rb.2 + 2 * rs.2 + rs.1.length + 5)
                          (true :: encPair (unary rs.2) rs.1)
                    | none =>
                        guardSteps fuel (rc.2 + ri.2 + rb.2 + rb.1.length + 2) [false]
                  else none
  | .query p' =>
      match evalOracleProg O fuel p' x with
      | none => none
      | some r => guardSteps fuel (r.2 + r.1.length + 1) [O r.1]
termination_by (fuel, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Exact fuel-metered operational semantics of pure `WordProg`, defined directly via
`evalOracleProg` on `embedProg p` (oracle-independent by `evalOracleProg_embedProg`). -/
def evalWordProg (fuel : Nat) (p : WordProg) (x : Word) : Option (Word × Nat) :=
  evalOracleProg (fun _ => false) fuel (embedProg p) x

/-- Embedded pure programs evaluate identically under every oracle `O`. -/
theorem evalOracleProg_embedProg (O : Word → Bool) (fuel : Nat) (p : WordProg) (x : Word) :
    evalOracleProg O fuel (embedProg p) x = evalWordProg fuel p x := by
  unfold evalWordProg
  cases p with
  | id | const _ => simp [embedProg, evalOracleProg]
  | cons b p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | tail p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | rev p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | comp p₁ p₂ =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih1 := evalOracleProg_embedProg O fuel p₁ x
      unfold evalWordProg at ih1; rw [ih1]
      cases h1 : evalOracleProg (fun _ => false) fuel (embedProg p₁) x with
      | none => rfl
      | some r1 =>
          have ih2 := evalOracleProg_embedProg O (fuel - r1.2) p₂ r1.1
          unfold evalWordProg at ih2; simp only [ih2]
  | append p₁ p₂ =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih1 := evalOracleProg_embedProg O fuel p₁ x
      unfold evalWordProg at ih1; rw [ih1]
      cases h1 : evalOracleProg (fun _ => false) fuel (embedProg p₁) x with
      | none => rfl
      | some r1 =>
          have ih2 := evalOracleProg_embedProg O (fuel - r1.2) p₂ x
          unfold evalWordProg at ih2; simp only [ih2]
  | branch c pN pF pT =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ihc := evalOracleProg_embedProg O fuel c x
      unfold evalWordProg at ihc; rw [ihc]
      cases hc : evalOracleProg (fun _ => false) fuel (embedProg c) x with
      | none => rfl
      | some rc =>
          cases hrc : rc.1 with
          | nil =>
              have ih := evalOracleProg_embedProg O (fuel - rc.2 - 1) pN x
              unfold evalWordProg at ih; simp only [hrc, ih]
          | cons b _ =>
              cases b with
              | false =>
                  have ih := evalOracleProg_embedProg O (fuel - rc.2 - 1) pF x
                  unfold evalWordProg at ih; simp only [hrc, ih]
              | true =>
                  have ih := evalOracleProg_embedProg O (fuel - rc.2 - 1) pT x
                  unfold evalWordProg at ih; simp only [hrc, ih]
  | eq p₁ p₂ =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih1 := evalOracleProg_embedProg O fuel p₁ x
      unfold evalWordProg at ih1; rw [ih1]
      cases h1 : evalOracleProg (fun _ => false) fuel (embedProg p₁) x with
      | none => rfl
      | some r1 =>
          have ih2 := evalOracleProg_embedProg O (fuel - r1.2) p₂ x
          unfold evalWordProg at ih2; simp only [ih2]
  | unaryLen p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | pairL p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | pairR p' =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ih := evalOracleProg_embedProg O fuel p' x
      unfold evalWordProg at ih; rw [ih]
  | iter step =>
      cases x with
      | nil => rw [embedProg, evalOracleProg, evalOracleProg]
      | cons b bs =>
          cases b with
          | false => rw [embedProg, evalOracleProg, evalOracleProg]
          | true =>
              rw [embedProg, evalOracleProg, evalOracleProg]
              by_cases h0 : fuel = 0
              · simp [h0]
              · simp only [h0, ↓reduceDIte]
                have ih1 := evalOracleProg_embedProg O (fuel - 1) step (true :: bs)
                unfold evalWordProg at ih1; rw [ih1]
                cases h1 : evalOracleProg (fun _ => false) (fuel - 1) (embedProg step) (true :: bs) with
                | none => rfl
                | some r1 =>
                    have ih2 := evalOracleProg_embedProg O (fuel - 1 - r1.2) (.iter step) r1.1
                    unfold evalWordProg at ih2
                    rw [embedProg] at ih2
                    simp only [ih2]
  | sim c i b =>
      rw [embedProg, evalOracleProg, evalOracleProg]
      have ihc := evalOracleProg_embedProg O fuel c x
      unfold evalWordProg at ihc; rw [ihc]
      cases hc : evalOracleProg (fun _ => false) fuel (embedProg c) x with
      | none => rfl
      | some rc =>
          have ihi := evalOracleProg_embedProg O (fuel - rc.2) i x
          unfold evalWordProg at ihi; simp only [ihi]
          cases hi : evalOracleProg (fun _ => false) (fuel - rc.2) (embedProg i) x with
          | none => rfl
          | some ri =>
              have ihb := evalOracleProg_embedProg O (fuel - rc.2 - ri.2) b x
              unfold evalWordProg at ihb; simp only [ihb]
termination_by (fuel, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Step positivity, fuel boundedness, and physical output-length bound `r.1.length ≤ x.length + r.2`
for `evalOracleProg`. -/
theorem evalOracleProg_invariants (O : Word → Bool) (fuel : Nat) (p : OracleWordProg) (x : Word) :
    ∀ {r : Word × Nat}, evalOracleProg O fuel p x = some r →
      1 ≤ r.2 ∧ r.2 ≤ fuel ∧ r.1.length ≤ x.length + r.2 := by
  cases p with
  | id | const _ =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
      exact ⟨by omega, hle, by omega⟩
  | cons b p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have ih1 := evalOracleProg_invariants O fuel p' x h1
          simp only [List.length_cons]
          exact ⟨by omega, hle, by omega⟩
  | tail p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have ih1 := evalOracleProg_invariants O fuel p' x h1
          have htl : r1.1.tail.length ≤ r1.1.length := by cases r1.1 <;> simp
          exact ⟨by omega, hle, by omega⟩
  | rev p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have ih1 := evalOracleProg_invariants O fuel p' x h1
          simp only [List.length_reverse]
          exact ⟨by omega, hle, by omega⟩
  | comp p₁ p₂ =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel - r1.2) p₂ r1.1 with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              have ih1 := evalOracleProg_invariants O fuel p₁ x h1
              have ih2 := evalOracleProg_invariants O (fuel - r1.2) p₂ r1.1 h2
              exact ⟨by omega, hle, by omega⟩
  | append p₁ p₂ =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              simp only [List.length_append]
              exact ⟨by omega, hle, by omega⟩
  | branch cond pNil pF pT =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases hc : evalOracleProg O fuel cond x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          cases hrc : rc.1 with
          | nil =>
              simp only [hrc] at h
              cases hb : evalOracleProg O (fuel - rc.2 - 1) pNil x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                  have ihb := evalOracleProg_invariants O (fuel - rc.2 - 1) pNil x hb
                  exact ⟨by omega, hle, by omega⟩
          | cons b _ =>
              simp only [hrc] at h
              cases b with
              | false =>
                  cases hb : evalOracleProg O (fuel - rc.2 - 1) pF x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      have ihb := evalOracleProg_invariants O (fuel - rc.2 - 1) pF x hb
                      exact ⟨by omega, hle, by omega⟩
              | true =>
                  cases hb : evalOracleProg O (fuel - rc.2 - 1) pT x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      have ihb := evalOracleProg_invariants O (fuel - rc.2 - 1) pT x hb
                      exact ⟨by omega, hle, by omega⟩
  | eq p₁ p₂ =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              simp only [List.length_singleton]
              exact ⟨by omega, hle, by omega⟩
  | unaryLen p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          simp only [unary_length]
          exact ⟨by omega, hle, by omega⟩
  | pairL p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have hpl := pairLeft_length_le r1.1
          exact ⟨by omega, hle, by omega⟩
  | pairR p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have hpr := pairRight_length_le r1.1
          exact ⟨by omega, hle, by omega⟩
  | iter step =>
      intro ⟨y, t⟩ h; dsimp only
      cases x with
      | nil =>
          rw [evalOracleProg] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact ⟨by omega, hle, by omega⟩
      | cons b bs =>
          cases b with
          | false =>
              rw [evalOracleProg] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              exact ⟨by omega, hle, by omega⟩
          | true =>
              rw [evalOracleProg] at h
              by_cases h0 : fuel = 0
              · simp [h0] at h
              · simp only [h0, ↓reduceDIte] at h
                cases h1 : evalOracleProg O (fuel - 1) step (true :: bs) with
                | none => simp [h1] at h
                | some r1 =>
                    simp only [h1] at h
                    cases h2 : evalOracleProg O (fuel - 1 - r1.2) (.iter step) r1.1 with
                    | none => simp [h2] at h
                    | some r2 =>
                        simp only [h2] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        have ih1 := evalOracleProg_invariants O (fuel - 1) step (true :: bs) h1
                        have ih2 := evalOracleProg_invariants O (fuel - 1 - r1.2) (.iter step) r1.1 h2
                        exact ⟨by omega, hle, by omega⟩
  | sim pCode pInp pBudget =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases hc : evalOracleProg O fuel pCode x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          cases hi : evalOracleProg O (fuel - rc.2) pInp x with
          | none => simp [hi] at h
          | some ri =>
              simp only [hi] at h
              cases hb : evalOracleProg O (fuel - rc.2 - ri.2) pBudget x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  by_cases hbud : rb.1.length < fuel - rc.2 - ri.2 - rb.2
                  · simp only [hbud, ↓reduceDIte] at h
                    cases hs : evalOracleProg (fun _ => false) rb.1.length
                        (embedProg (decodeProg rc.1.length)) ri.1 with
                    | none =>
                        simp only [hs] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        simp only [List.length_singleton]
                        exact ⟨by omega, hle, by omega⟩
                    | some rs =>
                        simp only [hs] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        simp only [List.length_cons, encPair_length, unary_length]
                        exact ⟨by omega, hle, by omega⟩
                  · simp [hbud] at h
  | query p' =>
      intro ⟨y, t⟩ h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg O fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          simp only [List.length_singleton]
          exact ⟨by omega, hle, by omega⟩
termination_by (fuel, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Exact fuel monotonicity for `evalOracleProg`. -/
theorem evalOracleProg_mono (O : Word → Bool) {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (p : OracleWordProg) (x : Word) :
    ∀ {r : Word × Nat}, evalOracleProg O fuel₁ p x = some r →
      evalOracleProg O fuel₂ p x = some r := by
  cases p with
  | id | const _ =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      obtain ⟨h1, rfl, rfl⟩ := guardSteps_eq_some.mp h
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | cons b p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | tail p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | rev p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | comp p₁ p₂ =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel₁ - r1.2) p₂ r1.1 with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              simp only [evalOracleProg_mono O hle p₁ x h1,
                evalOracleProg_mono O (fuel₂ := fuel₂ - r1.2) (by omega) p₂ r1.1 h2]
              obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | append p₁ p₂ =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel₁ - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              simp only [evalOracleProg_mono O hle p₁ x h1,
                evalOracleProg_mono O (fuel₂ := fuel₂ - r1.2) (by omega) p₂ x h2]
              obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | branch cond pNil pF pT =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases hc : evalOracleProg O fuel₁ cond x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          simp only [evalOracleProg_mono O hle cond x hc]
          cases hrc : rc.1 with
          | nil =>
              simp only [hrc] at h ⊢
              cases hb : evalOracleProg O (fuel₁ - rc.2 - 1) pNil x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  simp only [evalOracleProg_mono O (fuel₂ := fuel₂ - rc.2 - 1) (by omega) pNil x hb]
                  obtain ⟨h0, rfl, rfl⟩ := guardSteps_eq_some.mp h
                  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          | cons b _ =>
              simp only [hrc] at h ⊢
              cases b with
              | false =>
                  cases hb : evalOracleProg O (fuel₁ - rc.2 - 1) pF x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      simp only [evalOracleProg_mono O (fuel₂ := fuel₂ - rc.2 - 1) (by omega) pF x hb]
                      obtain ⟨h0, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
              | true =>
                  cases hb : evalOracleProg O (fuel₁ - rc.2 - 1) pT x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      simp only [evalOracleProg_mono O (fuel₂ := fuel₂ - rc.2 - 1) (by omega) pT x hb]
                      obtain ⟨h0, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | eq p₁ p₂ =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg O (fuel₁ - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              simp only [evalOracleProg_mono O hle p₁ x h1,
                evalOracleProg_mono O (fuel₂ := fuel₂ - r1.2) (by omega) p₂ x h2]
              obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | unaryLen p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | pairL p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | pairR p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | iter step =>
      intro ⟨y, t⟩ h
      cases x with
      | nil =>
          rw [evalOracleProg] at h ⊢
          obtain ⟨h1, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | cons b bs =>
          cases b with
          | false =>
              rw [evalOracleProg] at h ⊢
              obtain ⟨h1, rfl, rfl⟩ := guardSteps_eq_some.mp h
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          | true =>
              rw [evalOracleProg] at h ⊢
              by_cases h0 : fuel₁ = 0
              · simp [h0] at h
              · have h0₂ : fuel₂ ≠ 0 := by omega
                simp only [h0, h0₂, ↓reduceDIte] at h ⊢
                cases h1 : evalOracleProg O (fuel₁ - 1) step (true :: bs) with
                | none => simp [h1] at h
                | some r1 =>
                    simp only [h1] at h
                    cases h2 : evalOracleProg O (fuel₁ - 1 - r1.2) (.iter step) r1.1 with
                    | none => simp [h2] at h
                    | some r2 =>
                        simp only [h2] at h
                        simp only [evalOracleProg_mono O (fuel₂ := fuel₂ - 1) (by omega) step (true :: bs) h1,
                          evalOracleProg_mono O (fuel₂ := fuel₂ - 1 - r1.2) (by omega) (.iter step) r1.1 h2]
                        obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | sim pCode pInp pBudget =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases hc : evalOracleProg O fuel₁ pCode x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          cases hi : evalOracleProg O (fuel₁ - rc.2) pInp x with
          | none => simp [hi] at h
          | some ri =>
              simp only [hi] at h
              cases hb : evalOracleProg O (fuel₁ - rc.2 - ri.2) pBudget x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  by_cases hbud : rb.1.length < fuel₁ - rc.2 - ri.2 - rb.2
                  · have hbud2 : rb.1.length < fuel₂ - rc.2 - ri.2 - rb.2 := by omega
                    simp only [evalOracleProg_mono O hle pCode x hc,
                      evalOracleProg_mono O (fuel₂ := fuel₂ - rc.2) (by omega) pInp x hi,
                      evalOracleProg_mono O (fuel₂ := fuel₂ - rc.2 - ri.2) (by omega) pBudget x hb]
                    simp only [hbud, hbud2, ↓reduceDIte] at h ⊢
                    cases hs : evalOracleProg (fun _ => false) rb.1.length
                        (embedProg (decodeProg rc.1.length)) ri.1 with
                    | none =>
                        simp only [hs] at h ⊢
                        obtain ⟨h0, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
                    | some rs =>
                        simp only [hs] at h ⊢
                        obtain ⟨h0, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
                  · simp [hbud] at h
  | query p' =>
      intro ⟨y, t⟩ h
      rw [evalOracleProg] at h ⊢
      cases h1 : evalOracleProg O fuel₁ p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          simp only [evalOracleProg_mono O hle p' x h1]
          obtain ⟨hc, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
termination_by (fuel₁, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Every halting `WordProg` run consumes at least one step. -/
theorem evalWordProg_steps_pos {fuel : Nat} {p : WordProg} {x y : Word} {t : Nat}
    (h : evalWordProg fuel p x = some (y, t)) : 1 ≤ t :=
  (evalOracleProg_invariants (fun _ => false) fuel (embedProg p) x h).1

/-- Every halting `WordProg` run stays within its fuel budget. -/
theorem evalWordProg_steps_le {fuel : Nat} {p : WordProg} {x y : Word} {t : Nat}
    (h : evalWordProg fuel p x = some (y, t)) : t ≤ fuel :=
  (evalOracleProg_invariants (fun _ => false) fuel (embedProg p) x h).2.1

/-- Fundamental physical output-length bound: `y.length ≤ x.length + t`. -/
theorem evalWordProg_output_len_le {fuel : Nat} {p : WordProg} {x y : Word} {t : Nat}
    (h : evalWordProg fuel p x = some (y, t)) : y.length ≤ x.length + t :=
  (evalOracleProg_invariants (fun _ => false) fuel (embedProg p) x h).2.2

/-- Exact fuel monotonicity for `evalWordProg`. -/
theorem evalWordProg_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂) (p : WordProg) (x : Word)
    {r : Word × Nat} (h : evalWordProg fuel₁ p x = some r) : evalWordProg fuel₂ p x = some r :=
  evalOracleProg_mono (fun _ => false) hle (embedProg p) x h

/-- Determinism of `evalOracleProg` across arbitrary fuel budgets. -/
theorem evalOracleProg_det {O : Word → Bool} {f₁ f₂ : Nat} {p : OracleWordProg} {x : Word}
    {r₁ r₂ : Word × Nat}
    (h₁ : evalOracleProg O f₁ p x = some r₁) (h₂ : evalOracleProg O f₂ p x = some r₂) :
    r₁ = r₂ := by
  have hm₁ := evalOracleProg_mono O (Nat.le_max_left f₁ f₂) p x h₁
  have hm₂ := evalOracleProg_mono O (Nat.le_max_right f₁ f₂) p x h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- Determinism of `evalWordProg` across arbitrary fuel budgets. -/
theorem evalWordProg_det {f₁ f₂ : Nat} {p : WordProg} {x : Word} {r₁ r₂ : Word × Nat}
    (h₁ : evalWordProg f₁ p x = some r₁) (h₂ : evalWordProg f₂ p x = some r₂) : r₁ = r₂ :=
  evalOracleProg_det h₁ h₂

/-- Exact time-bounded halting predicate: `p` halts on every `x` within `t x.length` steps. -/
def RunsIn (p : WordProg) (t : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ y s, evalWordProg (t x.length) p x = some (y, s)

/-- Exact time-bounded function computation predicate. -/
def ComputesIn (p : WordProg) (f : Word → Word) (t : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ s, evalWordProg (t x.length) p x = some (f x, s)

/-- Exact time-bounded language decision predicate. -/
def DecidesIn (p : WordProg) (L : Word → Bool) (t : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ y s, evalWordProg (t x.length) p x = some (y, s) ∧ toBool y = L x

/-- Deterministic time class `DTIME(t)` realized directly by concrete `WordProg`s. -/
def InDTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : WordProg, DecidesIn p L t

/-- Polynomial time `P = ⋃_{c,k} DTIME(c * (n + 1)^k)`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ c k : Nat, InDTIME (fun n => c * (n + 1) ^ k) L

/-- Nondeterministic polynomial time `NP` via concrete total polynomial-time `WordProg`
verifiers `v` taking self-delimiting pairs `encPair x w`:
1. `v` halts on every `(x, w)` within `ct * (x.length + w.length + 1)^kt` steps;
2. completeness with polynomial witness bound `w.length ≤ cw * (x.length + 1)^kw`;
3. soundness for all witnesses `w`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ (v : WordProg) (cw kw ct kt : Nat),
    (∀ x w : Word, ∃ y s,
      evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s)) ∧
    (∀ x : Word, L x = true →
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        ∃ y s, evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s) ∧
          toBool y = true) ∧
    (∀ x w y s,
      evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s) →
      toBool y = true → L x = true)

/-- Linear-exponential time `E = ⋃_{c,d} DTIME(c * 2^(d * n))`. -/
def InE (L : Word → Bool) : Prop :=
  ∃ c d : Nat, InDTIME (fun n => c * 2 ^ (d * n)) L

/-- Full exponential time `EXP = ⋃_{c,k} DTIME(c * 2^((n + 1)^k))`. -/
def InEXP (L : Word → Bool) : Prop :=
  ∃ c k : Nat, InDTIME (fun n => c * 2 ^ ((n + 1) ^ k)) L

/-- Monotonicity of `InDTIME` in the step bound. -/
theorem inDTIME_mono {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (hle : ∀ n, t₁ n ≤ t₂ n) (h : InDTIME t₁ L) : InDTIME t₂ L := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun x => ?_⟩
  obtain ⟨y, s, hs, htb⟩ := hp x
  exact ⟨y, s, evalWordProg_mono (hle x.length) p x hs, htb⟩

/-- Every `InP` language belongs to `InNP`. -/
theorem inP_subset_inNP {L : Word → Bool} (h : InP L) : InNP L := by
  obtain ⟨c, k, p, hp⟩ := h
  have hrun : ∀ x w : Word,
      let F := (c + 6) * (x.length + w.length + 1) ^ (k + 1)
      ∃ y s, evalWordProg F (.comp (.pairL .id) p) (encPair x w) = some (y, s) ∧ toBool y = L x := by
    intro x w
    obtain ⟨y, s, hs, htb⟩ := hp x
    have hsle := evalWordProg_steps_le hs
    dsimp only at hsle
    set N := x.length + w.length + 1
    set F := (c + 6) * N ^ (k + 1)
    have hN : x.length + 1 ≤ N := by omega
    have hpow : (x.length + 1) ^ k ≤ N ^ (k + 1) :=
      le_trans (Nat.pow_le_pow_left hN k) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    have hlin : N ≤ N ^ (k + 1) := Nat.le_self_pow (by omega : k + 1 ≠ 0) N
    have hbound : (2 * x.length + 1 + w.length) + 2 + s ≤ F := by
      have h1 : c * (x.length + 1) ^ k ≤ c * N ^ (k + 1) := Nat.mul_le_mul_left c hpow
      have h2 : 6 * (x.length + w.length + 1) ≤ 6 * N ^ (k + 1) := Nat.mul_le_mul_left 6 hlin
      have hF : F = c * N ^ (k + 1) + 6 * N ^ (k + 1) := by simp only [F]; ring
      omega
    have h1 : evalOracleProg (fun _ => false) F (embedProg (.pairL .id)) (encPair x w) =
        some (x, (2 * x.length + 1 + w.length) + 2) := by
      rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
      have hid : guardSteps F 1 (encPair x w) = some (encPair x w, 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hid, pairLeft_encPair, encPair_length]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
    have h2 : evalOracleProg (fun _ => false) (F - ((2 * x.length + 1 + w.length) + 2))
        (embedProg p) x = some (y, s) := by
      have hle : c * (x.length + 1) ^ k ≤ F - ((2 * x.length + 1 + w.length) + 2) := by
        have h1' : c * (x.length + 1) ^ k ≤ c * N ^ (k + 1) := Nat.mul_le_mul_left c hpow
        have h2' : 6 * (x.length + w.length + 1) ≤ 6 * N ^ (k + 1) := Nat.mul_le_mul_left 6 hlin
        have hF : F = c * N ^ (k + 1) + 6 * N ^ (k + 1) := by simp only [F]; ring
        omega
      exact evalWordProg_mono hle p x hs
    refine ⟨y, (2 * x.length + 1 + w.length) + 2 + s, ?_, htb⟩
    unfold evalWordProg
    rw [embedProg, evalOracleProg]
    simp only [h1, h2]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  refine ⟨.comp (.pairL .id) p, 0, 0, c + 6, k + 1, ?_, ?_, ?_⟩
  · intro x w
    obtain ⟨y, s, hs, _⟩ := hrun x w
    exact ⟨y, s, hs⟩
  · intro x hLx
    obtain ⟨y, s, hs, htb⟩ := hrun x []
    exact ⟨[], by simp, y, s, hs, htb.trans hLx⟩
  · intro x w y s hs htb
    obtain ⟨y', s', hs', htb'⟩ := hrun x w
    have heq := evalWordProg_det hs' hs
    cases heq
    exact htb'.symm.trans htb

/-- Every `InE` language belongs to `InEXP`. -/
theorem inE_subset_inEXP {L : Word → Bool} (h : InE L) : InEXP L := by
  obtain ⟨c, d, hL⟩ := h
  refine ⟨c * 2 ^ d, d + 1, inDTIME_mono (fun n => ?_) hL⟩
  have hdn : d * n ≤ d + (n + 1) ^ (d + 1) := by
    induction d with
    | zero => omega
    | succ m _ =>
        by_cases hm : m = 0
        · subst hm; simp; nlinarith
        · by_cases hn : n = 0
          · subst hn; simp
          · have hbase : m + 1 ≤ (n + 1) ^ (m + 1) :=
              le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) (m + 1))
            have h2 : (m + 1) * n ≤ (n + 1) ^ (m + 1 + 1) := by
              rw [Nat.pow_succ]
              calc (m + 1) * n ≤ (m + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
                _ ≤ (n + 1) ^ (m + 1) * (n + 1) := Nat.mul_le_mul_right _ hbase
            omega
  calc c * 2 ^ (d * n) ≤ c * 2 ^ (d + (n + 1) ^ (d + 1)) :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide) hdn)
    _ = c * 2 ^ d * 2 ^ ((n + 1) ^ (d + 1)) := by rw [Nat.pow_add, Nat.mul_assoc]

/-- Every `InP` language belongs to `InE`. -/
theorem inP_subset_inE {L : Word → Bool} (h : InP L) : InE L := by
  obtain ⟨c, k, hL⟩ := h
  refine ⟨c * 2 ^ k, k, inDTIME_mono (fun n => ?_) hL⟩
  have h1 : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
  have hpow : (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
  have h2 : (2 ^ (n + 1)) ^ k = 2 ^ k * 2 ^ (k * n) := by
    rw [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm n k,
      Nat.mul_comm (2 ^ (k * n))]
  calc c * (n + 1) ^ k ≤ c * (2 ^ (n + 1)) ^ k := Nat.mul_le_mul_left c hpow
    _ = c * 2 ^ k * 2 ^ (k * n) := by rw [h2, Nat.mul_assoc]

/-! ## Section 3: Time-Bounded Karp (`ManyOneRedIn`) & Cook (`PolyTuringRedIn`) Reductions -/

/-- Fine-grained time-bounded Karp (many-one) reducibility `A ≤_m^{t} B`:
a concrete `WordProg` maps every `x` to `y` in `≤ t x.length` steps with `A x = B y`.
By `evalWordProg_output_len_le`, `y.length ≤ x.length + t x.length` holds automatically. -/
def ManyOneRedIn (t : Nat → Nat) (A B : Word → Bool) : Prop :=
  ∃ p : WordProg, ∀ x : Word,
    ∃ y s, evalWordProg (t x.length) p x = some (y, s) ∧ A x = B y

/-- Fine-grained time-bounded Cook (Turing) reducibility `A ≤_T^{t} B` with explicit
query-length and machine-step accounting. -/
def PolyTuringRedIn (t : Nat → Nat) (A B : Word → Bool) : Prop :=
  ∃ M : OracleWordProg, ∀ x : Word,
    ∃ y s, evalOracleProg B (t x.length) M x = some (y, s) ∧ toBool y = A x

/-- Alias for `PolyTuringRedIn`. -/
abbrev CookRedIn := PolyTuringRedIn

/-- Monotonicity of `ManyOneRedIn` in the time bound. -/
theorem manyOneRedIn_mono {t₁ t₂ : Nat → Nat} {A B : Word → Bool}
    (hle : ∀ n, t₁ n ≤ t₂ n) (h : ManyOneRedIn t₁ A B) : ManyOneRedIn t₂ A B := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun x => ?_⟩
  obtain ⟨y, s, hs, heq⟩ := hp x
  exact ⟨y, s, evalWordProg_mono (hle x.length) p x hs, heq⟩

/-- Monotonicity of `PolyTuringRedIn` in the time bound. -/
theorem polyTuringRedIn_mono {t₁ t₂ : Nat → Nat} {A B : Word → Bool}
    (hle : ∀ n, t₁ n ≤ t₂ n) (h : PolyTuringRedIn t₁ A B) : PolyTuringRedIn t₂ A B := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun x => ?_⟩
  obtain ⟨y, s, hs, heq⟩ := hM x
  exact ⟨y, s, evalOracleProg_mono B (hle x.length) M x hs, heq⟩

/-- Reflexivity of `ManyOneRedIn` in `1` step via `WordProg.id`. -/
theorem manyOneRedIn_refl (A : Word → Bool) : ManyOneRedIn (fun _ => 1) A A :=
  ⟨.id, fun x => ⟨x, 1, by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩, rfl⟩⟩

/-- Reflexivity of `PolyTuringRedIn` in `n + 2` steps via a single identity query. -/
theorem polyTuringRedIn_refl (A : Word → Bool) : PolyTuringRedIn (fun n => n + 2) A A := by
  refine ⟨.query .id, fun x => ?_⟩
  refine ⟨[A x], 1 + x.length + 1, ?_, by cases A x <;> rfl⟩
  rw [evalOracleProg, evalOracleProg]
  have h1 : guardSteps (x.length + 2) 1 x = some (x, 1) :=
    guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [h1]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact time-composition law for Karp reductions: if `A ≤_m^{t₁} B` and `B ≤_m^{t₂} C`
with monotone `t₂`, then `A ≤_m^{t₁ n + t₂ (n + t₁ n)} C`. -/
theorem manyOneRedIn_comp {t₁ t₂ : Nat → Nat} {A B C : Word → Bool}
    (ht₂ : Monotone t₂) (h₁ : ManyOneRedIn t₁ A B) (h₂ : ManyOneRedIn t₂ B C) :
    ManyOneRedIn (fun n => t₁ n + t₂ (n + t₁ n)) A C := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  refine ⟨.comp p₁ p₂, fun x => ?_⟩
  obtain ⟨y, s₁, hs₁, hAB⟩ := hp₁ x
  obtain ⟨z, s₂, hs₂, hBC⟩ := hp₂ y
  have hs₁_le := evalWordProg_steps_le hs₁
  have hy_len := evalWordProg_output_len_le hs₁
  have hs₂_le := evalWordProg_steps_le hs₂
  have ht₂_le : t₂ y.length ≤ t₂ (x.length + t₁ x.length) := ht₂ (by omega)
  refine ⟨z, s₁ + s₂, ?_, hAB.trans hBC⟩
  unfold evalWordProg
  rw [embedProg, evalOracleProg]
  have h1' := evalWordProg_mono
    (fuel₂ := t₁ x.length + t₂ (x.length + t₁ x.length)) (by omega) p₁ x hs₁
  have h2' := evalWordProg_mono
    (fuel₂ := t₁ x.length + t₂ (x.length + t₁ x.length) - s₁) (by omega) p₂ y hs₂
  unfold evalWordProg at h1' h2'
  simp only [h1', h2']
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Every time-`t` Karp reduction embeds into a time-`2 * t n + n + 1` Cook reduction
via a single oracle query. -/
theorem manyOneRedIn_implies_polyTuringRedIn {t : Nat → Nat} {A B : Word → Bool}
    (h : ManyOneRedIn t A B) :
    PolyTuringRedIn (fun n => 2 * t n + n + 1) A B := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.query (embedProg p), fun x => ?_⟩
  obtain ⟨y, s, hs, hAB⟩ := hp x
  have hs_le := evalWordProg_steps_le hs
  have hy_len := evalWordProg_output_len_le hs
  refine ⟨[B y], s + y.length + 1, ?_, by rw [← hAB]; cases A x <;> rfl⟩
  rw [evalOracleProg, evalOracleProg_embedProg]
  simp only [evalWordProg_mono (fuel₂ := 2 * t x.length + x.length + 1) (by omega) p x hs]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Normalizes any oracle program's output to its canonical 1-bit Boolean readout `[toBool y]`. -/
def normBoolOracle (M : OracleWordProg) : OracleWordProg :=
  .branch M (.const [false]) (.const [false]) (.const [true])

/-- Substitutes every oracle call `query q` in `M₁` with an inline call to `normBoolOracle M₂`. -/
def substOracle (M₂ : OracleWordProg) : OracleWordProg → OracleWordProg
  | .id => .id
  | .const w => .const w
  | .cons b p => .cons b (substOracle M₂ p)
  | .tail p => .tail (substOracle M₂ p)
  | .rev p => .rev (substOracle M₂ p)
  | .comp p₁ p₂ => .comp (substOracle M₂ p₁) (substOracle M₂ p₂)
  | .append p₁ p₂ => .append (substOracle M₂ p₁) (substOracle M₂ p₂)
  | .branch c pN pF pT =>
      .branch (substOracle M₂ c) (substOracle M₂ pN) (substOracle M₂ pF) (substOracle M₂ pT)
  | .eq p₁ p₂ => .eq (substOracle M₂ p₁) (substOracle M₂ p₂)
  | .unaryLen p => .unaryLen (substOracle M₂ p)
  | .pairL p => .pairL (substOracle M₂ p)
  | .pairR p => .pairR (substOracle M₂ p)
  | .iter p => .iter (substOracle M₂ p)
  | .sim c i b => .sim (substOracle M₂ c) (substOracle M₂ i) (substOracle M₂ b)
  | .query p => .comp (substOracle M₂ p) (normBoolOracle M₂)

private theorem evalOracleProg_normBool_exact {O : Word → Bool} {M : OracleWordProg} {x y : Word}
    {f s : Nat} (h : evalOracleProg O f M x = some (y, s)) :
    evalOracleProg O (f + 3) (normBoolOracle M) x = some ([toBool y], s + 3) := by
  have hs_le := (evalOracleProg_invariants O f M x h).2.1
  unfold normBoolOracle
  rw [evalOracleProg]
  simp only [evalOracleProg_mono O (fuel₂ := f + 3) (by omega) M x h]
  cases y with
  | nil =>
      dsimp only
      rw [evalOracleProg]
      have hg : guardSteps (f + 3 - s - 1) ([false].length + 1) [false] = some ([false], 2) :=
        guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
      simp only [hg]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  | cons b _ =>
      cases b with
      | false =>
          dsimp only
          rw [evalOracleProg]
          have hg : guardSteps (f + 3 - s - 1) ([false].length + 1) [false] = some ([false], 2) :=
            guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
      | true =>
          dsimp only
          rw [evalOracleProg]
          have hg : guardSteps (f + 3 - s - 1) ([true].length + 1) [true] = some ([true], 2) :=
            guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩

private theorem mul_add_bound {K a b c : Nat} (hK : 1 ≤ K) (ha : a ≤ K * b) :
    a + c ≤ K * (b + c) := by
  have h1 : c ≤ K * c := Nat.le_mul_of_pos_left c (by omega)
  rw [Nat.mul_add]; omega

private theorem mul_le_mul_K {K a b : Nat} (h : a ≤ b) : K * a ≤ K * b :=
  Nat.mul_le_mul_left K h

private theorem evalOracleProg_substOracle {B C : Word → Bool} {M₂ : OracleWordProg}
    {t₂ : Nat → Nat} (ht₂ : Monotone t₂)
    (hM₂ : ∀ q : Word, ∃ y s, evalOracleProg C (t₂ q.length) M₂ q = some (y, s) ∧ toBool y = B q)
    (K : Nat) (hK : 1 ≤ K) (fuel : Nat) (p : OracleWordProg) (x : Word) :
    ∀ {r : Word × Nat},
      t₂ (x.length + fuel) + 4 ≤ K →
      evalOracleProg B fuel p x = some r →
      ∃ t', t' ≤ K * r.2 ∧ evalOracleProg C (K * fuel) (substOracle M₂ p) x = some (r.1, t') := by
  cases p with
  | id =>
      intro ⟨y, t⟩ _ h; dsimp only
      rw [evalOracleProg] at h
      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
      have h1 : 1 ≤ K * 1 := by omega
      have h2 : 1 ≤ K * fuel := le_trans h1 (mul_le_mul_K hle)
      refine ⟨1, h1, ?_⟩
      rw [substOracle, evalOracleProg]
      exact guardSteps_eq_some.mpr ⟨h2, rfl, rfl⟩
  | const w =>
      intro ⟨y, t⟩ _ h; dsimp only
      rw [evalOracleProg] at h
      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
      have h1 : y.length + 1 ≤ K * (y.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : y.length + 1 ≤ K * fuel := le_trans h1 (mul_le_mul_K hle)
      refine ⟨y.length + 1, h1, ?_⟩
      rw [substOracle, evalOracleProg]
      exact guardSteps_eq_some.mpr ⟨h2, rfl, rfl⟩
  | cons b p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + 1 ≤ K * (r1.2 + 1) := mul_add_bound hK ht1'
          have hb2 : t1' + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | tail p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + 1 ≤ K * (r1.2 + 1) := mul_add_bound hK ht1'
          have hb2 : t1' + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | rev p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + r1.1.length + 1 ≤ K * (r1.2 + r1.1.length + 1) := by
            have := mul_add_bound (c := r1.1.length + 1) hK ht1'
            have h_eq : r1.2 + (r1.1.length + 1) = r1.2 + r1.1.length + 1 := by omega
            rw [h_eq] at this; omega
          have hb2 : t1' + r1.1.length + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + r1.1.length + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | comp p₁ p₂ =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg B (fuel - r1.2) p₂ r1.1 with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              have ih1_inv := evalOracleProg_invariants B fuel p₁ x h1
              obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p₁ x hKbound h1
              have hK2 : t₂ (r1.1.length + (fuel - r1.2)) + 4 ≤ K :=
                le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
              obtain ⟨t2', ht2', hev2⟩ :=
                evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - r1.2) p₂ r1.1 hK2 h2
              have hb1 : t1' + t2' ≤ K * (r1.2 + r2.2) := by rw [Nat.mul_add]; omega
              have hb2 : t1' + t2' ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
              have hrem : K * (fuel - r1.2) ≤ K * fuel - t1' := by rw [Nat.mul_sub]; omega
              refine ⟨t1' + t2', hb1, ?_⟩
              rw [substOracle, evalOracleProg]
              simp only [hev1, evalOracleProg_mono C hrem (substOracle M₂ p₂) r1.1 hev2]
              exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | append p₁ p₂ =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg B (fuel - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p₁ x hKbound h1
              have hK2 : t₂ (x.length + (fuel - r1.2)) + 4 ≤ K :=
                le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
              obtain ⟨t2', ht2', hev2⟩ :=
                evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - r1.2) p₂ x hK2 h2
              have hb0 : t1' + t2' ≤ K * (r1.2 + r2.2) := by rw [Nat.mul_add]; omega
              have hb1 : t1' + t2' + r1.1.length + r2.1.length + 1 ≤
                  K * (r1.2 + r2.2 + r1.1.length + r2.1.length + 1) := by
                have := mul_add_bound (c := r1.1.length + r2.1.length + 1) hK hb0
                have h_eq : r1.2 + r2.2 + (r1.1.length + r2.1.length + 1) =
                    r1.2 + r2.2 + r1.1.length + r2.1.length + 1 := by omega
                rw [h_eq] at this; omega
              have hb2 : t1' + t2' + r1.1.length + r2.1.length + 1 ≤ K * fuel :=
                le_trans hb1 (mul_le_mul_K hle)
              have hrem : K * (fuel - r1.2) ≤ K * fuel - t1' := by rw [Nat.mul_sub]; omega
              refine ⟨t1' + t2' + r1.1.length + r2.1.length + 1, hb1, ?_⟩
              rw [substOracle, evalOracleProg]
              simp only [hev1, evalOracleProg_mono C hrem (substOracle M₂ p₂) x hev2]
              exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | branch cond pNil pF pT =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases hc : evalOracleProg B fuel cond x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          obtain ⟨tc', htc', hevc⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel cond x hKbound hc
          have hKc : t₂ (x.length + (fuel - rc.2 - 1)) + 4 ≤ K :=
            le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
          have hrem : K * (fuel - rc.2 - 1) ≤ K * fuel - tc' - 1 := by
            rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]; omega
          cases hrc : rc.1 with
          | nil =>
              simp only [hrc] at h
              cases hb : evalOracleProg B (fuel - rc.2 - 1) pNil x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                  obtain ⟨tb', htb', hevb⟩ :=
                    evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - rc.2 - 1) pNil x hKc hb
                  have hb1 : tc' + tb' + 1 ≤ K * (rc.2 + rb.2 + 1) := by
                    have : tc' + tb' ≤ K * (rc.2 + rb.2) := by rw [Nat.mul_add]; omega
                    exact mul_add_bound hK this
                  have hb2 : tc' + tb' + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
                  refine ⟨tc' + tb' + 1, hb1, ?_⟩
                  rw [substOracle, evalOracleProg]
                  simp only [hevc, hrc, evalOracleProg_mono C hrem (substOracle M₂ pNil) x hevb]
                  exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
          | cons b _ =>
              simp only [hrc] at h
              cases b with
              | false =>
                  cases hb : evalOracleProg B (fuel - rc.2 - 1) pF x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      obtain ⟨tb', htb', hevb⟩ :=
                        evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - rc.2 - 1) pF x hKc hb
                      have hb1 : tc' + tb' + 1 ≤ K * (rc.2 + rb.2 + 1) := by
                        have : tc' + tb' ≤ K * (rc.2 + rb.2) := by rw [Nat.mul_add]; omega
                        exact mul_add_bound hK this
                      have hb2 : tc' + tb' + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
                      refine ⟨tc' + tb' + 1, hb1, ?_⟩
                      rw [substOracle, evalOracleProg]
                      simp only [hevc, hrc, evalOracleProg_mono C hrem (substOracle M₂ pF) x hevb]
                      exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
              | true =>
                  cases hb : evalOracleProg B (fuel - rc.2 - 1) pT x with
                  | none => simp [hb] at h
                  | some rb =>
                      simp only [hb] at h
                      obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                      obtain ⟨tb', htb', hevb⟩ :=
                        evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - rc.2 - 1) pT x hKc hb
                      have hb1 : tc' + tb' + 1 ≤ K * (rc.2 + rb.2 + 1) := by
                        have : tc' + tb' ≤ K * (rc.2 + rb.2) := by rw [Nat.mul_add]; omega
                        exact mul_add_bound hK this
                      have hb2 : tc' + tb' + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
                      refine ⟨tc' + tb' + 1, hb1, ?_⟩
                      rw [substOracle, evalOracleProg]
                      simp only [hevc, hrc, evalOracleProg_mono C hrem (substOracle M₂ pT) x hevb]
                      exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | eq p₁ p₂ =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p₁ x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          cases h2 : evalOracleProg B (fuel - r1.2) p₂ x with
          | none => simp [h2] at h
          | some r2 =>
              simp only [h2] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p₁ x hKbound h1
              have hK2 : t₂ (x.length + (fuel - r1.2)) + 4 ≤ K :=
                le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
              obtain ⟨t2', ht2', hev2⟩ :=
                evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - r1.2) p₂ x hK2 h2
              have hb0 : t1' + t2' ≤ K * (r1.2 + r2.2) := by rw [Nat.mul_add]; omega
              have hb1 : t1' + t2' + min r1.1.length r2.1.length + 1 ≤
                  K * (r1.2 + r2.2 + min r1.1.length r2.1.length + 1) := by
                have := mul_add_bound (c := min r1.1.length r2.1.length + 1) hK hb0
                have h_eq : r1.2 + r2.2 + (min r1.1.length r2.1.length + 1) =
                    r1.2 + r2.2 + min r1.1.length r2.1.length + 1 := by omega
                rw [h_eq] at this; omega
              have hb2 : t1' + t2' + min r1.1.length r2.1.length + 1 ≤ K * fuel :=
                le_trans hb1 (mul_le_mul_K hle)
              have hrem : K * (fuel - r1.2) ≤ K * fuel - t1' := by rw [Nat.mul_sub]; omega
              refine ⟨t1' + t2' + min r1.1.length r2.1.length + 1, hb1, ?_⟩
              rw [substOracle, evalOracleProg]
              simp only [hev1, evalOracleProg_mono C hrem (substOracle M₂ p₂) x hev2]
              exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | unaryLen p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + r1.1.length + 1 ≤ K * (r1.2 + r1.1.length + 1) := by
            have := mul_add_bound (c := r1.1.length + 1) hK ht1'
            have h_eq : r1.2 + (r1.1.length + 1) = r1.2 + r1.1.length + 1 := by omega
            rw [h_eq] at this; omega
          have hb2 : t1' + r1.1.length + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + r1.1.length + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | pairL p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + r1.1.length + 1 ≤ K * (r1.2 + r1.1.length + 1) := by
            have := mul_add_bound (c := r1.1.length + 1) hK ht1'
            have h_eq : r1.2 + (r1.1.length + 1) = r1.2 + r1.1.length + 1 := by omega
            rw [h_eq] at this; omega
          have hb2 : t1' + r1.1.length + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + r1.1.length + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | pairR p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          have hb1 : t1' + r1.1.length + 1 ≤ K * (r1.2 + r1.1.length + 1) := by
            have := mul_add_bound (c := r1.1.length + 1) hK ht1'
            have h_eq : r1.2 + (r1.1.length + 1) = r1.2 + r1.1.length + 1 := by omega
            rw [h_eq] at this; omega
          have hb2 : t1' + r1.1.length + 1 ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          refine ⟨t1' + r1.1.length + 1, hb1, ?_⟩
          rw [substOracle, evalOracleProg]; simp only [hev1]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | iter step =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      cases x with
      | nil =>
          rw [evalOracleProg] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have h1 : 1 ≤ K * 1 := by omega
          have h2 : 1 ≤ K * fuel := le_trans h1 (mul_le_mul_K hle)
          refine ⟨1, h1, ?_⟩
          rw [substOracle, evalOracleProg]
          exact guardSteps_eq_some.mpr ⟨h2, rfl, rfl⟩
      | cons b bs =>
          cases b with
          | false =>
              rw [evalOracleProg] at h
              obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
              have h1 : 1 ≤ K * 1 := by omega
              have h2 : 1 ≤ K * fuel := le_trans h1 (mul_le_mul_K hle)
              refine ⟨1, h1, ?_⟩
              rw [substOracle, evalOracleProg]
              exact guardSteps_eq_some.mpr ⟨h2, rfl, rfl⟩
          | true =>
              rw [evalOracleProg] at h
              by_cases h0 : fuel = 0
              · simp [h0] at h
              · simp only [h0, ↓reduceDIte] at h
                cases h1 : evalOracleProg B (fuel - 1) step (true :: bs) with
                | none => simp [h1] at h
                | some r1 =>
                    simp only [h1] at h
                    cases h2 : evalOracleProg B (fuel - 1 - r1.2) (.iter step) r1.1 with
                    | none => simp [h2] at h
                    | some r2 =>
                        simp only [h2] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        have ih1_inv := evalOracleProg_invariants B (fuel - 1) step (true :: bs) h1
                        have hK1 : t₂ ((true :: bs).length + (fuel - 1)) + 4 ≤ K :=
                          le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
                        obtain ⟨t1', ht1', hev1⟩ :=
                          evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - 1) step (true :: bs) hK1 h1
                        have hK2 : t₂ (r1.1.length + (fuel - 1 - r1.2)) + 4 ≤ K :=
                          le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
                        obtain ⟨t2', ht2', hev2⟩ :=
                          evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - 1 - r1.2) (.iter step) r1.1 hK2 h2
                        have hb1 : 1 + t1' + t2' ≤ K * (1 + r1.2 + r2.2) := by
                          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
                        have hb2 : 1 + t1' + t2' ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
                        have hKf : K * fuel ≠ 0 := by
                          have : 1 ≤ K * fuel := le_trans (by omega : 1 ≤ 1 + t1' + t2') hb2
                          omega
                        have hrem1 : K * (fuel - 1) ≤ K * fuel - 1 := by
                          rw [Nat.mul_sub, Nat.mul_one]; omega
                        have hrem2 : K * (fuel - 1 - r1.2) ≤ K * fuel - 1 - t1' := by
                          rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]; omega
                        refine ⟨1 + t1' + t2', hb1, ?_⟩
                        rw [substOracle] at hev2
                        rw [substOracle, evalOracleProg]
                        simp only [hKf, ↓reduceDIte,
                          evalOracleProg_mono C hrem1 (substOracle M₂ step) (true :: bs) hev1,
                          evalOracleProg_mono C hrem2 (.iter (substOracle M₂ step)) r1.1 hev2]
                        exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
  | sim pCode pInp pBudget =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases hc : evalOracleProg B fuel pCode x with
      | none => simp [hc] at h
      | some rc =>
          simp only [hc] at h
          cases hi : evalOracleProg B (fuel - rc.2) pInp x with
          | none => simp [hi] at h
          | some ri =>
              simp only [hi] at h
              cases hb : evalOracleProg B (fuel - rc.2 - ri.2) pBudget x with
              | none => simp [hb] at h
              | some rb =>
                  simp only [hb] at h
                  by_cases hbud : rb.1.length < fuel - rc.2 - ri.2 - rb.2
                  · simp only [hbud, ↓reduceDIte] at h
                    obtain ⟨tc', htc', hevc⟩ :=
                      evalOracleProg_substOracle ht₂ hM₂ K hK fuel pCode x hKbound hc
                    have hKi : t₂ (x.length + (fuel - rc.2)) + 4 ≤ K :=
                      le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
                    obtain ⟨ti', hti', hevi⟩ :=
                      evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - rc.2) pInp x hKi hi
                    have hKb : t₂ (x.length + (fuel - rc.2 - ri.2)) + 4 ≤ K :=
                      le_trans (Nat.add_le_add_right (ht₂ (by omega)) 4) hKbound
                    obtain ⟨tb', htb', hevb⟩ :=
                      evalOracleProg_substOracle ht₂ hM₂ K hK (fuel - rc.2 - ri.2) pBudget x hKb hb
                    have hrem1 : K * (fuel - rc.2) ≤ K * fuel - tc' := by rw [Nat.mul_sub]; omega
                    have hrem2 : K * (fuel - rc.2 - ri.2) ≤ K * fuel - tc' - ti' := by
                      rw [Nat.mul_sub, Nat.mul_sub]; omega
                    have hbud' : rb.1.length < K * fuel - tc' - ti' - tb' := by
                      have hsub : K * (fuel - rc.2 - ri.2 - rb.2) ≤ K * fuel - tc' - ti' - tb' := by
                        rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]; omega
                      have h1 : fuel - rc.2 - ri.2 - rb.2 ≤ K * (fuel - rc.2 - ri.2 - rb.2) :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      omega
                    have hsum3 : tc' + ti' + tb' ≤ K * (rc.2 + ri.2 + rb.2) := by
                      rw [Nat.mul_add, Nat.mul_add]; omega
                    cases hs : evalOracleProg (fun _ => false) rb.1.length
                        (embedProg (decodeProg rc.1.length)) ri.1 with
                    | none =>
                        simp only [hs] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        have hb1 : tc' + ti' + tb' + rb.1.length + 2 ≤
                            K * (rc.2 + ri.2 + rb.2 + rb.1.length + 2) := by
                          have := mul_add_bound (c := rb.1.length + 2) hK hsum3
                          have h_eq : rc.2 + ri.2 + rb.2 + (rb.1.length + 2) =
                              rc.2 + ri.2 + rb.2 + rb.1.length + 2 := by omega
                          rw [h_eq] at this; omega
                        have hb2 : tc' + ti' + tb' + rb.1.length + 2 ≤ K * fuel :=
                          le_trans hb1 (mul_le_mul_K hle)
                        refine ⟨tc' + ti' + tb' + rb.1.length + 2, hb1, ?_⟩
                        rw [substOracle, evalOracleProg]
                        simp only [hevc,
                          evalOracleProg_mono C hrem1 (substOracle M₂ pInp) x hevi,
                          evalOracleProg_mono C hrem2 (substOracle M₂ pBudget) x hevb,
                          hbud', ↓reduceDIte, hs]
                        exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
                    | some rs =>
                        simp only [hs] at h
                        obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
                        have hb1 : tc' + ti' + tb' + 2 * rs.2 + rs.1.length + 5 ≤
                            K * (rc.2 + ri.2 + rb.2 + 2 * rs.2 + rs.1.length + 5) := by
                          have := mul_add_bound (c := 2 * rs.2 + rs.1.length + 5) hK hsum3
                          have h_eq : rc.2 + ri.2 + rb.2 + (2 * rs.2 + rs.1.length + 5) =
                              rc.2 + ri.2 + rb.2 + 2 * rs.2 + rs.1.length + 5 := by omega
                          rw [h_eq] at this; omega
                        have hb2 : tc' + ti' + tb' + 2 * rs.2 + rs.1.length + 5 ≤ K * fuel :=
                          le_trans hb1 (mul_le_mul_K hle)
                        refine ⟨tc' + ti' + tb' + 2 * rs.2 + rs.1.length + 5, hb1, ?_⟩
                        rw [substOracle, evalOracleProg]
                        simp only [hevc,
                          evalOracleProg_mono C hrem1 (substOracle M₂ pInp) x hevi,
                          evalOracleProg_mono C hrem2 (substOracle M₂ pBudget) x hevb,
                          hbud', ↓reduceDIte, hs]
                        exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
                  · simp [hbud] at h
  | query p' =>
      intro ⟨y, t⟩ hKbound h; dsimp only
      rw [evalOracleProg] at h
      cases h1 : evalOracleProg B fuel p' x with
      | none => simp [h1] at h
      | some r1 =>
          simp only [h1] at h
          obtain ⟨hle, rfl, rfl⟩ := guardSteps_eq_some.mp h
          have ih1_inv := evalOracleProg_invariants B fuel p' x h1
          obtain ⟨t1', ht1', hev1⟩ := evalOracleProg_substOracle ht₂ hM₂ K hK fuel p' x hKbound h1
          obtain ⟨yq, sq, hsq, hBq⟩ := hM₂ r1.1
          have hsq_le := (evalOracleProg_invariants C (t₂ r1.1.length) M₂ r1.1 hsq).2.1
          have hq_len : r1.1.length ≤ x.length + fuel := by omega
          have ht₂_q : t₂ r1.1.length + 3 ≤ K :=
            le_trans (by have := ht₂ hq_len; omega) hKbound
          have hnorm := evalOracleProg_normBool_exact hsq
          rw [hBq] at hnorm
          have hb1 : t1' + (sq + 3) ≤ K * (r1.2 + r1.1.length + 1) := by
            have hK1 : K * (r1.2 + 1) ≤ K * (r1.2 + r1.1.length + 1) :=
              mul_le_mul_K (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hK1
            omega
          have hb2 : t1' + (sq + 3) ≤ K * fuel := le_trans hb1 (mul_le_mul_K hle)
          have hrem : t₂ r1.1.length + 3 ≤ K * fuel - t1' := by
            have hK1 : K * (r1.2 + 1) ≤ K * fuel := mul_le_mul_K (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hK1
            omega
          refine ⟨t1' + (sq + 3), hb1, ?_⟩
          rw [substOracle, evalOracleProg]
          simp only [hev1, evalOracleProg_mono C hrem (normBoolOracle M₂) r1.1 hnorm]
          exact guardSteps_eq_some.mpr ⟨hb2, rfl, rfl⟩
termination_by (fuel, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Exact time-composition law for Cook reductions: if `A ≤_T^{t₁} B` and `B ≤_T^{t₂} C`
with monotone `t₂`, then `A ≤_T^{(t₂ (n + t₁ n) + 4) * t₁ n} C`. -/
theorem polyTuringRedIn_comp {t₁ t₂ : Nat → Nat} {A B C : Word → Bool}
    (ht₂ : Monotone t₂) (h₁ : PolyTuringRedIn t₁ A B) (h₂ : PolyTuringRedIn t₂ B C) :
    PolyTuringRedIn (fun n => (t₂ (n + t₁ n) + 4) * t₁ n) A C := by
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  refine ⟨substOracle M₂ M₁, fun x => ?_⟩
  obtain ⟨y, s, hs, hA⟩ := hM₁ x
  obtain ⟨t', _, hev⟩ :=
    evalOracleProg_substOracle ht₂ hM₂ (t₂ (x.length + t₁ x.length) + 4) (by omega)
      (t₁ x.length) M₁ x (le_refl _) hs
  exact ⟨y, t', hev, hA⟩

/-- Time-transfer law for Karp reductions: `A ≤_m^{t₁} B` and `B ∈ DTIME(t₂)` (monotone `t₂`)
imply `A ∈ DTIME(t₁ n + t₂ (n + t₁ n))`. -/
theorem manyOneRedIn_transfer_dtime {t₁ t₂ : Nat → Nat} {A B : Word → Bool}
    (ht₂ : Monotone t₂) (hred : ManyOneRedIn t₁ A B) (hB : InDTIME t₂ B) :
    InDTIME (fun n => t₁ n + t₂ (n + t₁ n)) A := by
  obtain ⟨f, hf⟩ := hred
  obtain ⟨p, hp⟩ := hB
  refine ⟨.comp f p, fun x => ?_⟩
  obtain ⟨y, s₁, hs₁, hAB⟩ := hf x
  obtain ⟨z, s₂, hs₂, hBy⟩ := hp y
  have hs₁_le := evalWordProg_steps_le hs₁
  have hy_len := evalWordProg_output_len_le hs₁
  have hs₂_le := evalWordProg_steps_le hs₂
  have ht₂_le : t₂ y.length ≤ t₂ (x.length + t₁ x.length) := ht₂ (by omega)
  refine ⟨z, s₁ + s₂, ?_, hBy.trans hAB.symm⟩
  unfold evalWordProg
  rw [embedProg, evalOracleProg]
  have h1' := evalWordProg_mono (fuel₂ := t₁ x.length + t₂ (x.length + t₁ x.length)) (by omega) f x hs₁
  have h2' := evalWordProg_mono (fuel₂ := t₁ x.length + t₂ (x.length + t₁ x.length) - s₁) (by omega) p y hs₂
  unfold evalWordProg at h1' h2'
  simp only [h1', h2']
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Impossibility corollary: a Karp reduction `A ≤_m^{t₁} B` cannot beat a deterministic lower
bound `¬ InDTIME T A` when `B ∈ DTIME(t₂)` and `t₁ n + t₂ (n + t₁ n) ≤ T n`. -/
theorem karp_beats_lower_bound_impossible {t₁ t₂ T : Nat → Nat} {A B : Word → Bool}
    (ht₂ : Monotone t₂) (hB : InDTIME t₂ B) (hnotA : ¬ InDTIME T A)
    (hdom : ∀ n, t₁ n + t₂ (n + t₁ n) ≤ T n) :
    ¬ ManyOneRedIn t₁ A B := by
  intro hred
  exact hnotA (inDTIME_mono hdom (manyOneRedIn_transfer_dtime ht₂ hred hB))

/-- `DTIME` Karp-collapse lemma: every language `A ∈ DTIME(t)` trivially Karp-reduces to
`singletonOne = {[true]}` in `t n + 3` steps. Consequently, escaping `DTIME(n^k)` is strictly
essential for any separation `A ≰_m^{n^k} B` when `B` is nontrivial. -/
theorem inDTIME_manyOneRedIn_singletonOne {t : Nat → Nat} {A : Word → Bool}
    (hA : InDTIME t A) :
    ManyOneRedIn (fun n => t n + 3) A singletonOne := by
  obtain ⟨p, hp⟩ := hA
  refine ⟨.branch p (.const [false]) (.const [false]) (.const [true]), fun x => ?_⟩
  obtain ⟨y, s, hs, htb⟩ := hp x
  have hs_le := evalWordProg_steps_le hs
  refine ⟨[A x], s + 2 + 1, ?_, by simp [singletonOne]⟩
  unfold evalWordProg
  rw [embedProg, evalOracleProg]
  have hs' := evalWordProg_mono (fuel₂ := t x.length + 3) (by omega) p x hs
  unfold evalWordProg at hs'
  simp only [hs']
  cases hy : y with
  | nil =>
      rw [hy] at htb
      have hAx : A x = false := htb.symm
      dsimp only
      rw [embedProg, evalOracleProg, hAx]
      simp only [List.length_singleton]
      have hg : guardSteps (t x.length + 3 - s - 1) 2 [false] = some ([false], 2) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hg]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | cons b _ =>
      rw [hy] at htb
      cases b with
      | false =>
          have hAx : A x = false := htb.symm
          dsimp only
          rw [embedProg, evalOracleProg, hAx]
          simp only [List.length_singleton]
          have hg : guardSteps (t x.length + 3 - s - 1) 2 [false] = some ([false], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | true =>
          have hAx : A x = true := htb.symm
          dsimp only
          rw [embedProg, evalOracleProg, hAx]
          simp only [List.length_singleton]
          have hg : guardSteps (t x.length + 3 - s - 1) 2 [true] = some ([true], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-! ## Section 4: Longpré–Young Prefix-Witness Oracle, Interval Padding & Combinators -/

/-- Longpré–Young prefix-witness oracle for a verifier predicate `V` and witness length `wLen`:
accepts `encPair x u` iff `u` extends to a full witness `u ++ v` of length `wLen x.length`
accepted by `V x`. -/
noncomputable def ly90PrefixOracle (V : Word → Word → Bool) (wLen : Nat → Nat) (z : Word) : Bool :=
  open Classical in
  match decPair z with
  | none => false
  | some (x, u) =>
      decide (∃ v : Word, u.length + v.length = wLen x.length ∧ V x (u ++ v) = true)

/-- Exact specification of `ly90PrefixOracle` on well-formed `encPair x u` queries. -/
theorem ly90PrefixOracle_encPair (V : Word → Word → Bool) (wLen : Nat → Nat) (x u : Word) :
    ly90PrefixOracle V wLen (encPair x u) = true ↔
      ∃ v : Word, u.length + v.length = wLen x.length ∧ V x (u ++ v) = true := by
  classical
  simp [ly90PrefixOracle]

/-- Longpré–Young interval-padded language: accepts `encPair x (natToUnary (pad x.length))`
iff `L x = true`. -/
def ly90IntervalPad (L : Word → Bool) (pad : Nat → Nat) (z : Word) : Bool :=
  match decPair z with
  | none => false
  | some (x, p) => decide (p = natToUnary (pad x.length)) && L x

/-- Exact membership characterization of `ly90IntervalPad`. -/
@[simp] theorem ly90IntervalPad_encPair (L : Word → Bool) (pad : Nat → Nat) (x : Word) :
    ly90IntervalPad L pad (encPair x (natToUnary (pad x.length))) = L x := by
  simp [ly90IntervalPad]

/-- Constructs `encPair (p₁ x) (p₂ x)` inside `WordProg`. -/
def mkPairProg (p₁ p₂ : WordProg) : WordProg :=
  .append (.append (.unaryLen p₁) p₁) p₂

/-- Exact evaluation of `mkPairProg p₁ p₂` with explicit additive step bound. -/
theorem evalWordProg_mkPairProg {p₁ p₂ : WordProg} {x y₁ y₂ : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ p₁ x = some (y₁, s₁))
    (h₂ : evalWordProg f₂ p₂ x = some (y₂, s₂))
    (hF : 2 * f₁ + f₂ + 5 * y₁.length + y₂.length + 5 ≤ F) :
    ∃ s, s ≤ 2 * s₁ + s₂ + 5 * y₁.length + y₂.length + 5 ∧
      evalWordProg F (mkPairProg p₁ p₂) x = some (encPair y₁ y₂, s) := by
  have hs₁ := evalWordProg_steps_le h₁
  have hs₂ := evalWordProg_steps_le h₂
  have h1F : evalWordProg F p₁ x = some (y₁, s₁) := evalWordProg_mono (by omega) p₁ x h₁
  have hU : evalWordProg F (.unaryLen p₁) x = some (unary y₁.length, s₁ + y₁.length + 1) := by
    unfold evalWordProg at h1F ⊢
    rw [embedProg, evalOracleProg]
    simp only [h1F]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have h1rem : evalWordProg (F - (s₁ + y₁.length + 1)) p₁ x = some (y₁, s₁) :=
    evalWordProg_mono (by omega) p₁ x h₁
  set tA := (s₁ + y₁.length + 1) + s₁ + (y₁.length + 1) + y₁.length + 1
  have hA : evalWordProg F (.append (.unaryLen p₁) p₁) x = some (unary y₁.length ++ y₁, tA) := by
    unfold evalWordProg at hU h1rem ⊢
    rw [embedProg, evalOracleProg]
    simp only [hU, h1rem, unary_length]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  have h2rem : evalWordProg (F - tA) p₂ x = some (y₂, s₂) :=
    evalWordProg_mono (by omega) p₂ x h₂
  refine ⟨tA + s₂ + (2 * y₁.length + 1) + y₂.length + 1, by omega, ?_⟩
  unfold evalWordProg at hA h2rem ⊢
  rw [mkPairProg, embedProg, evalOracleProg]
  simp only [hA, h2rem]
  have hlen : (unary y₁.length ++ y₁).length = 2 * y₁.length + 1 := by simp; omega
  rw [hlen]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Boolean negation combinator on canonical decision words. -/
def notBoolProg (p : WordProg) : WordProg :=
  .branch p (.const [true]) (.const [true]) (.const [false])

/-- Exact evaluation of `notBoolProg p`. -/
theorem evalWordProg_notBoolProg {p : WordProg} {x y : Word} {f s F : Nat}
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + 3) ≤ F) :
    evalWordProg F (notBoolProg p) x = some ([!toBool y], s + 3) := by
  have hs := evalWordProg_steps_le h
  unfold evalWordProg at h ⊢
  rw [notBoolProg, embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  cases y with
  | nil =>
      dsimp only
      rw [embedProg, evalOracleProg]
      simp only [List.length_singleton]
      have hg : guardSteps (F - s - 1) 2 [true] = some ([true], 2) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hg]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  | cons b _ =>
      cases b with
      | false =>
          dsimp only
          rw [embedProg, evalOracleProg]
          simp only [List.length_singleton]
          have hg : guardSteps (F - s - 1) 2 [true] = some ([true], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
      | true =>
          dsimp only
          rw [embedProg, evalOracleProg]
          simp only [List.length_singleton]
          have hg : guardSteps (F - s - 1) 2 [false] = some ([false], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩

/-- Boolean XOR combinator for `OracleWordProg`. -/
def xorBoolOracle (p₁ p₂ : OracleWordProg) : OracleWordProg :=
  .branch p₁
    (.branch p₂ (.const [false]) (.const [false]) (.const [true]))
    (.branch p₂ (.const [false]) (.const [false]) (.const [true]))
    (.branch p₂ (.const [true]) (.const [true]) (.const [false]))

private theorem evalOracleProg_branchConst {O : Word → Bool} {p : OracleWordProg}
    {x y : Word} {f s F : Nat} {bNil bF bT : Bool}
    (h : evalOracleProg O f p x = some (y, s)) (hF : max f (s + 3) ≤ F) :
    evalOracleProg O F (.branch p (.const [bNil]) (.const [bF]) (.const [bT])) x =
      some ([match y with | [] => bNil | false :: _ => bF | true :: _ => bT], s + 3) := by
  have hs := (evalOracleProg_invariants O f p x h).2.1
  rw [evalOracleProg]
  simp only [evalOracleProg_mono O (fuel₂ := F) (by omega) p x h]
  cases y with
  | nil =>
      dsimp only
      rw [evalOracleProg]
      simp only [List.length_singleton]
      have hg : guardSteps (F - s - 1) 2 [bNil] = some ([bNil], 2) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hg]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  | cons b _ =>
      cases b with
      | false =>
          dsimp only
          rw [evalOracleProg]
          simp only [List.length_singleton]
          have hg : guardSteps (F - s - 1) 2 [bF] = some ([bF], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
      | true =>
          dsimp only
          rw [evalOracleProg]
          simp only [List.length_singleton]
          have hg : guardSteps (F - s - 1) 2 [bT] = some ([bT], 2) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩

/-- Exact evaluation of `xorBoolOracle p₁ p₂`. -/
theorem evalOracleProg_xorBool {O : Word → Bool} {p₁ p₂ : OracleWordProg}
    {x y₁ y₂ : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalOracleProg O f₁ p₁ x = some (y₁, s₁))
    (h₂ : evalOracleProg O f₂ p₂ x = some (y₂, s₂))
    (hF : max f₁ (max (f₂ + s₁ + 1) (s₁ + s₂ + 4)) ≤ F) :
    evalOracleProg O F (xorBoolOracle p₁ p₂) x =
      some ([xor (toBool y₁) (toBool y₂)], s₁ + s₂ + 4) := by
  have hs₁ := (evalOracleProg_invariants O f₁ p₁ x h₁).2.1
  have hs₂ := (evalOracleProg_invariants O f₂ p₂ x h₂).2.1
  rw [xorBoolOracle, evalOracleProg]
  simp only [evalOracleProg_mono O (fuel₂ := F) (by omega) p₁ x h₁]
  cases y₁ with
  | nil =>
      dsimp only
      simp only [evalOracleProg_branchConst (F := F - s₁ - 1) h₂ (by omega)]
      refine guardSteps_eq_some.mpr ⟨by omega, ?_, by omega⟩
      cases y₂ with | nil => rfl | cons b _ => cases b <;> rfl
  | cons b₁ _ =>
      cases b₁ with
      | false =>
          dsimp only
          simp only [evalOracleProg_branchConst (F := F - s₁ - 1) h₂ (by omega)]
          refine guardSteps_eq_some.mpr ⟨by omega, ?_, by omega⟩
          cases y₂ with | nil => rfl | cons b _ => cases b <;> rfl
      | true =>
          dsimp only
          simp only [evalOracleProg_branchConst (F := F - s₁ - 1) h₂ (by omega)]
          refine guardSteps_eq_some.mpr ⟨by omega, ?_, by omega⟩
          cases y₂ with | nil => rfl | cons b _ => cases b <;> rfl

/-- Linear-time `WordProg` deciding whether a word consists solely of `true` bits
(i.e. `x = natToUnary x.length`). -/
def allTrueProg : WordProg :=
  .comp (.iter (.tail .id)) (.branch .id (.const [true]) (.const [false]) (.const [false]))

/-- Exact evaluation of `allTrueProg`: runs in `≤ 3 * x.length + 5` steps. -/
theorem evalWordProg_allTrueProg (x : Word) {F : Nat} (hF : 3 * x.length + 5 ≤ F) :
    ∃ s, s ≤ 3 * x.length + 5 ∧
      evalWordProg F allTrueProg x = some ([decide (x = natToUnary x.length)], s) := by
  have hiter : ∀ (w : Word) (M : Nat), 3 * w.length + 1 ≤ M →
      ∃ s, s ≤ 3 * w.length + 1 ∧
        evalWordProg M (.iter (.tail .id)) w =
          some (if w = natToUnary w.length then [] else w.dropWhile id, s) := by
    intro w
    induction w with
    | nil =>
        intro M hM
        refine ⟨1, by omega, ?_⟩
        unfold evalWordProg
        rw [embedProg, evalOracleProg]
        exact guardSteps_eq_some.mpr ⟨by omega, by simp [natToUnary], rfl⟩
    | cons b bs ih =>
        intro M hM
        cases b with
        | false =>
            refine ⟨1, by omega, ?_⟩
            unfold evalWordProg
            rw [embedProg, evalOracleProg]
            have hne : (false :: bs) ≠ natToUnary (bs.length + 1) := by
              simp [natToUnary, List.replicate_succ]
            exact guardSteps_eq_some.mpr ⟨by omega, by simp [hne, List.dropWhile], rfl⟩
        | true =>
            simp only [List.length_cons] at hM
            have hM0 : M ≠ 0 := by omega
            have hstep : evalWordProg (M - 1) (.tail .id) (true :: bs) = some (bs, 2) := by
              unfold evalWordProg
              rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
              have h1 : guardSteps (M - 1) 1 (true :: bs) = some (true :: bs, 1) :=
                guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
              simp only [h1]
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            obtain ⟨s2, hs2, hrec⟩ := ih (M - 1 - 2) (by omega)
            refine ⟨1 + 2 + s2, by simp; omega, ?_⟩
            unfold evalWordProg at hstep hrec ⊢
            rw [embedProg, evalOracleProg]
            simp only [hM0, ↓reduceDIte, hstep]
            rw [embedProg] at hrec
            simp only [hrec]
            have hiff : (true :: bs = natToUnary (bs.length + 1)) ↔
                (bs = natToUnary bs.length) := by
              simp [natToUnary, List.replicate_succ]
            by_cases hb : bs = natToUnary bs.length
            · have hb' : true :: bs = natToUnary (bs.length + 1) := hiff.mpr hb
              refine guardSteps_eq_some.mpr ⟨by omega, ?_, rfl⟩
              rw [List.length_cons, ite_eq_left_of_eq_true _ _ (eq_true hb'),
                ite_eq_left_of_eq_true _ _ (eq_true hb)]
            · have hb' : true :: bs ≠ natToUnary (bs.length + 1) := fun h => hb (hiff.mp h)
              refine guardSteps_eq_some.mpr ⟨by omega, ?_, rfl⟩
              rw [List.length_cons, ite_eq_right_of_eq_false _ _ (eq_false hb'),
                ite_eq_right_of_eq_false _ _ (eq_false hb), List.dropWhile_cons]; rfl
  obtain ⟨s1, hs1, h1⟩ := hiter x F (by omega)
  by_cases hx : x = natToUnary x.length
  · refine ⟨s1 + 4, by omega, ?_⟩
    unfold evalWordProg at h1 ⊢
    rw [allTrueProg, embedProg, evalOracleProg]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at h1
    simp only [h1]
    have hid : evalOracleProg (fun _ => false) 1 .id [] = some ([], 1) := by
      rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩
    simp only [embedProg]
    simp only [evalOracleProg_branchConst (F := F - s1) hid (by omega)]
    exact guardSteps_eq_some.mpr ⟨by omega, by rw [decide_eq_true hx], rfl⟩
  · have hdw_all : ∀ w : Word, w ≠ natToUnary w.length → ∃ bs, w.dropWhile id = false :: bs := by
      intro w
      induction w with
      | nil => intro h; exact absurd rfl h
      | cons b bs ih =>
          intro h
          cases b with
          | false => exact ⟨bs, rfl⟩
          | true =>
              have hbs : bs ≠ natToUnary bs.length := by
                intro heq; apply h
                rw [List.length_cons, natToUnary, List.replicate_succ, ← natToUnary, ← heq]
              obtain ⟨r, hr⟩ := ih hbs
              exact ⟨r, by rw [List.dropWhile_cons]; exact hr⟩
    obtain ⟨bs, hbs⟩ := hdw_all x hx
    refine ⟨s1 + 4, by omega, ?_⟩
    unfold evalWordProg at h1 ⊢
    rw [allTrueProg, embedProg, evalOracleProg]
    simp only [hx, ↓reduceIte, hbs] at h1
    simp only [h1]
    have hid : evalOracleProg (fun _ => false) 1 .id (false :: bs) =
        some (false :: bs, 1) := by
      rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩
    simp only [embedProg]
    simp only [evalOracleProg_branchConst (F := F - s1) hid (by omega)]
    exact guardSteps_eq_some.mpr ⟨by omega, by rw [decide_eq_false hx], rfl⟩

/-- `WordProg` converting any word `x` to pure unary `natToUnary x.length` in linear time. -/
def toUnaryLenProg : WordProg :=
  .tail (.rev (.unaryLen .id))

/-- Exact evaluation of `toUnaryLenProg`: maps `x` to `natToUnary x.length` in `2 * x.length + 5`
steps. -/
theorem evalWordProg_toUnaryLenProg (x : Word) {F : Nat} (hF : 2 * x.length + 5 ≤ F) :
    evalWordProg F toUnaryLenProg x = some (natToUnary x.length, 2 * x.length + 5) := by
  unfold evalWordProg
  rw [toUnaryLenProg, embedProg, embedProg, embedProg, embedProg,
    evalOracleProg, evalOracleProg, evalOracleProg, evalOracleProg]
  have h1 : guardSteps F 1 x = some (x, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [h1]
  have h2 : guardSteps F (1 + x.length + 1) (unary x.length) =
      some (unary x.length, 1 + x.length + 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [h2, unary_length]
  have h3 : guardSteps F (1 + x.length + 1 + (x.length + 1) + 1) (unary x.length).reverse =
      some ((unary x.length).reverse, 1 + x.length + 1 + (x.length + 1) + 1) :=
    guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [h3]
  have hrev : (unary x.length).reverse.tail = natToUnary x.length := by
    simp [unary, natToUnary]
  rw [hrev]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩

/-- Loop body doubling a unary accumulator while decrementing a unary counter. -/
def pow2StepProg : WordProg :=
  .comp (.tail .id)
    (.branch (.pairL .id)
      (.cons false (.pairR .id))
      (.cons false (.pairR .id))
      (.cons true (mkPairProg (.tail (.pairL .id)) (.append (.pairR .id) (.pairR .id)))))

/-- `WordProg` mapping `x` to `natToUnary (2 ^ x.length)` in `O(2 ^ (2 * x.length))` steps. -/
def pow2UnaryProg : WordProg :=
  .comp
    (.cons true (mkPairProg toUnaryLenProg (.const [true])))
    (.comp (.iter pow2StepProg) (.tail .id))

private theorem evalWordProg_pow2Step (n m : Nat) {F : Nat}
    (hF : 24 * n + 24 * m + 40 ≤ F) :
    ∃ s, s ≤ 24 * n + 24 * m + 40 ∧
      evalWordProg F pow2StepProg (true :: encPair (natToUnary n) (natToUnary m)) =
        some (match n with
          | 0 => false :: natToUnary m
          | n' + 1 => true :: encPair (natToUnary n') (natToUnary (2 * m)), s) := by
  set u := natToUnary n
  set v := natToUnary m
  set p := encPair u v
  have hp_len : p.length = 2 * n + 1 + m := by simp [p, u, v]
  have ht0 : evalWordProg F (.tail .id) (true :: p) = some (p, 2) := by
    unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps F 1 (true :: p) = some (true :: p, 1) :=
      guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  set F1 := F - 2
  have hpl : evalWordProg F1 (.pairL .id) p = some (u, 1 + p.length + 1) := by
    unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps F1 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], rfl⟩
  have hpr : ∀ M, 1 + p.length + 1 ≤ M → evalWordProg M (.pairR .id) p = some (v, 1 + p.length + 1) := by
    intro M hM
    unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps M 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], rfl⟩
  cases n with
  | zero =>
      have hu : u = [] := rfl
      refine ⟨2 + ((1 + p.length + 1) + ((1 + p.length + 1) + 1) + 1), by omega, ?_⟩
      unfold evalWordProg at ht0 hpl ⊢
      dsimp only [F1] at hpl
      rw [pow2StepProg, embedProg, evalOracleProg]
      simp only [ht0]
      rw [embedProg, evalOracleProg]
      simp only [hpl, hu]
      have hpr' := hpr (F1 - (1 + p.length + 1) - 1) (by omega)
      unfold evalWordProg at hpr'
      dsimp only [F1] at hpr'
      rw [embedProg, evalOracleProg]
      simp only [hpr']
      have hc : guardSteps (F - 2 - (1 + p.length + 1) - 1) ((1 + p.length + 1) + 1) (false :: v) =
          some (false :: v, (1 + p.length + 1) + 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hc]
      have hbr : guardSteps (F - 2) ((1 + p.length + 1) + ((1 + p.length + 1) + 1) + 1) (false :: v) =
          some (false :: v, (1 + p.length + 1) + ((1 + p.length + 1) + 1) + 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hbr]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | succ n' =>
      have hu : u = true :: natToUnary n' := by simp [u, natToUnary, List.replicate_succ]
      set F2 := F1 - (1 + p.length + 1) - 1
      have htailL : evalWordProg (1 + p.length + 1 + 1) (.tail (.pairL .id)) p =
          some (natToUnary n', 1 + p.length + 1 + 1) := by
        unfold evalWordProg
        rw [embedProg, embedProg, embedProg, evalOracleProg, evalOracleProg, evalOracleProg]
        have h1 : guardSteps (1 + p.length + 1 + 1) 1 p = some (p, 1) :=
          guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        simp only [h1]
        have h2 : guardSteps (1 + p.length + 1 + 1) (1 + p.length + 1) (pairLeft p) =
            some (u, 1 + p.length + 1) :=
          guardSteps_eq_some.mpr ⟨by omega, by simp [p], rfl⟩
        simp only [h2, hu]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      have hdoub : evalWordProg ((1 + p.length + 1) + (1 + p.length + 1) + m + m + 1)
          (.append (.pairR .id) (.pairR .id)) p =
          some (natToUnary (2 * m), (1 + p.length + 1) + (1 + p.length + 1) + m + m + 1) := by
        set Fd := (1 + p.length + 1) + (1 + p.length + 1) + m + m + 1
        have hpr1 := hpr Fd (by omega)
        have hpr2 := hpr (Fd - (1 + p.length + 1)) (by omega)
        unfold evalWordProg at hpr1 hpr2 ⊢
        rw [embedProg, evalOracleProg]
        simp only [hpr1, hpr2]
        have hv2 : v ++ v = natToUnary (2 * m) := by
          simp [v, natToUnary, Nat.two_mul]
        rw [hv2]
        have hvl : v.length = m := by simp [v]
        rw [hvl]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      have hmk_bound :
          2 * (1 + p.length + 1 + 1) + ((1 + p.length + 1) + (1 + p.length + 1) + m + m + 1) +
            5 * (natToUnary n').length + (natToUnary (2 * m)).length + 5 ≤ F2 := by
        simp only [natToUnary_length]; omega
      obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg htailL hdoub hmk_bound
      simp only [natToUnary_length] at hsmk
      refine ⟨2 + ((1 + p.length + 1) + (smk + 1) + 1), by omega, ?_⟩
      unfold evalWordProg at ht0 hpl hmk ⊢
      dsimp only [F1] at hpl
      dsimp only [F2, F1] at hmk
      rw [pow2StepProg, embedProg, evalOracleProg]
      simp only [ht0]
      rw [embedProg, evalOracleProg]
      simp only [hpl, hu]
      rw [embedProg, evalOracleProg]
      simp only [hmk]
      have hc : guardSteps (F - 2 - (1 + p.length + 1) - 1) (smk + 1)
          (true :: encPair (natToUnary n') (natToUnary (2 * m))) =
          some (true :: encPair (natToUnary n') (natToUnary (2 * m)), smk + 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hc]
      have hbr : guardSteps (F - 2) ((1 + p.length + 1) + (smk + 1) + 1)
          (true :: encPair (natToUnary n') (natToUnary (2 * m))) =
          some (true :: encPair (natToUnary n') (natToUnary (2 * m)),
            (1 + p.length + 1) + (smk + 1) + 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [hbr]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact exponential-time evaluation of `pow2UnaryProg`: outputs `natToUnary (2 ^ x.length)`
in `≤ 140 * 2 ^ (2 * x.length) + 200` steps. -/
theorem evalWordProg_pow2UnaryProg (x : Word) {F : Nat}
    (hF : 140 * 2 ^ (2 * x.length) + 200 ≤ F) :
    ∃ s, s ≤ 140 * 2 ^ (2 * x.length) + 200 ∧
      evalWordProg F pow2UnaryProg x = some (natToUnary (2 ^ x.length), s) := by
  have hloop : ∀ (n m M : Nat), 60 * (n + 1) * (n + 1 + 2 ^ n * m) ≤ M →
      ∃ s, s ≤ 60 * (n + 1) * (n + 1 + 2 ^ n * m) ∧
        evalWordProg M (.iter pow2StepProg) (true :: encPair (natToUnary n) (natToUnary m)) =
          some (false :: natToUnary (2 ^ n * m), s) := by
    intro n
    induction n with
    | zero =>
        intro m M hM
        have hstep0 : 24 * 0 + 24 * m + 40 ≤ M - 1 := by
          have : 24 * 0 + 24 * m + 40 + 1 ≤ M := by nlinarith
          omega
        obtain ⟨s1, hs1, h1⟩ := evalWordProg_pow2Step 0 m (F := M - 1) hstep0
        have hM0 : M ≠ 0 := by nlinarith
        have h1_le : 1 + s1 + 1 ≤ M := by nlinarith
        have h2 : evalWordProg (M - 1 - s1) (.iter pow2StepProg) (false :: natToUnary m) =
            some (false :: natToUnary m, 1) := by
          unfold evalWordProg; rw [embedProg, evalOracleProg]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        refine ⟨1 + s1 + 1, by nlinarith, ?_⟩
        unfold evalWordProg at h1 h2 ⊢
        rw [embedProg, evalOracleProg]
        simp only [hM0, ↓reduceDIte, h1]
        rw [embedProg] at h2
        simp only [h2, Nat.pow_zero, Nat.one_mul]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    | succ n' ih =>
        intro m M hM
        have h2p1 : 1 ≤ 2 ^ (n' + 1) := Nat.one_le_pow (n' + 1) 2 (by decide)
        have hmul_m : m ≤ 2 ^ (n' + 1) * m := Nat.le_mul_of_pos_left m (by omega)
        have hM0 : M ≠ 0 := by nlinarith
        have hpow_eq : 2 ^ n' * (2 * m) = 2 ^ (n' + 1) * m := by rw [Nat.pow_succ]; ring
        have hstep_b : 24 * (n' + 1) + 24 * m + 40 ≤ M - 1 := by
          have : 24 * (n' + 1) + 24 * m + 40 + 1 ≤ M := by nlinarith
          omega
        obtain ⟨s1, hs1, h1⟩ := evalWordProg_pow2Step (n' + 1) m (F := M - 1) hstep_b
        have hrem_b : 60 * (n' + 1) * (n' + 1 + 2 ^ n' * (2 * m)) ≤ M - 1 - s1 := by
          rw [hpow_eq]
          have : 60 * (n' + 1) * (n' + 1 + 2 ^ (n' + 1) * m) + 1 + s1 ≤ M := by nlinarith
          omega
        obtain ⟨s2, hs2, h2⟩ := ih (2 * m) (M - 1 - s1) hrem_b
        rw [hpow_eq] at hs2 h2
        have htot_le : 1 + s1 + s2 ≤ 60 * (n' + 1 + 1) * (n' + 1 + 1 + 2 ^ (n' + 1) * m) := by
          nlinarith
        refine ⟨1 + s1 + s2, htot_le, ?_⟩
        unfold evalWordProg at h1 h2 ⊢
        rw [embedProg, evalOracleProg]
        simp only [hM0, ↓reduceDIte, h1]
        rw [embedProg] at h2
        simp only [h2]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have h1 : evalWordProg (2 * x.length + 5) toUnaryLenProg x =
      some (natToUnary x.length, 2 * x.length + 5) :=
    evalWordProg_toUnaryLenProg x (le_refl _)
  have h2 : evalWordProg 2 (.const [true]) x = some ([true], 2) := by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨by simp, rfl, rfl⟩
  have hmk_b : 2 * (2 * x.length + 5) + 2 + 5 * (natToUnary x.length).length +
      ([true] : Word).length + 5 ≤ F := by
    simp only [natToUnary_length, List.length_singleton]
    have := Nat.lt_two_pow_self (n := 2 * x.length); omega
  obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg h1 h2 hmk_b
  simp only [natToUnary_length, List.length_singleton] at hsmk
  have h2sq_ge : x.length ≤ 2 ^ (2 * x.length) := by
    have := Nat.lt_two_pow_self (n := 2 * x.length); omega
  have hpre : evalWordProg F (.cons true (mkPairProg toUnaryLenProg (.const [true]))) x =
      some (true :: encPair (natToUnary x.length) (natToUnary 1), smk + 1) := by
    unfold evalWordProg at hmk ⊢
    rw [embedProg, evalOracleProg]
    simp only [hmk]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have hlin_pow : x.length + 1 ≤ 2 ^ x.length := by
    induction x.length with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h2mul : 2 ^ (2 * x.length) = 2 ^ x.length * 2 ^ x.length := by
    rw [Nat.two_mul, Nat.pow_add]
  have hloop_120 : 60 * (x.length + 1) * (x.length + 1 + 2 ^ x.length) ≤
      120 * 2 ^ (2 * x.length) := by
    have hsq : (x.length + 1) * (x.length + 1 + 2 ^ x.length) ≤ 2 * 2 ^ (2 * x.length) := by
      rw [h2mul]; nlinarith
    nlinarith
  have hloop_b : 60 * (x.length + 1) * (x.length + 1 + 2 ^ x.length) ≤ F - (smk + 1) - 2 := by
    omega
  obtain ⟨sl, hsl, hl⟩ := hloop x.length 1 (F - (smk + 1)) (by simp only [Nat.mul_one]; omega)
  simp only [Nat.mul_one] at hl hsl
  have hsl_120 : sl ≤ 120 * 2 ^ (2 * x.length) := le_trans hsl hloop_120
  have htl : evalWordProg (F - (smk + 1) - sl) (.tail .id)
      (false :: natToUnary (2 ^ x.length)) = some (natToUnary (2 ^ x.length), 2) := by
    unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have ha : guardSteps (F - (smk + 1) - sl) 1 (false :: natToUnary (2 ^ x.length)) =
        some (false :: natToUnary (2 ^ x.length), 1) :=
      guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [ha]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  refine ⟨(smk + 1) + (sl + 2), by omega, ?_⟩
  unfold evalWordProg at hpre hl htl ⊢
  rw [pow2UnaryProg, embedProg, evalOracleProg]
  simp only [hpre]
  rw [embedProg, evalOracleProg]
  simp only [hl, htl]
  have hcomp2 : guardSteps (F - (smk + 1)) (sl + 2) (natToUnary (2 ^ x.length)) =
      some (natToUnary (2 ^ x.length), sl + 2) :=
    guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [hcomp2]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Polynomial padding preserves `InNP` whenever `pad` is computed in polynomial time by a
`WordProg` `padProg` outputting `natToUnary (pad x.length)`. -/
theorem ly90IntervalPad_inNP {L : Word → Bool} {pad : Nat → Nat}
    (hL : InNP L) (padProg : WordProg) (cp kp : Nat)
    (hpad : ∀ x : Word, ∃ s, evalWordProg (cp * (x.length + 1) ^ kp) padProg x =
      some (natToUnary (pad x.length), s)) :
    InNP (ly90IntervalPad L pad) := by
  obtain ⟨v, cw, kw, ct, kt, hv_halt, hv_comp, hv_sound⟩ := hL
  let checkPair : WordProg :=
    .eq (.pairL .id) (mkPairProg (.pairL (.pairL .id)) (.pairR (.pairL .id)))
  let checkPad : WordProg :=
    .eq (.pairR (.pairL .id)) (.comp (.pairL (.pairL .id)) padProg)
  let runV : WordProg :=
    .comp (mkPairProg (.pairL (.pairL .id)) (.pairR .id)) v
  let ver : WordProg :=
    .branch checkPair (.const [false]) (.const [false])
      (.branch checkPad (.const [false]) (.const [false]) runV)
  set K := max kt kp + 2
  set C := ct + cp + 200
  have hver_eval : ∀ (z w : Word),
      ∃ y s, evalWordProg (C * (z.length + w.length + 1) ^ K) ver (encPair z w) = some (y, s) ∧
        (toBool y = true ↔
          ∃ x p, z = encPair x p ∧ p = natToUnary (pad x.length) ∧
            ∃ yv sv, evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) =
              some (yv, sv) ∧ toBool yv = true) := by
    intro z w
    set N := z.length + w.length + 1
    set F := C * N ^ K
    have hlin : N ≤ N ^ K := Nat.le_self_pow (by omega : K ≠ 0) N
    have hpow_t : N ^ kt ≤ N ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_p : N ^ kp ≤ N ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hez_len : (encPair z w).length ≤ 2 * N := by simp [encPair_length, N]; omega
    have hF_big : 30 * (encPair z w).length + cp * N ^ kp + ct * N ^ kt + 120 ≤ F := by
      have h1 : cp * N ^ kp ≤ cp * N ^ K := Nat.mul_le_mul_left cp hpow_p
      have h2 : ct * N ^ kt ≤ ct * N ^ K := Nat.mul_le_mul_left ct hpow_t
      have h3 : 200 * N ≤ 200 * N ^ K := Nat.mul_le_mul_left 200 hlin
      have hF : F = ct * N ^ K + cp * N ^ K + 200 * N ^ K := by simp only [F, C]; ring
      omega
    have hpL : ∀ M, (encPair z w).length + 2 ≤ M →
        evalWordProg M (.pairL .id) (encPair z w) = some (z, (encPair z w).length + 2) := by
      intro M hM; unfold evalWordProg
      rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
      have h1 : guardSteps M 1 (encPair z w) = some (encPair z w, 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, by simp, by omega⟩
    have hpR : ∀ M, (encPair z w).length + 2 ≤ M →
        evalWordProg M (.pairR .id) (encPair z w) = some (w, (encPair z w).length + 2) := by
      intro M hM; unfold evalWordProg
      rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
      have h1 : guardSteps M 1 (encPair z w) = some (encPair z w, 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, by simp, by omega⟩
    have hpLL : ∀ M, (encPair z w).length + z.length + 3 ≤ M →
        evalWordProg M (.pairL (.pairL .id)) (encPair z w) =
          some (pairLeft z, (encPair z w).length + z.length + 3) := by
      intro M hM
      have h1 := hpL M (by omega)
      unfold evalWordProg at h1 ⊢
      rw [embedProg, evalOracleProg]
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
    have hpRL : ∀ M, (encPair z w).length + z.length + 3 ≤ M →
        evalWordProg M (.pairR (.pairL .id)) (encPair z w) =
          some (pairRight z, (encPair z w).length + z.length + 3) := by
      intro M hM
      have h1 := hpL M (by omega)
      unfold evalWordProg at h1 ⊢
      rw [embedProg, evalOracleProg]
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
    have hpl_le := pairLeft_length_le z
    have hpr_le := pairRight_length_le z
    have hCP : ∃ s, s ≤ 10 * (encPair z w).length + 20 ∧
        evalWordProg F checkPair (encPair z w) =
          some ([decide (z = encPair (pairLeft z) (pairRight z))], s) := by
      have h1 := hpL F (by omega)
      have hmk_b : 2 * ((encPair z w).length + z.length + 3) +
          ((encPair z w).length + z.length + 3) +
          5 * (pairLeft z).length + (pairRight z).length + 5 ≤ F - ((encPair z w).length + 2) := by
        simp only [encPair_length] at hF_big ⊢; omega
      obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg
        (hpLL ((encPair z w).length + z.length + 3) (le_refl _))
        (hpRL ((encPair z w).length + z.length + 3) (le_refl _))
        hmk_b
      have hmin : min z.length (encPair (pairLeft z) (pairRight z)).length ≤ z.length :=
        Nat.min_le_left _ _
      refine ⟨((encPair z w).length + 2) + smk +
        min z.length (encPair (pairLeft z) (pairRight z)).length + 1,
        by simp only [encPair_length] at hsmk ⊢; omega, ?_⟩
      unfold evalWordProg at h1 hmk ⊢
      dsimp only [checkPair]
      rw [embedProg, evalOracleProg]
      simp only [h1, hmk]
      exact guardSteps_eq_some.mpr ⟨by simp only [encPair_length] at hsmk hF_big ⊢; omega, rfl, rfl⟩
    obtain ⟨sCP, hsCP, hevCP⟩ := hCP
    by_cases hpair : z = encPair (pairLeft z) (pairRight z)
    · set x := pairLeft z
      set p := pairRight z
      obtain ⟨sp, hsp⟩ := hpad x
      have hsp_le : sp ≤ cp * N ^ kp :=
        le_trans (evalWordProg_steps_le hsp)
          (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) kp))
      set F2 := F - sCP - 1
      have hPad : ∃ s, s ≤ 4 * (encPair z w).length + cp * N ^ kp + 20 ∧
          evalWordProg F2 checkPad (encPair z w) =
            some ([decide (p = natToUnary (pad x.length))], s) := by
        have h1 := hpRL F2 (by simp only [encPair_length] at hF_big hsCP ⊢; omega)
        have h2 : evalWordProg (F2 - ((encPair z w).length + z.length + 3))
            (.comp (.pairL (.pairL .id)) padProg) (encPair z w) =
            some (natToUnary (pad x.length), ((encPair z w).length + z.length + 3) + sp) := by
          have hll := hpLL (F2 - ((encPair z w).length + z.length + 3))
            (by simp only [encPair_length] at hF_big hsCP ⊢; omega)
          have hsp' := evalWordProg_mono
            (fuel₂ := F2 - ((encPair z w).length + z.length + 3) - ((encPair z w).length + z.length + 3))
            (by simp only [encPair_length] at hF_big hsCP ⊢
                have : cp * (x.length + 1) ^ kp ≤ cp * N ^ kp :=
                  Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) kp)
                omega) padProg x hsp
          unfold evalWordProg at hll hsp' ⊢
          rw [embedProg, evalOracleProg]
          simp only [hll, hsp']
          exact guardSteps_eq_some.mpr
            ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
        have hmin : min p.length (natToUnary (pad x.length)).length ≤ p.length :=
          Nat.min_le_left _ _
        refine ⟨((encPair z w).length + z.length + 3) +
          (((encPair z w).length + z.length + 3) + sp) +
          min p.length (natToUnary (pad x.length)).length + 1,
          by simp only [encPair_length] at hF_big hsCP ⊢; omega, ?_⟩
        unfold evalWordProg at h1 h2 ⊢
        dsimp only [checkPad]
        rw [embedProg, evalOracleProg]
        simp only [h1, h2]
        exact guardSteps_eq_some.mpr
          ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
      obtain ⟨sPad, hsPad, hevPad⟩ := hPad
      by_cases hp_eq : p = natToUnary (pad x.length)
      · set F3 := F2 - sPad - 1
        have hmkXW_b : 2 * ((encPair z w).length + z.length + 3) +
            ((encPair z w).length + 2) + 5 * x.length + w.length + 5 ≤ F3 := by
          simp only [encPair_length] at hF_big hsCP hsPad ⊢; omega
        obtain ⟨smkXW, hsmkXW, hmkXW⟩ := evalWordProg_mkPairProg
          (hpLL ((encPair z w).length + z.length + 3) (le_refl _))
          (hpR ((encPair z w).length + 2) (le_refl _)) hmkXW_b
        obtain ⟨yv, sv, hvy⟩ := hv_halt x w
        have hsv_le : sv ≤ ct * N ^ kt :=
          le_trans (evalWordProg_steps_le hvy)
            (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) kt))
        have hrun : evalWordProg F3 runV (encPair z w) = some (yv, smkXW + sv) := by
          have hvy' := evalWordProg_mono (fuel₂ := F3 - smkXW)
            (by have : ct * (x.length + w.length + 1) ^ kt ≤ ct * N ^ kt :=
                  Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) kt)
                simp only [encPair_length] at hF_big hsCP hsPad hsmkXW ⊢; omega)
            v (encPair x w) hvy
          unfold evalWordProg at hmkXW hvy' ⊢
          dsimp only [runV]
          rw [embedProg, evalOracleProg]
          simp only [hmkXW, hvy']
          exact guardSteps_eq_some.mpr
            ⟨by simp only [encPair_length] at hF_big hsCP hsPad hsmkXW ⊢; omega, rfl, rfl⟩
        refine ⟨yv, sCP + (sPad + (smkXW + sv) + 1) + 1, ?_, ?_⟩
        · unfold evalWordProg at hevCP hevPad hrun ⊢
          dsimp only [ver]
          rw [embedProg, evalOracleProg]
          simp only [hevCP, decide_eq_true hpair]
          dsimp only [F2] at hevPad
          dsimp only [F3, F2] at hrun
          rw [embedProg, evalOracleProg]
          simp only [hevPad, decide_eq_true hp_eq, hrun]
          have h1 : guardSteps (F - sCP - 1) (sPad + (smkXW + sv) + 1) yv =
              some (yv, sPad + (smkXW + sv) + 1) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [encPair_length] at hF_big hsCP hsPad hsmkXW ⊢; omega, rfl, rfl⟩
          simp only [h1]
          exact guardSteps_eq_some.mpr
            ⟨by simp only [encPair_length] at hF_big hsCP hsPad hsmkXW ⊢; omega, rfl, rfl⟩
        · constructor
          · intro htb
            exact ⟨x, p, hpair, hp_eq, yv, sv, hvy, htb⟩
          · rintro ⟨x', p', hz', _, yv', sv', hvy', htb'⟩
            have hxx : x' = x := by rw [hz'] at hpair; simpa [x] using congrArg pairLeft hz'.symm
            subst hxx
            have heq := evalWordProg_det hvy hvy'
            cases heq
            exact htb'
      · refine ⟨[false], sCP + (sPad + 2 + 1) + 1, ?_, ?_⟩
        · unfold evalWordProg at hevCP hevPad ⊢
          dsimp only [ver]
          rw [embedProg, evalOracleProg]
          simp only [hevCP, decide_eq_true hpair]
          dsimp only [F2] at hevPad
          rw [embedProg, evalOracleProg]
          simp only [hevPad, decide_eq_false hp_eq]
          rw [embedProg, evalOracleProg]
          simp only [List.length_singleton]
          have hg1 : guardSteps (F - sCP - 1 - sPad - 1) 2 [false] = some ([false], 2) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [encPair_length] at hF_big hsCP hsPad ⊢; omega, rfl, rfl⟩
          simp only [hg1]
          have hg2 : guardSteps (F - sCP - 1) (sPad + 2 + 1) [false] = some ([false], sPad + 2 + 1) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [encPair_length] at hF_big hsCP hsPad ⊢; omega, rfl, rfl⟩
          simp only [hg2]
          exact guardSteps_eq_some.mpr
            ⟨by simp only [encPair_length] at hF_big hsCP hsPad ⊢; omega, rfl, rfl⟩
        · constructor
          · intro h; simp [toBool] at h
          · rintro ⟨x', p', hz', hp', _⟩
            have hx' : x' = x := by simpa [x] using congrArg pairLeft hz'.symm
            have hp'' : p' = p := by simpa [p] using congrArg pairRight hz'.symm
            subst hx'; subst hp''
            exact False.elim (hp_eq hp')
    · refine ⟨[false], sCP + 2 + 1, ?_, ?_⟩
      · unfold evalWordProg at hevCP ⊢
        dsimp only [ver]
        rw [embedProg, evalOracleProg]
        simp only [hevCP, decide_eq_false hpair]
        rw [embedProg, evalOracleProg]
        simp only [List.length_singleton]
        have hg : guardSteps (F - sCP - 1) 2 [false] = some ([false], 2) :=
          guardSteps_eq_some.mpr ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
        simp only [hg]
        exact guardSteps_eq_some.mpr
          ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
      · constructor
        · intro h; simp [toBool] at h
        · rintro ⟨x', p', hz', _⟩
          exfalso
          apply hpair
          have hx' : pairLeft z = x' := by rw [hz']; simp
          have hp' : pairRight z = p' := by rw [hz']; simp
          rw [hx', hp']; exact hz'
  refine ⟨ver, cw, kw, C, K, ?_, ?_, ?_⟩
  · intro z w
    obtain ⟨y, s, hs, _⟩ := hver_eval z w
    exact ⟨y, s, hs⟩
  · intro z hz
    unfold ly90IntervalPad at hz
    cases hdp : decPair z with
    | none => simp [hdp] at hz
    | some xp =>
        obtain ⟨x, p⟩ := xp
        simp only [hdp, Bool.and_eq_true, decide_eq_true_eq] at hz
        obtain ⟨rfl, hLx⟩ := hz
        have hz_eq := decPair_sound hdp
        have hx_le : x.length ≤ z.length := by rw [hz_eq, encPair_length]; omega
        obtain ⟨w, hw, yv, sv, hvy, htb⟩ := hv_comp x hLx
        have hw' : w.length ≤ cw * (z.length + 1) ^ kw :=
          le_trans hw (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw))
        obtain ⟨y, s, hs, hiff⟩ := hver_eval z w
        exact ⟨w, hw', y, s, hs, hiff.mpr ⟨x, natToUnary (pad x.length), hz_eq, rfl, yv, sv, hvy, htb⟩⟩
  · intro z w y s hs htb
    obtain ⟨y', s', hs', hiff⟩ := hver_eval z w
    have heq := evalWordProg_det hs hs'
    cases heq
    obtain ⟨x, p, rfl, rfl, yv, sv, hvy, htbv⟩ := hiff.mp htb
    rw [ly90IntervalPad_encPair]
    exact hv_sound x w yv sv hvy htbv

/-- Polynomial padding preserves `¬ InP`: if `L ∉ InP` and `pad` is computed in polynomial time
by a `WordProg`, then `ly90IntervalPad L pad ∉ InP`. -/
theorem ly90IntervalPad_not_inP {L : Word → Bool} {pad : Nat → Nat}
    (hnotP : ¬ InP L) (padProg : WordProg) (cp kp : Nat)
    (hpad : ∀ x : Word, ∃ s, evalWordProg (cp * (x.length + 1) ^ kp) padProg x =
      some (natToUnary (pad x.length), s)) :
    ¬ InP (ly90IntervalPad L pad) := by
  intro hPadP
  obtain ⟨c, k, hDT⟩ := hPadP
  have hred : ManyOneRedIn (fun n => (2 * cp + 12) * (n + 1) ^ (kp + 1)) L (ly90IntervalPad L pad) := by
    refine ⟨mkPairProg .id padProg, fun x => ?_⟩
    obtain ⟨sp, hsp⟩ := hpad x
    have hsp_le := evalWordProg_steps_le hsp
    have hpad_len : pad x.length ≤ x.length + sp := by
      simpa only [natToUnary_length] using evalWordProg_output_len_le hsp
    have hlin : x.length + 1 ≤ (x.length + 1) ^ (kp + 1) :=
      Nat.le_self_pow (by omega : kp + 1 ≠ 0) (x.length + 1)
    have hpow : (x.length + 1) ^ kp ≤ (x.length + 1) ^ (kp + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ kp)
    have hbound : 2 * 1 + cp * (x.length + 1) ^ kp + 5 * x.length +
        (natToUnary (pad x.length)).length + 5 ≤
        (2 * cp + 12) * (x.length + 1) ^ (kp + 1) := by
      simp only [natToUnary_length]
      have h1 : cp * (x.length + 1) ^ kp ≤ cp * (x.length + 1) ^ (kp + 1) :=
        Nat.mul_le_mul_left cp hpow
      have h2 : 12 * (x.length + 1) ≤ 12 * (x.length + 1) ^ (kp + 1) :=
        Nat.mul_le_mul_left 12 hlin
      have h3 : (2 * cp + 12) * (x.length + 1) ^ (kp + 1) =
          2 * (cp * (x.length + 1) ^ (kp + 1)) + 12 * (x.length + 1) ^ (kp + 1) := by ring
      omega
    have hid1 : evalWordProg 1 .id x = some (x, 1) := by
      unfold evalWordProg; rw [embedProg, evalOracleProg]
      exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩
    obtain ⟨smk, _, hmk⟩ := evalWordProg_mkPairProg hid1 hsp hbound
    exact ⟨encPair x (natToUnary (pad x.length)), smk, hmk,
      (ly90IntervalPad_encPair L pad x).symm⟩
  -- Transfer via `manyOneRedIn_transfer_dtime`
  have ht2_mono : Monotone (fun n => c * (n + 1) ^ k) := fun a b hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  have hA := manyOneRedIn_transfer_dtime ht2_mono hred hDT
  apply hnotP
  set M := 2 * cp + 13
  set d := kp + 1
  refine ⟨M + c * M ^ k, d + k * d, inDTIME_mono (fun n => ?_) hA⟩
  have h1 : (2 * cp + 12) * (n + 1) ^ d ≤ M * (n + 1) ^ d :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : n + (2 * cp + 12) * (n + 1) ^ d + 1 ≤ M * (n + 1) ^ d := by
    have hlin : n + 1 ≤ (n + 1) ^ d := Nat.le_self_pow (by omega : d ≠ 0) (n + 1)
    have : M * (n + 1) ^ d = (2 * cp + 12) * (n + 1) ^ d + (n + 1) ^ d := by simp only [M]; ring
    omega
  have h3 : (n + (2 * cp + 12) * (n + 1) ^ d + 1) ^ k ≤ M ^ k * (n + 1) ^ (k * d) := by
    calc (n + (2 * cp + 12) * (n + 1) ^ d + 1) ^ k
        ≤ (M * (n + 1) ^ d) ^ k := Nat.pow_le_pow_left h2 k
      _ = M ^ k * ((n + 1) ^ d) ^ k := Nat.mul_pow M _ k
      _ = M ^ k * (n + 1) ^ (k * d) := by rw [← Nat.pow_mul, Nat.mul_comm d k]
  have hpow1 : (n + 1) ^ d ≤ (n + 1) ^ (d + k * d) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right d (k * d))
  have hpow2 : (n + 1) ^ (k * d) ≤ (n + 1) ^ (d + k * d) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left (k * d) d)
  have h3' : c * (n + (2 * cp + 12) * (n + 1) ^ d + 1) ^ k ≤ c * M ^ k * (n + 1) ^ (d + k * d) := by
    calc c * (n + (2 * cp + 12) * (n + 1) ^ d + 1) ^ k
        ≤ c * (M ^ k * (n + 1) ^ (k * d)) := Nat.mul_le_mul_left c h3
      _ = c * M ^ k * (n + 1) ^ (k * d) := by rw [Nat.mul_assoc]
      _ ≤ c * M ^ k * (n + 1) ^ (d + k * d) := Nat.mul_le_mul_left _ hpow2
  have h1' : (2 * cp + 12) * (n + 1) ^ d ≤ M * (n + 1) ^ (d + k * d) :=
    le_trans h1 (Nat.mul_le_mul_left M hpow1)
  have hsum : (M + c * M ^ k) * (n + 1) ^ (d + k * d) =
      M * (n + 1) ^ (d + k * d) + c * M ^ k * (n + 1) ^ (d + k * d) := by ring
  omega

/-- Prefix-witness oracle membership: if a predicate `V : Word → Word → Bool` is decided in
polynomial time by a `WordProg` `v` and `wLen` is computed in polynomial time by `wLenProg`,
then `ly90PrefixOracle V wLen ∈ InNP`. -/
theorem ly90PrefixOracle_inNP {V : Word → Word → Bool} {wLen : Nat → Nat}
    (v wLenProg : WordProg) (cv kv cl kl : Nat)
    (hv : ∀ x w : Word, ∃ y s,
      evalWordProg (cv * (x.length + w.length + 1) ^ kv) v (encPair x w) = some (y, s) ∧
        toBool y = V x w)
    (hwLen : ∀ x : Word, ∃ s,
      evalWordProg (cl * (x.length + 1) ^ kl) wLenProg x = some (natToUnary (wLen x.length), s)) :
    InNP (ly90PrefixOracle V wLen) := by
  let checkPair : WordProg :=
    .eq (.pairL .id) (mkPairProg (.pairL (.pairL .id)) (.pairR (.pairL .id)))
  let fullWit : WordProg := .append (.pairR (.pairL .id)) (.pairR .id)
  let checkLen : WordProg :=
    .eq (.comp fullWit toUnaryLenProg) (.comp (.pairL (.pairL .id)) wLenProg)
  let runV : WordProg := .comp (mkPairProg (.pairL (.pairL .id)) fullWit) v
  let ver : WordProg :=
    .branch checkPair (.const [false]) (.const [false])
      (.branch checkLen (.const [false]) (.const [false]) runV)
  set K := max kv kl + 2
  set C := cv + cl + 200
  have hver_eval : ∀ (z w : Word),
      ∃ y s, evalWordProg (C * (z.length + w.length + 1) ^ K) ver (encPair z w) = some (y, s) ∧
        (toBool y = true ↔
          ∃ x u, z = encPair x u ∧ u.length + w.length = wLen x.length ∧
            V x (u ++ w) = true) := by
    intro z w
    set N := z.length + w.length + 1
    set F := C * N ^ K
    have hlin : N ≤ N ^ K := Nat.le_self_pow (by omega : K ≠ 0) N
    have hpow_v : N ^ kv ≤ N ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_l : N ^ kl ≤ N ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have hez_len : (encPair z w).length ≤ 2 * N := by simp [encPair_length, N]; omega
    have hF_big : 30 * (encPair z w).length + cl * N ^ kl + cv * N ^ kv + 100 ≤ F := by
      have h1 : cl * N ^ kl ≤ cl * N ^ K := Nat.mul_le_mul_left cl hpow_l
      have h2 : cv * N ^ kv ≤ cv * N ^ K := Nat.mul_le_mul_left cv hpow_v
      have h3 : 200 * N ≤ 200 * N ^ K := Nat.mul_le_mul_left 200 hlin
      have hF : F = cv * N ^ K + cl * N ^ K + 200 * N ^ K := by simp only [F, C]; ring
      omega
    have hpL : ∀ M, (encPair z w).length + 2 ≤ M →
        evalWordProg M (.pairL .id) (encPair z w) = some (z, (encPair z w).length + 2) := by
      intro M hM; unfold evalWordProg
      rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
      have h1 : guardSteps M 1 (encPair z w) = some (encPair z w, 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, by simp, by omega⟩
    have hpR : ∀ M, (encPair z w).length + 2 ≤ M →
        evalWordProg M (.pairR .id) (encPair z w) = some (w, (encPair z w).length + 2) := by
      intro M hM; unfold evalWordProg
      rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
      have h1 : guardSteps M 1 (encPair z w) = some (encPair z w, 1) :=
        guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, by simp, by omega⟩
    have hpLL : ∀ M, (encPair z w).length + z.length + 3 ≤ M →
        evalWordProg M (.pairL (.pairL .id)) (encPair z w) =
          some (pairLeft z, (encPair z w).length + z.length + 3) := by
      intro M hM
      have h1 := hpL M (by omega)
      unfold evalWordProg at h1 ⊢
      rw [embedProg, evalOracleProg]
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
    have hpRL : ∀ M, (encPair z w).length + z.length + 3 ≤ M →
        evalWordProg M (.pairR (.pairL .id)) (encPair z w) =
          some (pairRight z, (encPair z w).length + z.length + 3) := by
      intro M hM
      have h1 := hpL M (by omega)
      unfold evalWordProg at h1 ⊢
      rw [embedProg, evalOracleProg]
      simp only [h1]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
    have hpl_le := pairLeft_length_le z
    have hpr_le := pairRight_length_le z
    have hCP : ∃ s, s ≤ 10 * (encPair z w).length + 20 ∧
        evalWordProg F checkPair (encPair z w) =
          some ([decide (z = encPair (pairLeft z) (pairRight z))], s) := by
      have h1 := hpL F (by omega)
      have hmk_b : 2 * ((encPair z w).length + z.length + 3) +
          ((encPair z w).length + z.length + 3) +
          5 * (pairLeft z).length + (pairRight z).length + 5 ≤ F - ((encPair z w).length + 2) := by
        simp only [encPair_length] at hF_big ⊢; omega
      obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg
        (hpLL ((encPair z w).length + z.length + 3) (le_refl _))
        (hpRL ((encPair z w).length + z.length + 3) (le_refl _))
        hmk_b
      have hmin : min z.length (encPair (pairLeft z) (pairRight z)).length ≤ z.length :=
        Nat.min_le_left _ _
      refine ⟨((encPair z w).length + 2) + smk +
        min z.length (encPair (pairLeft z) (pairRight z)).length + 1,
        by simp only [encPair_length] at hsmk ⊢; omega, ?_⟩
      unfold evalWordProg at h1 hmk ⊢
      dsimp only [checkPair]
      rw [embedProg, evalOracleProg]
      simp only [h1, hmk]
      exact guardSteps_eq_some.mpr ⟨by simp only [encPair_length] at hsmk hF_big ⊢; omega, rfl, rfl⟩
    obtain ⟨sCP, hsCP, hevCP⟩ := hCP
    by_cases hpair : z = encPair (pairLeft z) (pairRight z)
    · set x := pairLeft z
      set u := pairRight z
      have hxu_len : x.length + u.length ≤ z.length := by
        rw [hpair, encPair_length]; omega
      obtain ⟨sl, hsl⟩ := hwLen x
      have hsl_le : sl ≤ cl * N ^ kl :=
        le_trans (evalWordProg_steps_le hsl)
          (Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) kl))
      set F2 := F - sCP - 1
      have hfw : ∀ M, 4 * (encPair z w).length + 10 ≤ M →
          ∃ s, s ≤ 4 * (encPair z w).length + 10 ∧
            evalWordProg M fullWit (encPair z w) = some (u ++ w, s) := by
        intro M hM
        have h1 := hpRL M (by simp only [encPair_length] at hM ⊢; omega)
        have h2 := hpR (M - ((encPair z w).length + z.length + 3))
          (by simp only [encPair_length] at hM ⊢; omega)
        refine ⟨((encPair z w).length + z.length + 3) + ((encPair z w).length + 2) +
            u.length + w.length + 1, by simp only [encPair_length] at hM ⊢; omega, ?_⟩
        unfold evalWordProg at h1 h2 ⊢
        dsimp only [fullWit]
        rw [embedProg, evalOracleProg]
        simp only [h1, h2]
        exact guardSteps_eq_some.mpr ⟨by simp only [encPair_length] at hM ⊢; omega, rfl, rfl⟩
      have hCL : ∃ s, s ≤ 9 * (encPair z w).length + cl * N ^ kl + 30 ∧
          evalWordProg F2 checkLen (encPair z w) =
            some ([decide (natToUnary (u ++ w).length = natToUnary (wLen x.length))], s) := by
        obtain ⟨sfw, hsfw, hfw1⟩ := hfw F2 (by simp only [encPair_length] at hF_big hsCP ⊢; omega)
        have htu := evalWordProg_toUnaryLenProg (u ++ w)
          (F := F2 - sfw) (by simp only [List.length_append, encPair_length] at hF_big hsCP hsfw ⊢; omega)
        have hleft : evalWordProg F2 (.comp fullWit toUnaryLenProg) (encPair z w) =
            some (natToUnary (u ++ w).length, sfw + (2 * (u ++ w).length + 5)) := by
          unfold evalWordProg at hfw1 htu ⊢
          rw [embedProg, evalOracleProg]
          simp only [hfw1, htu]
          exact guardSteps_eq_some.mpr
            ⟨by simp only [List.length_append, encPair_length] at hF_big hsCP hsfw ⊢; omega, rfl, rfl⟩
        set tl := sfw + (2 * (u ++ w).length + 5)
        have hright : evalWordProg (F2 - tl) (.comp (.pairL (.pairL .id)) wLenProg) (encPair z w) =
            some (natToUnary (wLen x.length), ((encPair z w).length + z.length + 3) + sl) := by
          have hll := hpLL (F2 - tl)
            (by simp only [tl, List.length_append, encPair_length] at hF_big hsCP hsfw ⊢; omega)
          have hsl' := evalWordProg_mono
            (fuel₂ := F2 - tl - ((encPair z w).length + z.length + 3))
            (by have : cl * (x.length + 1) ^ kl ≤ cl * N ^ kl :=
                  Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) kl)
                simp only [tl, encPair_length] at hF_big hsCP hsfw ⊢
                simp only [List.length_append] at *; omega)
            wLenProg x hsl
          unfold evalWordProg at hll hsl' ⊢
          rw [embedProg, evalOracleProg]
          simp only [hll, hsl']
          exact guardSteps_eq_some.mpr
            ⟨by simp only [tl, List.length_append, encPair_length] at hF_big hsCP hsfw ⊢; omega, rfl, rfl⟩
        have hmin : min (natToUnary (u ++ w).length).length (natToUnary (wLen x.length)).length ≤
            u.length + w.length := by
          simpa only [natToUnary_length, List.length_append] using
            Nat.min_le_left (u.length + w.length) (wLen x.length)
        refine ⟨tl + (((encPair z w).length + z.length + 3) + sl) +
          min (natToUnary (u ++ w).length).length (natToUnary (wLen x.length)).length + 1,
          by simp only [tl, List.length_append, encPair_length, natToUnary_length] at hF_big hsCP hsfw hmin ⊢
             omega, ?_⟩
        unfold evalWordProg at hleft hright ⊢
        dsimp only [checkLen]
        rw [embedProg, evalOracleProg]
        simp only [hleft, hright]
        exact guardSteps_eq_some.mpr
          ⟨by simp only [tl, List.length_append, encPair_length, natToUnary_length] at hF_big hsCP hsfw hmin ⊢
              omega, rfl, rfl⟩
      obtain ⟨sCL, hsCL, hevCL⟩ := hCL
      have hlen_iff : natToUnary (u ++ w).length = natToUnary (wLen x.length) ↔
          u.length + w.length = wLen x.length := by
        constructor
        · intro h; simpa only [natToUnary_length, List.length_append] using congrArg List.length h
        · intro h; simp [List.length_append, h]
      by_cases hlen_eq : u.length + w.length = wLen x.length
      · set F3 := F2 - sCL - 1
        obtain ⟨sfw, hsfw, hfw3⟩ := hfw (4 * (encPair z w).length + 10) (le_refl _)
        have hmk_b : 2 * ((encPair z w).length + z.length + 3) + (4 * (encPair z w).length + 10) +
            5 * x.length + (u ++ w).length + 5 ≤ F3 := by
          simp only [List.length_append, encPair_length] at hF_big hsCP hsCL hsfw ⊢; omega
        obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg
          (hpLL ((encPair z w).length + z.length + 3) (le_refl _)) hfw3 hmk_b
        obtain ⟨yv, sv, hvy, hVeq⟩ := hv x (u ++ w)
        have hsv_le : sv ≤ cv * N ^ kv :=
          le_trans (evalWordProg_steps_le hvy)
            (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by simp; omega) kv))
        have hrun : evalWordProg F3 runV (encPair z w) = some (yv, smk + sv) := by
          have hvy' := evalWordProg_mono (fuel₂ := F3 - smk)
            (by have hcv : cv * (x.length + (u ++ w).length + 1) ^ kv ≤ cv * N ^ kv :=
                  Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by simp; omega) kv)
                simp only [List.length_append, encPair_length] at hF_big hsCP hsCL hsfw hsmk hcv ⊢; omega)
            v (encPair x (u ++ w)) hvy
          unfold evalWordProg at hmk hvy' ⊢
          dsimp only [runV]
          rw [embedProg, evalOracleProg]
          simp only [hmk, hvy']
          exact guardSteps_eq_some.mpr
            ⟨by simp only [List.length_append, encPair_length] at hF_big hsCP hsCL hsfw hsmk ⊢; omega,
              rfl, rfl⟩
        refine ⟨yv, sCP + (sCL + (smk + sv) + 1) + 1, ?_, ?_⟩
        · unfold evalWordProg at hevCP hevCL hrun ⊢
          dsimp only [ver]
          rw [embedProg, evalOracleProg]
          simp only [hevCP, decide_eq_true hpair]
          dsimp only [F2] at hevCL
          rw [embedProg, evalOracleProg]
          have hdec : decide (natToUnary (u ++ w).length = natToUnary (wLen x.length)) = true :=
            decide_eq_true (hlen_iff.mpr hlen_eq)
          dsimp only [F3, F2] at hrun
          simp only [hevCL, hdec, hrun]
          have hg1 : guardSteps (F - sCP - 1) (sCL + (smk + sv) + 1) yv =
              some (yv, sCL + (smk + sv) + 1) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [List.length_append, encPair_length] at hF_big hsCP hsCL hsfw hsmk ⊢; omega,
                rfl, rfl⟩
          simp only [hg1]
          exact guardSteps_eq_some.mpr
            ⟨by simp only [List.length_append, encPair_length] at hF_big hsCP hsCL hsfw hsmk ⊢; omega,
              rfl, rfl⟩
        · constructor
          · intro htb; exact ⟨x, u, hpair, hlen_eq, hVeq.symm.trans htb⟩
          · rintro ⟨x', u', hz', _, hV'⟩
            have hx' : x' = x := by simpa [x] using congrArg pairLeft hz'.symm
            have hu' : u' = u := by simpa [u] using congrArg pairRight hz'.symm
            subst hx'; subst hu'
            exact hVeq.trans hV'
      · refine ⟨[false], sCP + (sCL + 2 + 1) + 1, ?_, ?_⟩
        · unfold evalWordProg at hevCP hevCL ⊢
          dsimp only [ver]
          rw [embedProg, evalOracleProg]
          simp only [hevCP, decide_eq_true hpair]
          dsimp only [F2] at hevCL
          rw [embedProg, evalOracleProg]
          have hdec : decide (natToUnary (u ++ w).length = natToUnary (wLen x.length)) = false :=
            decide_eq_false (fun h => hlen_eq (hlen_iff.mp h))
          simp only [hevCL, hdec]
          rw [embedProg, evalOracleProg]
          simp only [List.length_singleton]
          have hg1 : guardSteps (F - sCP - 1 - sCL - 1) 2 [false] = some ([false], 2) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [encPair_length] at hF_big hsCP hsCL ⊢; omega, rfl, rfl⟩
          simp only [hg1]
          have hg2 : guardSteps (F - sCP - 1) (sCL + 2 + 1) [false] = some ([false], sCL + 2 + 1) :=
            guardSteps_eq_some.mpr
              ⟨by simp only [encPair_length] at hF_big hsCP hsCL ⊢; omega, rfl, rfl⟩
          simp only [hg2]
          exact guardSteps_eq_some.mpr
            ⟨by simp only [encPair_length] at hF_big hsCP hsCL ⊢; omega, rfl, rfl⟩
        · constructor
          · intro h; simp [toBool] at h
          · rintro ⟨x', u', hz', hl', _⟩
            have hx' : x' = x := by simpa [x] using congrArg pairLeft hz'.symm
            have hu' : u' = u := by simpa [u] using congrArg pairRight hz'.symm
            subst hx'; subst hu'
            exact False.elim (hlen_eq hl')
    · refine ⟨[false], sCP + 2 + 1, ?_, ?_⟩
      · unfold evalWordProg at hevCP ⊢
        dsimp only [ver]
        rw [embedProg, evalOracleProg]
        simp only [hevCP, decide_eq_false hpair]
        rw [embedProg, evalOracleProg]
        simp only [List.length_singleton]
        have hg : guardSteps (F - sCP - 1) 2 [false] = some ([false], 2) :=
          guardSteps_eq_some.mpr ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
        simp only [hg]
        exact guardSteps_eq_some.mpr
          ⟨by simp only [encPair_length] at hF_big hsCP ⊢; omega, rfl, rfl⟩
      · constructor
        · intro h; simp [toBool] at h
        · rintro ⟨x', u', hz', _⟩
          exfalso
          apply hpair
          have hx' : pairLeft z = x' := by rw [hz']; simp
          have hu' : pairRight z = u' := by rw [hz']; simp
          rw [hx', hu']; exact hz'
  refine ⟨ver, cl + 1, kl + 1, C, K, ?_, ?_, ?_⟩
  · intro z w
    obtain ⟨y, s, hs, _⟩ := hver_eval z w
    exact ⟨y, s, hs⟩
  · intro z hz
    classical
    unfold ly90PrefixOracle at hz
    cases hdp : decPair z with
    | none => simp [hdp] at hz
    | some xu =>
        obtain ⟨x, u⟩ := xu
        simp only [hdp, decide_eq_true_eq] at hz
        obtain ⟨w, hwlen, hV⟩ := hz
        have hz_eq := decPair_sound hdp
        have hx_le : x.length ≤ z.length := by rw [hz_eq, encPair_length]; omega
        obtain ⟨sl, hsl⟩ := hwLen x
        have hw_le : w.length ≤ (cl + 1) * (z.length + 1) ^ (kl + 1) := by
          have hsl_le := evalWordProg_steps_le hsl
          have hlen_le : wLen x.length ≤ x.length + sl := by
            simpa only [natToUnary_length] using evalWordProg_output_len_le hsl
          have hpow : (x.length + 1) ^ kl ≤ (z.length + 1) ^ (kl + 1) :=
            le_trans (Nat.pow_le_pow_left (by omega) kl)
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ kl))
          have hlin : z.length + 1 ≤ (z.length + 1) ^ (kl + 1) :=
            Nat.le_self_pow (by omega : kl + 1 ≠ 0) (z.length + 1)
          have hmul : (cl + 1) * (z.length + 1) ^ (kl + 1) =
              cl * (z.length + 1) ^ (kl + 1) + (z.length + 1) ^ (kl + 1) := by ring
          have h1 : cl * (x.length + 1) ^ kl ≤ cl * (z.length + 1) ^ (kl + 1) :=
            Nat.mul_le_mul_left cl hpow
          omega
        obtain ⟨y, s, hs, hiff⟩ := hver_eval z w
        exact ⟨w, hw_le, y, s, hs, hiff.mpr ⟨x, u, hz_eq, hwlen, hV⟩⟩
  · intro z w y s hs htb
    obtain ⟨y', s', hs', hiff⟩ := hver_eval z w
    have heq := evalWordProg_det hs hs'
    cases heq
    obtain ⟨x, u, rfl, hwlen, hV⟩ := hiff.mp htb
    exact (ly90PrefixOracle_encPair V wLen x u).mpr ⟨w, hwlen, hV⟩

end PNP.LY90
