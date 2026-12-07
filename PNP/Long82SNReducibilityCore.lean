/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Nondeterministic Polynomial-Time Reducibilities (Long 1982) — Core Model & Lattice

This module formalizes the concrete clocked oracle word-machine model (`OracleProg`, `PolyBound`,
`ExpBound`, `EExpBound`) and the structural core of Timothy J. Long's theory of strong
nondeterministic polynomial-time reducibilities (*"Strong nondeterministic polynomial-time
reducibilities"*, *Theoretical Computer Science* **21**(1):1–25, October 1982,
`doi:10.1016/0304-3975(82)90085-8`), extending Adleman–Manders (1977) `γ`-reducibility and
Ladner–Lynch–Selman (1975) polynomial-time reducibilities.

## Main Components

1. **Binary Words, Self-Delimiting Pairing, Word Lists, and Bit-Nat Codecs (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `Oracle := Word → Bool`, `emptyOracle`,
     `compLang`.
   - Self-delimiting `pairWord`/`unpairWord`, `encodeWordList`/`decodeWordList`, LSB-first
     `bitsToNat`/`natToBits`, and bijective `encodeWordNat`/`decodeWordNat`.
   - Monotone `PolyBound`, `ExpBound` (`2^{O(n)}`), and `EExpBound` (`2^{2^{O(n)}}`).
2. **Concrete Step-Counted Oracle Word Machine (`Section 2`):**
   - `OracleProg`: finite syntactic oracle word-machine with unary/binary bit-word primitives,
     conditionals, local bindings, bit-driven loops, oracle queries, and step-charged oracle-free
     universal simulation `simProg`.
   - Explicit Cantor Gödel numbering `encodeProg`/`decodeProg` (`decodeProg_encodeProg`).
   - Fuel-bounded step-counted evaluator `evalProg` satisfying exact step-budget soundness
     (`evalProg_steps_le_fuel`), fuel monotonicity (`evalProg_mono`), output-length bound
     (`evalProg_length_le`), oracle irrelevance on `OracleFree` programs, and query-logging
     soundness (`evalProgLog`).
3. **Complexity Classes & Syntactic Combinators (`Section 3`):**
   - Concrete clocked `InP`, `PolyFn`, `InNP`, `InCoNP`, `InPOracle`, `InNPOracle`, `InCoNPOracle`,
     `InSigma2Oracle`, `InSigma2`, `InE`, and `InEEXP`.
   - Reusable syntactic `OracleProg` combinators (environment shifting, composition, unary padding
     `polyPadProg`, length comparisons, list-membership / table lookup, and syntactic oracle-table
     substitution `substOracleTable`).
4. **Strong Nondeterministic Reducibilities & Flagship Theorems 1A–1B (`Section 4`):**
   - Concrete deterministic reducibilities (`PolyManyOneRed`, `PolyBttRed`, `PolyTruthTableRed`,
     `PolyTuringRed`) and strong nondeterministic reducibilities (`SNManyOneRed`, `SNBttRed`,
     `SNTruthTableRed`, `SNTuringRed`).
   - **Flagship Theorem 1A (`long82_sn_turing_iff_np_inter_conp_oracle`):**
     `SNTuringRed A B ↔ InNPOracle B A ∧ InCoNPOracle B A` for every `A, B`.
   - **Flagship Theorem 1B (`long82_sn_transitivity_and_lattice`):**
     Unconditional reflexivity and transitivity of `≤_m^{SN}`, `≤_{tt}^{SN}`, and `≤_T^{SN}`,
     together with the full inclusion lattice and `SNTuringRed A emptyOracle ↔ InNP A ∧ InCoNP A`.
-/

set_option autoImplicit false

namespace PNP.Long82SNReducibilityCore

/-! ## Section 1: Binary Words, Self-Delimiting Codecs, and Growth Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Oracle predicate over binary words. -/
abbrev Oracle := Word → Bool

/-- Empty oracle answering `false` on every query. -/
def emptyOracle : Oracle := fun _ => false

/-- Complement of a language `A`. -/
def compLang (A : Lang) : Lang := fun x => !A x

/-- Complement is involutive. -/
@[simp] theorem compLang_compLang (A : Lang) : compLang (compLang A) = A := by
  funext x; simp [compLang]

/-- Boolean interpretation of a word: `true` iff the word begins with `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool [b] = b`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool [] = false`. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Self-delimiting unary prefix `1^n 0`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ m ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate m true ++ [false] ++ rest = unary m ++ rest from rfl, ih]
      rfl

/-- Soundness of `parseUnary`. -/
theorem parseUnary_sound {xs rest : Word} {n : Nat} (h : parseUnary xs = some (n, rest)) :
    xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b tl ih =>
      cases b with
      | false =>
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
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
@[simp] theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h; have := pairWord_length x y; rw [h] at this; simp at this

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

/-- `encodeWordList [] = []`. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- `encodeWordList (w :: ws) = pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Nonempty word lists have nonempty encodings. -/
theorem encodeWordList_ne_nil {w : Word} {ws : List Word} :
    encodeWordList (w :: ws) ≠ [] := by
  simp [encodeWordList]

/-- Length of `ws` is bounded by the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [encodeWordList]; omega

/-- Total bit length of `encodeWordList ws` when every entry has length `≤ M`. -/
theorem encodeWordList_length_le (ws : List Word) (M : Nat)
    (hM : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      have hw : w.length ≤ M := hM w (by simp)
      have hws := ih (fun u hu => hM u (by simp [hu]))
      simp only [encodeWordList_cons, pairWord_length, List.length_cons]
      nlinarith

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

/-- Every word in `decodeWordListAux` has length strictly less than `xs.length`. -/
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

/-- Number of words in `decodeWordListAux` is at most `xs.length`. -/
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

/-- Bit length of `natToBits n` is at most `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          omega

/-- Bijective `Nat` encoding of a binary word for Gödel numbering. -/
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

/-- Concrete monotone polynomial bound `n ↦ c * (n + 1) ^ d + c`. -/
structure PolyBound where
  -- Leading and additive constant `c`.
  c : Nat
  -- Polynomial degree `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (pb : PolyBound) (n : Nat) : Nat :=
  pb.c * (n + 1) ^ pb.d + pb.c

/-- Constant polynomial bound `≥ k`. -/
def PolyBound.const (k : Nat) : PolyBound := ⟨k, 0⟩

/-- Closed-form evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (k n : Nat) : (PolyBound.const k).eval n = 2 * k := by
  simp [PolyBound.const, PolyBound.eval]; omega

/-- Linear polynomial bound `n ↦ c * (n + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Closed-form evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) :
    (PolyBound.linear c).eval n = c * (n + 1) + c := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (pb : PolyBound) {n m : Nat} (h : n ≤ m) :
    pb.eval n ≤ pb.eval m := by
  unfold PolyBound.eval
  have hp : (n + 1) ^ pb.d ≤ (m + 1) ^ pb.d := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left pb.c hp) pb.c

/-- `PolyBound.eval` is always at least `pb.c`. -/
theorem PolyBound.c_le_eval (pb : PolyBound) (n : Nat) : pb.c ≤ pb.eval n := by
  unfold PolyBound.eval; omega

/-- Pointwise dominating sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.c + q.c, max p.d q.d⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  dsimp only [PolyBound.eval, PolyBound.add]
  have h1 : (n + 1) ^ p.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  have hm1 : p.c * (n + 1) ^ p.d ≤ p.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ h1
  have hm2 : q.c * (n + 1) ^ q.d ≤ q.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ h2
  rw [Nat.add_mul]
  omega

/-- Pointwise dominating product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨4 * p.c * q.c + 1, p.d + q.d⟩

/-- `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
theorem PolyBound.le_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  dsimp only [PolyBound.eval, PolyBound.mul]
  have h1 : (n + 1) ^ p.d ≤ (n + 1) ^ (p.d + q.d) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right _ _)
  have h2 : (n + 1) ^ q.d ≤ (n + 1) ^ (p.d + q.d) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left _ _)
  have h3 : (n + 1) ^ (p.d + q.d) = (n + 1) ^ p.d * (n + 1) ^ q.d := Nat.pow_add _ _ _
  have hge1 : 1 ≤ (n + 1) ^ (p.d + q.d) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpc1 : p.c * q.c * (n + 1) ^ p.d ≤ p.c * q.c * (n + 1) ^ (p.d + q.d) :=
    Nat.mul_le_mul_left _ h1
  have hpc2 : p.c * q.c * (n + 1) ^ q.d ≤ p.c * q.c * (n + 1) ^ (p.d + q.d) :=
    Nat.mul_le_mul_left _ h2
  have hpc3 : p.c * q.c ≤ p.c * q.c * (n + 1) ^ (p.d + q.d) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-- Pointwise dominating composition of two `PolyBound`s (`p.eval (q.eval n) ≤ (p.comp q).eval n`). -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (2 * q.c + 1) ^ p.d + p.c, p.d * q.d⟩

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  dsimp only [PolyBound.eval, PolyBound.comp]
  have hpos : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hq : q.c * (n + 1) ^ q.d + q.c + 1 ≤ (2 * q.c + 1) * (n + 1) ^ q.d := by nlinarith
  have hpow : (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d ≤
      ((2 * q.c + 1) * (n + 1) ^ q.d) ^ p.d := Nat.pow_le_pow_left hq p.d
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.d p.d] at hpow
  have hmul : p.c * (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d ≤
      p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := Nat.mul_le_mul_left p.c hpow
  have hge : p.c * (2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) ≤
      (p.c * (2 * q.c + 1) ^ p.d + p.c) * (n + 1) ^ (p.d * q.d) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at hmul
  omega

/-- Single-exponential bound `2^{c * (n + 1)}` for `E = DTIME(2^{O(n)})`. -/
structure ExpBound where
  -- Linear exponent multiplier `c`.
  c : Nat
  deriving DecidableEq, Repr

/-- Evaluate `ExpBound` at length `n`. -/
def ExpBound.eval (eb : ExpBound) (n : Nat) : Nat :=
  2 ^ (eb.c * (n + 1))

/-- Monotonicity of `ExpBound.eval`. -/
theorem ExpBound.eval_mono (eb : ExpBound) {n m : Nat} (h : n ≤ m) :
    eb.eval n ≤ eb.eval m :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left eb.c (Nat.add_le_add_right h 1))

/-- Doubly-exponential bound `2^{2^{c * (n + 1)}}` for `EEXP = DTIME(2^{2^{O(n)}})`. -/
structure EExpBound where
  -- Inner linear exponent multiplier `c`.
  c : Nat
  deriving DecidableEq, Repr

/-- Evaluate `EExpBound` at length `n`. -/
def EExpBound.eval (eb : EExpBound) (n : Nat) : Nat :=
  2 ^ (2 ^ (eb.c * (n + 1)))

/-- Monotonicity of `EExpBound.eval`. -/
theorem EExpBound.eval_mono (eb : EExpBound) {n m : Nat} (h : n ≤ m) :
    eb.eval n ≤ eb.eval m :=
  Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left eb.c (Nat.add_le_add_right h 1)))

/-- Every `ExpBound` is dominated by an `EExpBound`. -/
theorem expBound_le_eexpBound (eb : ExpBound) (n : Nat) :
    eb.eval n ≤ (EExpBound.mk eb.c).eval n := by
  unfold ExpBound.eval EExpBound.eval
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_two_pow_self))

/-- Every `PolyBound` is dominated by an `ExpBound`. -/
theorem polyBound_le_expBound (pb : PolyBound) :
    ∃ eb : ExpBound, ∀ n : Nat, pb.eval n ≤ eb.eval n := by
  refine ⟨⟨pb.c + pb.d + 2⟩, fun n => ?_⟩
  dsimp only [PolyBound.eval, ExpBound.eval]
  have hlin : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : (n + 1) ^ pb.d ≤ 2 ^ (pb.d * (n + 1)) := by
    calc (n + 1) ^ pb.d ≤ (2 ^ (n + 1)) ^ pb.d := Nat.pow_le_pow_left hlin pb.d
      _ = 2 ^ ((n + 1) * pb.d) := (Nat.pow_mul 2 (n + 1) pb.d).symm
      _ = 2 ^ (pb.d * (n + 1)) := by rw [Nat.mul_comm]
  have hc : pb.c ≤ 2 ^ pb.c := Nat.le_of_lt Nat.lt_two_pow_self
  have hc1 : pb.c ≤ 2 ^ (pb.c * (n + 1)) :=
    le_trans hc (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right pb.c (Nat.succ_pos n)))
  have hmul : pb.c * (n + 1) ^ pb.d ≤ 2 ^ ((pb.c + pb.d) * (n + 1)) := by
    calc pb.c * (n + 1) ^ pb.d
        ≤ 2 ^ (pb.c * (n + 1)) * 2 ^ (pb.d * (n + 1)) := Nat.mul_le_mul hc1 hpow
      _ = 2 ^ (pb.c * (n + 1) + pb.d * (n + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((pb.c + pb.d) * (n + 1)) := by rw [Nat.add_mul]
  have hc2 : pb.c ≤ 2 ^ ((pb.c + pb.d) * (n + 1)) :=
    le_trans hc1 (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right (n + 1) (Nat.le_add_right pb.c pb.d)))
  have h2 : 2 * 2 ^ ((pb.c + pb.d) * (n + 1)) ≤ 2 ^ ((pb.c + pb.d + 2) * (n + 1)) := by
    rw [show 2 * 2 ^ ((pb.c + pb.d) * (n + 1)) = 2 ^ ((pb.c + pb.d) * (n + 1) + 1) by
      rw [Nat.pow_succ, Nat.mul_comm]]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  omega

/-! ## Section 2: Concrete Step-Counted Oracle Word Machine (`OracleProg`) -/

/-- Unary primitive bit-word operations of `OracleProg`. -/
inductive UnaryOp : Type where
  -- Prepend a single bit `b`.
  | consBit (b : Bool)
  -- Extract leading bit as singleton word (or `[]` if empty).
  | headBit
  -- Drop leading bit (`List.tail`).
  | tailW
  -- Emptiness test returning `[v.isEmpty]`.
  | isNil
  -- First projection of a self-delimiting pair (`fstWord`).
  | fstW
  -- Second projection of a self-delimiting pair (`sndWord`).
  | sndW
  -- Boolean negation `[!wordToBool v]`.
  | notBool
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
  | .notBool, v => [!wordToBool v]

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
  | notBool => simp [evalUnaryOp]

/-- Binary primitive bit-word operations of `OracleProg`. -/
inductive BinOp : Type where
  -- Exact word equality `[v₁ == v₂]`.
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
  | .eqWord, _, _ => 0
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete, finite syntactic oracle word-machine program over binary strings.
Every instruction carries an explicit bit-level step charge in `evalProg`; oracle queries are
performed via `oracleQuery`, and `simProg` performs step-charged oracle-free universal
simulation with unary budget `bud.length`. -/
inductive OracleProg : Type where
  -- De Bruijn environment variable lookup.
  | var (idx : Nat)
  -- Constant binary word literal.
  | const (w : Word)
  -- Unary primitive operation.
  | unary (op : UnaryOp) (e : OracleProg)
  -- Binary primitive operation.
  | binary (op : BinOp) (e₁ e₂ : OracleProg)
  -- Conditional branch on `wordToBool`.
  | ite (c t f : OracleProg)
  -- Local let-binding pushing value onto environment stack.
  | letE (v body : OracleProg)
  -- Bit-driven loop iterating over bits of `xs`, updating accumulator `acc` via `step`
  -- in environment `[b] :: acc :: env`.
  | loopBits (xs init step : OracleProg)
  -- Oracle query returning `[B q]`.
  | oracleQuery (q : OracleProg)
  -- Step-charged oracle-free universal simulation of `decodeProg (bitsToNat code)` on `[arg]`
  -- with step budget `bud.length`, returning `true :: out` on completion or `[]` on timeout.
  | simProg (codeE argE budE : OracleProg)
  deriving DecidableEq, Repr

/-- Convenience constructor for `consBit`. -/
abbrev OracleProg.consBit (b : Bool) (e : OracleProg) : OracleProg := .unary (.consBit b) e
/-- Convenience constructor for `headBit`. -/
abbrev OracleProg.headBit (e : OracleProg) : OracleProg := .unary .headBit e
/-- Convenience constructor for `tailW`. -/
abbrev OracleProg.tailW (e : OracleProg) : OracleProg := .unary .tailW e
/-- Convenience constructor for `isNil`. -/
abbrev OracleProg.isNil (e : OracleProg) : OracleProg := .unary .isNil e
/-- Convenience constructor for `fstE`. -/
abbrev OracleProg.fstE (e : OracleProg) : OracleProg := .unary .fstW e
/-- Convenience constructor for `sndE`. -/
abbrev OracleProg.sndE (e : OracleProg) : OracleProg := .unary .sndW e
/-- Convenience constructor for `notE`. -/
abbrev OracleProg.notE (e : OracleProg) : OracleProg := .unary .notBool e
/-- Convenience constructor for `eqWord`. -/
abbrev OracleProg.eqWord (e₁ e₂ : OracleProg) : OracleProg := .binary .eqWord e₁ e₂
/-- Convenience constructor for `appendE`. -/
abbrev OracleProg.appendE (e₁ e₂ : OracleProg) : OracleProg := .binary .appendW e₁ e₂
/-- Convenience constructor for `pairE`. -/
abbrev OracleProg.pairE (e₁ e₂ : OracleProg) : OracleProg := .binary .pairW e₁ e₂

/-- Numeric encoding of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6
  | .notBool => 7

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false
  | 1 => .consBit true
  | 2 => .headBit
  | 3 => .tailW
  | 4 => .isNil
  | 5 => .fstW
  | 6 => .sndW
  | _ => .notBool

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

/-- Effective Cantor Gödel numbering `encodeProg : OracleProg → Nat`. -/
def encodeProg : OracleProg → Nat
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
  rcases hp : Nat.unpair n with ⟨a, b⟩
  rw [hp] at h heq
  have hlt : b < Nat.pair a b := by
    unfold Nat.pair
    split
    · rename_i hlt'
      have hpos : 0 < b := by omega
      nlinarith
    · nlinarith
  simpa [heq] using hlt

/-- Total Gödel decoder `decodeProg : Nat → OracleProg`. -/
def decodeProg (n : Nat) : OracleProg :=
  if (Nat.unpair n).1 = 0 then .var (Nat.unpair n).2
  else if (Nat.unpair n).1 = 1 then .const (decodeWordNat (Nat.unpair n).2)
  else if (Nat.unpair n).1 = 2 then
    let q := Nat.unpair (Nat.unpair n).2
    .unary (decodeUnaryOp q.1) (decodeProg q.2)
  else if (Nat.unpair n).1 = 3 then
    let q := Nat.unpair (Nat.unpair n).2
    let r := Nat.unpair q.2
    .binary (decodeBinOp q.1) (decodeProg r.1) (decodeProg r.2)
  else if (Nat.unpair n).1 = 4 then
    let q := Nat.unpair (Nat.unpair n).2
    let r := Nat.unpair q.2
    .ite (decodeProg q.1) (decodeProg r.1) (decodeProg r.2)
  else if (Nat.unpair n).1 = 5 then
    let q := Nat.unpair (Nat.unpair n).2
    .letE (decodeProg q.1) (decodeProg q.2)
  else if (Nat.unpair n).1 = 6 then
    let q := Nat.unpair (Nat.unpair n).2
    let r := Nat.unpair q.2
    .loopBits (decodeProg q.1) (decodeProg r.1) (decodeProg r.2)
  else if (Nat.unpair n).1 = 7 then
    .oracleQuery (decodeProg (Nat.unpair n).2)
  else if (Nat.unpair n).1 = 8 then
    let q := Nat.unpair (Nat.unpair n).2
    let r := Nat.unpair q.2
    .simProg (decodeProg q.1) (decodeProg r.1) (decodeProg r.2)
  else .const []
termination_by n
decreasing_by
  all_goals
    have hlt : (Nat.unpair n).2 < n := unpair_right_lt_of_left_pos (by omega)
    have ha := Nat.unpair_left_le (Nat.unpair n).2
    have hb := Nat.unpair_right_le (Nat.unpair n).2
    have hc := Nat.unpair_left_le (Nat.unpair (Nat.unpair n).2).2
    have hd := Nat.unpair_right_le (Nat.unpair (Nat.unpair n).2).2
    omega

/-- Round-trip law: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | var idx => rw [encodeProg, decodeProg]; simp
  | const w => rw [encodeProg, decodeProg]; simp
  | unary op e ih => rw [encodeProg, decodeProg]; simp [ih]
  | binary op e₁ e₂ ih₁ ih₂ => rw [encodeProg, decodeProg]; simp [ih₁, ih₂]
  | ite c t f ihc iht ihf => rw [encodeProg, decodeProg]; simp [ihc, iht, ihf]
  | letE v b ihv ihb => rw [encodeProg, decodeProg]; simp [ihv, ihb]
  | loopBits xs init step ihx ihi ihs => rw [encodeProg, decodeProg]; simp [ihx, ihi, ihs]
  | oracleQuery q ih => rw [encodeProg, decodeProg]; simp [ih]
  | simProg c a b ihc iha ihb => rw [encodeProg, decodeProg]; simp [ihc, iha, ihb]

/-- Predicate characterizing oracle-free (deterministic base-machine) programs. -/
def OracleFree : OracleProg → Prop
  | .var _ => True
  | .const _ => True
  | .unary _ e => OracleFree e
  | .binary _ e₁ e₂ => OracleFree e₁ ∧ OracleFree e₂
  | .ite c t f => OracleFree c ∧ OracleFree t ∧ OracleFree f
  | .letE v b => OracleFree v ∧ OracleFree b
  | .loopBits xs init step => OracleFree xs ∧ OracleFree init ∧ OracleFree step
  | .oracleQuery _ => False
  | .simProg c a b => OracleFree c ∧ OracleFree a ∧ OracleFree b

/-- Maximum bit-length among words currently in an environment stack. -/
def maxEnv : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnv ws)

/-- Every variable lookup in `env` has length at most `maxEnv env`. -/
theorem getD_length_le_maxEnv (env : List Word) (idx : Nat) :
    (env.getD idx []).length ≤ maxEnv env := by
  induction env generalizing idx with
  | nil => simp [maxEnv]
  | cons w ws ih =>
      cases idx with
      | zero => simp [maxEnv]
      | succ k =>
          have := ih k
          simp only [List.getD_cons_succ, maxEnv]
          exact le_trans this (le_max_right _ _)

mutual
/-- Fuel-bounded, bit-charged step-counted evaluator for `OracleProg`.
Returns `some (val, usedSteps)` iff the evaluation finishes within `fuel` steps, with
`usedSteps ≤ fuel` and `val.length ≤ maxEnv env + usedSteps`. -/
def evalProg : Nat → OracleProg → Oracle → List Word → Option (Word × Nat)
  | 0, _, _, _ => none
  | _ + 1, .var idx, _, env => some (env.getD idx [], 1)
  | fuel + 1, .const w, _, _ =>
      if w.length ≤ fuel then some (w, w.length + 1) else none
  | fuel + 1, .unary op e, B, env =>
      match evalProg fuel e B env with
      | none => none
      | some (v, s) => some (evalUnaryOp op v, s + 1)
  | fuel + 1, .binary op e₁ e₂, B, env =>
      match evalProg fuel e₁ B env with
      | none => none
      | some (v₁, s₁) =>
          match evalProg (fuel - s₁) e₂ B env with
          | none => none
          | some (v₂, s₂) =>
              let cost := binOpCost op v₁ v₂
              if s₁ + s₂ + cost ≤ fuel then
                some (evalBinOp op v₁ v₂, s₁ + s₂ + cost + 1)
              else none
  | fuel + 1, .ite c t f, B, env =>
      match evalProg fuel c B env with
      | none => none
      | some (vc, s₁) =>
          match evalProg (fuel - s₁) (if wordToBool vc then t else f) B env with
          | none => none
          | some (vr, s₂) => some (vr, s₁ + s₂ + 1)
  | fuel + 1, .letE e body, B, env =>
      match evalProg fuel e B env with
      | none => none
      | some (ve, s₁) =>
          match evalProg (fuel - s₁) body B (ve :: env) with
          | none => none
          | some (vr, s₂) => some (vr, s₁ + s₂ + 1)
  | fuel + 1, .loopBits xs init step, B, env =>
      match evalProg fuel xs B env with
      | none => none
      | some (vxs, s₁) =>
          match evalProg (fuel - s₁) init B env with
          | none => none
          | some (vinit, s₂) =>
              match evalLoop (fuel - s₁ - s₂) vxs vinit step B env with
              | none => none
              | some (vr, s₃) => some (vr, s₁ + s₂ + s₃ + 1)
  | fuel + 1, .oracleQuery q, B, env =>
      match evalProg fuel q B env with
      | none => none
      | some (vq, s₁) => some ([B vq], s₁ + 1)
  | fuel + 1, .simProg codeE argE budE, B, env =>
      match evalProg fuel codeE B env with
      | none => none
      | some (vc, s₁) =>
          match evalProg (fuel - s₁) argE B env with
          | none => none
          | some (va, s₂) =>
              match evalProg (fuel - s₁ - s₂) budE B env with
              | none => none
              | some (vb, s₃) =>
                  let rem := fuel - s₁ - s₂ - s₃
                  if _hle : vb.length ≤ rem then
                    match evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] with
                    | none => some ([], s₁ + s₂ + s₃ + vb.length + 1)
                    | some (res, _) => some (true :: res, s₁ + s₂ + s₃ + vb.length + 1)
                  else none
termination_by fuel _ _ _ => (fuel, 1)
decreasing_by
  all_goals
    simp_wf
    exact Prod.Lex.left _ _ (by omega)

/-- Auxiliary bit-driven loop evaluator for `OracleProg.loopBits`. -/
def evalLoop : Nat → Word → Word → OracleProg → Oracle → List Word → Option (Word × Nat)
  | _, [], acc, _, _, _ => some (acc, 0)
  | 0, _ :: _, _, _, _, _ => none
  | fuel + 1, b :: bs, acc, step, B, env =>
      match evalProg fuel step B ([b] :: acc :: env) with
      | none => none
      | some (acc', s₁) =>
          match evalLoop (fuel - s₁) bs acc' step B env with
          | none => none
          | some (vr, s₂) => some (vr, s₁ + s₂ + 1)
termination_by fuel _ _ _ _ _ => (fuel, 0)
decreasing_by
  all_goals
    simp_wf
    exact Prod.Lex.left _ _ (by omega)
end

/-! ### Evaluator Metatheory: Step Bounds, Monotonicity, Output Length, Oracle Irrelevance -/

private theorem evalProg_and_loop_bounds :
    (∀ fuel p B env v s, evalProg fuel p B env = some (v, s) →
      1 ≤ s ∧ s ≤ fuel ∧ v.length ≤ maxEnv env + s) ∧
    (∀ fuel xs acc step B env v s, evalLoop fuel xs acc step B env = some (v, s) →
      s ≤ fuel ∧ v.length ≤ max (maxEnv env) acc.length + s) := by
  suffices h : ∀ n : Nat,
      (∀ fuel, fuel ≤ n → ∀ p B env v s, evalProg fuel p B env = some (v, s) →
        1 ≤ s ∧ s ≤ fuel ∧ v.length ≤ maxEnv env + s) ∧
      (∀ fuel, fuel ≤ n → ∀ xs acc step B env v s, evalLoop fuel xs acc step B env = some (v, s) →
        s ≤ fuel ∧ v.length ≤ max (maxEnv env) acc.length + s) by
    exact ⟨fun f => (h f).1 f (le_refl _), fun f => (h f).2 f (le_refl _)⟩
  intro n
  induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ he => ?_, fun f hf xs _ _ _ _ _ _ he => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg] at he
      · have h0 : f = 0 := by omega
        subst h0
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; omega
        | cons _ _ => simp [evalLoop] at he
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ xs acc step B env v s,
          evalLoop f xs acc step B env = some (v, s) →
          s ≤ f ∧ v.length ≤ max (maxEnv env) acc.length + s := by
        intro f hf xs acc step B env v s he
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; omega
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop] at he
            | succ g =>
                simp only [evalLoop] at he
                split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                rename_i _ acc' s₁ h1 _ vr s₂ h2
                simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                have b1 := ih.1 g (by omega) _ _ _ _ _ h1
                have b2 := ih.2 (g - s₁) (by omega) _ _ _ _ _ _ _ h2
                simp only [maxEnv, List.length_singleton] at b1; omega
      refine ⟨fun f hf p B env v s he => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg] at he
      | succ g =>
          cases p with
          | var idx =>
              simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at he
              rcases he with ⟨rfl, rfl⟩; have := getD_length_le_maxEnv env idx; omega
          | const w =>
              simp only [evalProg] at he
              split at he <;> simp at he; rcases he with ⟨rfl, rfl⟩; omega
          | unary op e =>
              simp only [evalProg] at he
              split at he <;> [simp at he; skip]
              rename_i _ v₁ s₁ h1
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1
              have hop := evalUnaryOp_length_le op v₁; omega
          | binary op e₁ e₂ =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ v₁ s₁ h1 _ v₂ s₂ h2
              split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have hop := evalBinOp_length_le op v₁ v₂; omega
          | ite c t f' =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ vc s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1
              have b2 := ih.1 (g - s₁) (by omega) _ _ _ _ _ h2; omega
          | letE e body =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ ve s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1
              have b2 := ih.1 (g - s₁) (by omega) _ _ _ _ _ h2
              simp only [maxEnv] at b2; omega
          | loopBits xs init step =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vxs s₁ h1 _ vinit s₂ h2 _ vr s₃ h3
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1
              have b2 := ih.1 (g - s₁) (by omega) _ _ _ _ _ h2
              have b3 := ih.2 (g - s₁ - s₂) (by omega) _ _ _ _ _ _ _ h3; omega
          | oracleQuery q =>
              simp only [evalProg] at he
              split at he <;> [simp at he; skip]
              rename_i _ vq s₁ h1
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1; simp; omega
          | simProg codeE argE budE =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vc s₁ h1 _ va s₂ h2 _ vb s₃ h3
              split at he <;> [skip; simp at he]
              rename_i hvb
              have b1 := ih.1 g (by omega) _ _ _ _ _ h1
              have b2 := ih.1 (g - s₁) (by omega) _ _ _ _ _ h2
              have b3 := ih.1 (g - s₁ - s₂) (by omega) _ _ _ _ _ h3
              split at he
              · simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                simp; omega
              · rename_i _ res sr h4
                simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                have b4 := ih.1 vb.length (by omega) _ _ _ _ _ h4
                simp only [maxEnv, Nat.max_zero] at b4; simp only [List.length_cons]; omega

/-- Every successful `evalProg` run consumes between `1` and `fuel` steps. -/
theorem evalProg_steps_le_fuel {fuel : Nat} {p : OracleProg} {B : Oracle} {env : List Word}
    {v : Word} {s : Nat} (h : evalProg fuel p B env = some (v, s)) :
    1 ≤ s ∧ s ≤ fuel :=
  let b := evalProg_and_loop_bounds.1 fuel p B env v s h; ⟨b.1, b.2.1⟩

/-- Every successful `evalLoop` run consumes at most `fuel` steps. -/
theorem evalLoop_steps_le_fuel {fuel : Nat} {xs acc : Word} {step : OracleProg} {B : Oracle}
    {env : List Word} {v : Word} {s : Nat} (h : evalLoop fuel xs acc step B env = some (v, s)) :
    s ≤ fuel :=
  (evalProg_and_loop_bounds.2 fuel xs acc step B env v s h).1

/-- Output word length of any `evalProg` run is bounded by `maxEnv env + usedSteps`. -/
theorem evalProg_length_le {fuel : Nat} {p : OracleProg} {B : Oracle} {env : List Word}
    {v : Word} {s : Nat} (h : evalProg fuel p B env = some (v, s)) :
    v.length ≤ maxEnv env + s :=
  (evalProg_and_loop_bounds.1 fuel p B env v s h).2.2

private theorem evalProg_and_loop_mono :
    (∀ f₁ f₂, f₁ ≤ f₂ → ∀ p B env v s,
      evalProg f₁ p B env = some (v, s) → evalProg f₂ p B env = some (v, s)) ∧
    (∀ f₁ f₂, f₁ ≤ f₂ → ∀ xs acc step B env v s,
      evalLoop f₁ xs acc step B env = some (v, s) → evalLoop f₂ xs acc step B env = some (v, s)) := by
  suffices h : ∀ n : Nat,
      (∀ f₁, f₁ ≤ n → ∀ f₂, f₁ ≤ f₂ → ∀ p B env v s,
        evalProg f₁ p B env = some (v, s) → evalProg f₂ p B env = some (v, s)) ∧
      (∀ f₁, f₁ ≤ n → ∀ f₂, f₁ ≤ f₂ → ∀ xs acc step B env v s,
        evalLoop f₁ xs acc step B env = some (v, s) →
          evalLoop f₂ xs acc step B env = some (v, s)) by
    exact ⟨fun f₁ f₂ hle => (h f₁).1 f₁ (le_refl _) f₂ hle,
           fun f₁ f₂ hle => (h f₁).2 f₁ (le_refl _) f₂ hle⟩
  intro n
  induction n with
  | zero =>
      refine ⟨fun f₁ hf1 _ _ _ _ _ _ _ he => ?_, fun f₁ hf1 f₂ _ xs acc step B env v s he => ?_⟩
      · have : f₁ = 0 := by omega
        subst this; simp [evalProg] at he
      · have : f₁ = 0 := by omega
        subst this
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; simp [evalLoop]
        | cons _ _ => simp [evalLoop] at he
  | succ n ih =>
      have hloop : ∀ f₁, f₁ ≤ n + 1 → ∀ f₂, f₁ ≤ f₂ → ∀ xs acc step B env v s,
          evalLoop f₁ xs acc step B env = some (v, s) →
            evalLoop f₂ xs acc step B env = some (v, s) := by
        intro f₁ hf1 f₂ hle xs acc step B env v s he
        cases xs with
        | nil => simp [evalLoop] at he ⊢; exact he
        | cons b bs =>
            cases f₁ with
            | zero => simp [evalLoop] at he
            | succ g₁ =>
                cases f₂ with
                | zero => omega
                | succ g₂ =>
                    simp only [evalLoop] at he ⊢
                    split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                    rename_i _ acc' s₁ h1 _ vr s₂ h2
                    rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                    rw [ih.2 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ _ _ h2]; exact he
      refine ⟨fun f₁ hf1 f₂ hle p B env v s he => ?_, hloop⟩
      cases f₁ with
      | zero => simp [evalProg] at he
      | succ g₁ =>
          cases f₂ with
          | zero => omega
          | succ g₂ =>
              cases p with
              | var idx => simp [evalProg] at he ⊢; exact he
              | const w =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp only [show w.length ≤ g₂ by omega, ↓reduceIte]; simp at he]
                  exact he
              | unary op e =>
                  simp only [evalProg] at he ⊢; split at he <;> [simp at he; skip]
                  rename_i _ v₁ s₁ h1
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; exact he
              | binary op e₁ e₂ =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                  rename_i _ v₁ s₁ h1 _ v₂ s₂ h2
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                  rw [ih.1 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ h2]; dsimp only
                  split at he <;>
                    [simp only [show s₁ + s₂ + binOpCost op v₁ v₂ ≤ g₂ by omega, ↓reduceIte]; simp at he]
                  exact he
              | ite c t f' =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                  rename_i _ vc s₁ h1 _ vr s₂ h2
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                  rw [ih.1 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ h2]; exact he
              | letE e body =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                  rename_i _ ve s₁ h1 _ vr s₂ h2
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                  rw [ih.1 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ h2]; exact he
              | loopBits xs init step =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
                  rename_i _ vxs s₁ h1 _ vinit s₂ h2 _ vr s₃ h3
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                  rw [ih.1 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ h2]; dsimp only
                  rw [ih.2 (g₁ - s₁ - s₂) (by omega) (g₂ - s₁ - s₂) (by omega) _ _ _ _ _ _ _ h3]
                  exact he
              | oracleQuery q =>
                  simp only [evalProg] at he ⊢; split at he <;> [simp at he; skip]
                  rename_i _ vq s₁ h1
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; exact he
              | simProg codeE argE budE =>
                  simp only [evalProg] at he ⊢
                  split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
                  rename_i _ vc s₁ h1 _ va s₂ h2 _ vb s₃ h3
                  rw [ih.1 g₁ (by omega) g₂ (by omega) _ _ _ _ _ h1]; dsimp only
                  rw [ih.1 (g₁ - s₁) (by omega) (g₂ - s₁) (by omega) _ _ _ _ _ h2]; dsimp only
                  rw [ih.1 (g₁ - s₁ - s₂) (by omega) (g₂ - s₁ - s₂) (by omega) _ _ _ _ _ h3]
                  dsimp only
                  split at he <;>
                    [simp only [show vb.length ≤ g₂ - s₁ - s₂ - s₃ by omega, ↓reduceDIte]; simp at he]
                  exact he

/-- Fuel monotonicity for `evalProg`. -/
theorem evalProg_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {p : OracleProg} {B : Oracle}
    {env : List Word} {v : Word} {s : Nat} (h : evalProg f₁ p B env = some (v, s)) :
    evalProg f₂ p B env = some (v, s) :=
  evalProg_and_loop_mono.1 f₁ f₂ hle p B env v s h

/-- Fuel monotonicity for `evalLoop`. -/
theorem evalLoop_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {xs acc : Word} {step : OracleProg}
    {B : Oracle} {env : List Word} {v : Word} {s : Nat}
    (h : evalLoop f₁ xs acc step B env = some (v, s)) :
    evalLoop f₂ xs acc step B env = some (v, s) :=
  evalProg_and_loop_mono.2 f₁ f₂ hle xs acc step B env v s h

/-- Determinism of `evalProg` across arbitrary fuel budgets. -/
theorem evalProg_det {f₁ f₂ : Nat} {p : OracleProg} {B : Oracle} {env : List Word}
    {v₁ v₂ : Word} {s₁ s₂ : Nat}
    (h₁ : evalProg f₁ p B env = some (v₁, s₁))
    (h₂ : evalProg f₂ p B env = some (v₂, s₂)) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  have hm₁ := evalProg_mono (le_max_left f₁ f₂) h₁
  have hm₂ := evalProg_mono (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  simpa using hm₂

/-- Oracle irrelevance: `OracleFree` programs evaluate identically under any two oracles. -/
theorem evalProg_oracle_irrel :
    ∀ (fuel : Nat) (p : OracleProg) (B C : Oracle) (env : List Word),
      OracleFree p → evalProg fuel p B env = evalProg fuel p C env := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ p B C env, OracleFree p →
        evalProg f p B env = evalProg f p C env) ∧
      (∀ f, f ≤ n → ∀ xs acc step B C env, OracleFree step →
        evalLoop f xs acc step B env = evalLoop f xs acc step C env) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ => ?_, fun f hf xs _ _ _ _ _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg]
      · have h0 : f = 0 := by omega
        subst h0; cases xs <;> simp [evalLoop]
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ xs acc step B C env, OracleFree step →
          evalLoop f xs acc step B env = evalLoop f xs acc step C env := by
        intro f hf xs acc step B C env hof
        cases xs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop]
            | succ g =>
                simp only [evalLoop]; rw [ih.1 g (by omega) step B C _ hof]
                cases evalProg g step C ([b] :: acc :: env) with
                | none => rfl
                | some p1 =>
                    rcases p1 with ⟨acc', s₁⟩; dsimp only
                    rw [ih.2 (g - s₁) (by omega) bs acc' step B C env hof]
      refine ⟨fun f hf p B C env hof => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg]
      | succ g =>
          cases p with
          | var _ | const _ => simp [evalProg]
          | unary op e => simp only [evalProg]; rw [ih.1 g (by omega) e B C env hof]
          | binary op e₁ e₂ =>
              simp only [evalProg]; rw [ih.1 g (by omega) e₁ B C env hof.1]
              cases evalProg g e₁ C env with
              | none => rfl
              | some p1 => rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) e₂ B C env hof.2]
          | ite c t f' =>
              simp only [evalProg]; rw [ih.1 g (by omega) c B C env hof.1]
              cases evalProg g c C env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vc, s₁⟩; dsimp only
                  cases hb : wordToBool vc <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · rw [ih.1 (g - s₁) (by omega) f' B C env hof.2.2]
                  · rw [ih.1 (g - s₁) (by omega) t B C env hof.2.1]
          | letE e body =>
              simp only [evalProg]; rw [ih.1 g (by omega) e B C env hof.1]
              cases evalProg g e C env with
              | none => rfl
              | some p1 => rcases p1 with ⟨ve, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) body B C (ve :: env) hof.2]
          | loopBits xs init step =>
              simp only [evalProg]; rw [ih.1 g (by omega) xs B C env hof.1]
              cases evalProg g xs C env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vxs, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) init B C env hof.2.1]
                  cases evalProg (g - s₁) init C env with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨vinit, s₂⟩; dsimp only
                      rw [ih.2 (g - s₁ - s₂) (by omega) vxs vinit step B C env hof.2.2]
          | oracleQuery _ => exact False.elim hof
          | simProg c a b =>
              simp only [evalProg]; rw [ih.1 g (by omega) c B C env hof.1]
              cases evalProg g c C env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) a B C env hof.2.1]
                  cases evalProg (g - s₁) a C env with
                  | none => rfl
                  | some p2 => rcases p2 with ⟨_, s₂⟩; dsimp only; rw [ih.1 (g - s₁ - s₂) (by omega) b B C env hof.2.2]

/-- All free de Bruijn variables in `p` are strictly less than `k`. -/
def MaxVar : Nat → OracleProg → Prop
  | k, .var idx => idx < k
  | _, .const _ => True
  | k, .unary _ e => MaxVar k e
  | k, .binary _ e₁ e₂ => MaxVar k e₁ ∧ MaxVar k e₂
  | k, .ite c t f => MaxVar k c ∧ MaxVar k t ∧ MaxVar k f
  | k, .letE e body => MaxVar k e ∧ MaxVar (k + 1) body
  | k, .loopBits xs init step => MaxVar k xs ∧ MaxVar k init ∧ MaxVar (k + 2) step
  | k, .oracleQuery q => MaxVar k q
  | k, .simProg c a b => MaxVar k c ∧ MaxVar k a ∧ MaxVar k b

/-- Sanitize any program so all variable references satisfy `MaxVar k`, replacing out-of-range
variables with `.const []` (preserving semantics and step counts on environments of length `≤ k`). -/
def clampVars : Nat → OracleProg → OracleProg
  | k, .var idx => if idx < k then .var idx else .const []
  | _, .const w => .const w
  | k, .unary op e => .unary op (clampVars k e)
  | k, .binary op e₁ e₂ => .binary op (clampVars k e₁) (clampVars k e₂)
  | k, .ite c t f => .ite (clampVars k c) (clampVars k t) (clampVars k f)
  | k, .letE e body => .letE (clampVars k e) (clampVars (k + 1) body)
  | k, .loopBits xs init step =>
      .loopBits (clampVars k xs) (clampVars k init) (clampVars (k + 2) step)
  | k, .oracleQuery q => .oracleQuery (clampVars k q)
  | k, .simProg c a b => .simProg (clampVars k c) (clampVars k a) (clampVars k b)

/-- `clampVars k p` always satisfies `MaxVar k`. -/
theorem clampVars_maxVar (k : Nat) (p : OracleProg) : MaxVar k (clampVars k p) := by
  induction p generalizing k with
  | var idx =>
      unfold clampVars
      split
      · rename_i hlt; exact hlt
      · trivial
  | const _ => trivial
  | unary _ _ ih => exact ih k
  | binary _ _ _ ih₁ ih₂ => exact ⟨ih₁ k, ih₂ k⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc k, iht k, ihf k⟩
  | letE _ _ ihe ihb => exact ⟨ihe k, ihb (k + 1)⟩
  | loopBits _ _ _ ihx ihi ihs => exact ⟨ihx k, ihi k, ihs (k + 2)⟩
  | oracleQuery _ ih => exact ih k
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc k, iha k, ihb k⟩

/-- `clampVars` preserves `OracleFree`. -/
theorem clampVars_oracleFree (k : Nat) (p : OracleProg) (h : OracleFree p) :
    OracleFree (clampVars k p) := by
  induction p generalizing k with
  | var idx => unfold clampVars; split <;> trivial
  | const _ => trivial
  | unary _ _ ih => exact ih k h
  | binary _ _ _ ih₁ ih₂ => exact ⟨ih₁ k h.1, ih₂ k h.2⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc k h.1, iht k h.2.1, ihf k h.2.2⟩
  | letE _ _ ihe ihb => exact ⟨ihe k h.1, ihb (k + 1) h.2⟩
  | loopBits _ _ _ ihx ihi ihs => exact ⟨ihx k h.1, ihi k h.2.1, ihs (k + 2) h.2.2⟩
  | oracleQuery _ => exact False.elim h
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc k h.1, iha k h.2.1, ihb k h.2.2⟩

/-- `clampVars k p` has identical evaluation and step count to `p` on any `env` of length `≤ k`. -/
theorem evalProg_clampVars :
    ∀ (fuel k : Nat) (p : OracleProg) (B : Oracle) (env : List Word),
      env.length ≤ k → evalProg fuel (clampVars k p) B env = evalProg fuel p B env := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ k p B env, env.length ≤ k →
        evalProg f (clampVars k p) B env = evalProg f p B env) ∧
      (∀ f, f ≤ n → ∀ k xs acc step B env, env.length ≤ k →
        evalLoop f xs acc (clampVars (k + 2) step) B env = evalLoop f xs acc step B env) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ => ?_, fun f hf _ xs _ _ _ _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg]
      · have h0 : f = 0 := by omega
        subst h0; cases xs <;> simp [evalLoop]
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ k xs acc step B env, env.length ≤ k →
          evalLoop f xs acc (clampVars (k + 2) step) B env = evalLoop f xs acc step B env := by
        intro f hf k xs acc step B env hlen
        cases xs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop]
            | succ g =>
                simp only [evalLoop]
                rw [ih.1 g (by omega) (k + 2) step B ([b] :: acc :: env) (by simp; omega)]
                cases evalProg g step B ([b] :: acc :: env) with
                | none => rfl
                | some p1 =>
                    rcases p1 with ⟨acc', s₁⟩; dsimp only
                    rw [ih.2 (g - s₁) (by omega) k bs acc' step B env hlen]
      refine ⟨fun f hf k p B env hlen => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg]
      | succ g =>
          cases p with
          | var idx =>
              unfold clampVars; split
              · rfl
              · rename_i hge
                have hget : env.getD idx [] = [] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                simp only [evalProg, List.length_nil, Nat.zero_le, ↓reduceIte, Nat.zero_add, hget]
          | const _ => simp [clampVars, evalProg]
          | unary _ e => simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k e B env hlen]
          | binary _ e₁ e₂ =>
              simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k e₁ B env hlen]
              cases evalProg g e₁ B env with
              | none => rfl
              | some p1 => rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k e₂ B env hlen]
          | ite c t f' =>
              simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k c B env hlen]
              cases evalProg g c B env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vc, s₁⟩; dsimp only
                  cases hb : wordToBool vc <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · rw [ih.1 (g - s₁) (by omega) k f' B env hlen]
                  · rw [ih.1 (g - s₁) (by omega) k t B env hlen]
          | letE e body =>
              simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k e B env hlen]
              cases evalProg g e B env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨ve, s₁⟩; dsimp only
                  rw [ih.1 (g - s₁) (by omega) (k + 1) body B (ve :: env) (by simp; omega)]
          | loopBits xs init step =>
              simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k xs B env hlen]
              cases evalProg g xs B env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vxs, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k init B env hlen]
                  cases evalProg (g - s₁) init B env with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨vinit, s₂⟩; dsimp only
                      rw [ih.2 (g - s₁ - s₂) (by omega) k vxs vinit step B env hlen]
          | oracleQuery q => simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k q B env hlen]
          | simProg c a b =>
              simp only [clampVars, evalProg]; rw [ih.1 g (by omega) k c B env hlen]
              cases evalProg g c B env with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k a B env hlen]
                  cases evalProg (g - s₁) a B env with
                  | none => rfl
                  | some p2 => rcases p2 with ⟨_, s₂⟩; dsimp only; rw [ih.1 (g - s₁ - s₂) (by omega) k b B env hlen]

/-- Programs satisfying `MaxVar k p` ignore environment entries at indices `≥ k`. -/
theorem evalProg_env_append :
    ∀ (fuel k : Nat) (p : OracleProg) (B : Oracle) (env₁ env₂ : List Word),
      MaxVar k p → env₁.length = k →
      evalProg fuel p B (env₁ ++ env₂) = evalProg fuel p B env₁ := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ k p B env₁ env₂, MaxVar k p → env₁.length = k →
        evalProg f p B (env₁ ++ env₂) = evalProg f p B env₁) ∧
      (∀ f, f ≤ n → ∀ k xs acc step B env₁ env₂, MaxVar (k + 2) step → env₁.length = k →
        evalLoop f xs acc step B (env₁ ++ env₂) = evalLoop f xs acc step B env₁) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ _ _ => ?_, fun f hf _ xs _ _ _ _ _ _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg]
      · have h0 : f = 0 := by omega
        subst h0; cases xs <;> simp [evalLoop]
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ k xs acc step B env₁ env₂,
          MaxVar (k + 2) step → env₁.length = k →
          evalLoop f xs acc step B (env₁ ++ env₂) = evalLoop f xs acc step B env₁ := by
        intro f hf k xs acc step B env₁ env₂ hmv hlen
        cases xs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop]
            | succ g =>
                simp only [evalLoop]
                have h1 := ih.1 g (by omega) (k + 2) step B ([b] :: acc :: env₁) env₂ hmv (by simp [hlen])
                simp only [List.cons_append] at h1; rw [h1]
                cases evalProg g step B ([b] :: acc :: env₁) with
                | none => rfl
                | some p1 =>
                    rcases p1 with ⟨acc', s₁⟩; dsimp only
                    rw [ih.2 (g - s₁) (by omega) k bs acc' step B env₁ env₂ hmv hlen]
      refine ⟨fun f hf k p B env₁ env₂ hmv hlen => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg]
      | succ g =>
          cases p with
          | var idx =>
              have hlt : idx < env₁.length := by rw [hlen]; exact hmv
              simp [evalProg, List.getD, List.getElem?_append_left hlt]
          | const _ => simp [evalProg]
          | unary _ e => simp only [evalProg]; rw [ih.1 g (by omega) k e B env₁ env₂ hmv hlen]
          | binary _ e₁ e₂ =>
              simp only [evalProg]; rw [ih.1 g (by omega) k e₁ B env₁ env₂ hmv.1 hlen]
              cases evalProg g e₁ B env₁ with
              | none => rfl
              | some p1 => rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k e₂ B env₁ env₂ hmv.2 hlen]
          | ite c t f' =>
              simp only [evalProg]; rw [ih.1 g (by omega) k c B env₁ env₂ hmv.1 hlen]
              cases evalProg g c B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vc, s₁⟩; dsimp only
                  cases hb : wordToBool vc <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · rw [ih.1 (g - s₁) (by omega) k f' B env₁ env₂ hmv.2.2 hlen]
                  · rw [ih.1 (g - s₁) (by omega) k t B env₁ env₂ hmv.2.1 hlen]
          | letE e body =>
              simp only [evalProg]; rw [ih.1 g (by omega) k e B env₁ env₂ hmv.1 hlen]
              cases evalProg g e B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨ve, s₁⟩; dsimp only
                  have hb := ih.1 (g - s₁) (by omega) (k + 1) body B (ve :: env₁) env₂ hmv.2 (by simp [hlen])
                  simp only [List.cons_append] at hb; rw [hb]
          | loopBits xs init step =>
              simp only [evalProg]; rw [ih.1 g (by omega) k xs B env₁ env₂ hmv.1 hlen]
              cases evalProg g xs B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vxs, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k init B env₁ env₂ hmv.2.1 hlen]
                  cases evalProg (g - s₁) init B env₁ with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨vinit, s₂⟩; dsimp only
                      rw [ih.2 (g - s₁ - s₂) (by omega) k vxs vinit step B env₁ env₂ hmv.2.2 hlen]
          | oracleQuery q => simp only [evalProg]; rw [ih.1 g (by omega) k q B env₁ env₂ hmv hlen]
          | simProg c a b =>
              simp only [evalProg]; rw [ih.1 g (by omega) k c B env₁ env₂ hmv.1 hlen]
              cases evalProg g c B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k a B env₁ env₂ hmv.2.1 hlen]
                  cases evalProg (g - s₁) a B env₁ with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨_, s₂⟩; dsimp only
                      rw [ih.1 (g - s₁ - s₂) (by omega) k b B env₁ env₂ hmv.2.2 hlen]

/-- Calling a `clampVars 1` program in any extended environment `x :: env` matches `[x]`. -/
theorem evalProg_clamp1_cons (fuel : Nat) (p : OracleProg) (B : Oracle) (x : Word)
    (env : List Word) :
    evalProg fuel (clampVars 1 p) B (x :: env) = evalProg fuel p B [x] := by
  have h1 := evalProg_env_append fuel 1 (clampVars 1 p) B [x] env (clampVars_maxVar 1 p) rfl
  have h2 := evalProg_clampVars fuel 1 p B [x] (by simp)
  simpa using h1.trans h2

/-- Replace every `oracleQuery q` with `.letE q (.const [false])` for oracle-free simulation
under `emptyOracle`. -/
def eraseEmptyOracle : OracleProg → OracleProg
  | .var idx => .var idx
  | .const w => .const w
  | .unary op e => .unary op (eraseEmptyOracle e)
  | .binary op e₁ e₂ => .binary op (eraseEmptyOracle e₁) (eraseEmptyOracle e₂)
  | .ite c t f => .ite (eraseEmptyOracle c) (eraseEmptyOracle t) (eraseEmptyOracle f)
  | .letE e b => .letE (eraseEmptyOracle e) (eraseEmptyOracle b)
  | .loopBits xs i s =>
      .loopBits (eraseEmptyOracle xs) (eraseEmptyOracle i) (eraseEmptyOracle s)
  | .oracleQuery q => .letE (eraseEmptyOracle q) (.const [false])
  | .simProg c a b => .simProg (eraseEmptyOracle c) (eraseEmptyOracle a) (eraseEmptyOracle b)

/-- `eraseEmptyOracle p` is always `OracleFree`. -/
theorem eraseEmptyOracle_oracleFree (p : OracleProg) : OracleFree (eraseEmptyOracle p) := by
  induction p with
  | var _ | const _ => trivial
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc, iht, ihf⟩
  | letE _ _ ihe ihb => exact ⟨ihe, ihb⟩
  | loopBits _ _ _ ihx ihi ihs => exact ⟨ihx, ihi, ihs⟩
  | oracleQuery _ ih => exact ⟨ih, trivial⟩
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc, iha, ihb⟩

/-- `eraseEmptyOracle p` reproduces `evalProg` under `emptyOracle` within `3 * s` steps. -/
theorem evalProg_eraseEmptyOracle :
    ∀ (fuel : Nat) (p : OracleProg) (env : List Word) (v : Word) (s : Nat),
      evalProg fuel p emptyOracle env = some (v, s) →
      ∃ s', s' ≤ 3 * s ∧ evalProg (3 * s) (eraseEmptyOracle p) emptyOracle env = some (v, s') := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ p env v s, evalProg f p emptyOracle env = some (v, s) →
        ∃ s', s' ≤ 3 * s ∧
          evalProg (3 * s) (eraseEmptyOracle p) emptyOracle env = some (v, s')) ∧
      (∀ f, f ≤ n → ∀ xs acc step env v s, evalLoop f xs acc step emptyOracle env = some (v, s) →
        ∃ s', s' ≤ 3 * s ∧
          evalLoop (3 * s) xs acc (eraseEmptyOracle step) emptyOracle env = some (v, s')) by
    intro f; exact (h f).1 f (le_refl _)
  intro n
  induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ he => ?_, fun f hf xs _ _ _ _ _ he => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg] at he
      · have h0 : f = 0 := by omega
        subst h0
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; exact ⟨0, le_refl _, by simp [evalLoop]⟩
        | cons _ _ => simp [evalLoop] at he
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ xs acc step env v s,
          evalLoop f xs acc step emptyOracle env = some (v, s) →
          ∃ s', s' ≤ 3 * s ∧
            evalLoop (3 * s) xs acc (eraseEmptyOracle step) emptyOracle env = some (v, s') := by
        intro f hf xs acc step env v s he
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; exact ⟨0, le_refl _, by simp [evalLoop]⟩
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop] at he
            | succ g =>
                simp only [evalLoop] at he
                split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                rename_i _ acc' s₁ h1 _ vr s₂ h2
                simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                rcases ih.1 g (by omega) step _ acc' s₁ h1 with ⟨s₁', hs1', he1'⟩
                rcases ih.2 (g - s₁) (by omega) bs acc' step env vr s₂ h2 with ⟨s₂', hs2', he2'⟩
                refine ⟨s₁' + s₂' + 1, by omega, ?_⟩
                rw [show 3 * (s₁ + s₂ + 1) = (3 * (s₁ + s₂) + 2) + 1 by omega]; simp only [evalLoop]
                rw [evalProg_mono (by omega) he1']; dsimp only; rw [evalLoop_mono (by omega) he2']
      refine ⟨fun f hf p env v s he => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg] at he
      | succ g =>
          cases p with
          | var idx =>
              simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              exact ⟨1, by omega, by simp [eraseEmptyOracle, evalProg]⟩
          | const w =>
              simp only [evalProg] at he; split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              refine ⟨w.length + 1, by omega, ?_⟩
              rw [show 3 * (w.length + 1) = (3 * w.length + 2) + 1 by omega]
              simp [eraseEmptyOracle, evalProg, show w.length ≤ 3 * w.length + 2 by omega]
          | unary op e =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ v₁ s₁ h1; simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) e env v₁ s₁ h1 with ⟨s₁', hs1', he1'⟩
              refine ⟨s₁' + 1, by omega, ?_⟩; rw [show 3 * (s₁ + 1) = (3 * s₁ + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']
          | binary op e₁ e₂ =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ v₁ s₁ h1 _ v₂ s₂ h2; split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) e₁ env v₁ s₁ h1 with ⟨s₁', hs1', he1'⟩
              rcases ih.1 (g - s₁) (by omega) e₂ env v₂ s₂ h2 with ⟨s₂', hs2', he2'⟩
              refine ⟨s₁' + s₂' + binOpCost op v₁ v₂ + 1, by omega, ?_⟩
              rw [show 3 * (s₁ + s₂ + binOpCost op v₁ v₂ + 1) = (3 * (s₁ + s₂ + binOpCost op v₁ v₂) + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
              rw [evalProg_mono (by omega) he2']; dsimp only
              simp only [show s₁' + s₂' + binOpCost op v₁ v₂ ≤
                  3 * (s₁ + s₂ + binOpCost op v₁ v₂) + 2 by omega, ↓reduceIte]
          | ite c t f' =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ vc s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) c env vc s₁ h1 with ⟨s₁', hs1', he1'⟩
              rcases ih.1 (g - s₁) (by omega) _ env vr s₂ h2 with ⟨s₂', hs2', he2'⟩
              refine ⟨s₁' + s₂' + 1, by omega, ?_⟩; rw [show 3 * (s₁ + s₂ + 1) = (3 * (s₁ + s₂) + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
              have hbr : (if wordToBool vc then eraseEmptyOracle t else eraseEmptyOracle f')
                  = eraseEmptyOracle (if wordToBool vc then t else f') := by cases wordToBool vc <;> rfl
              rw [hbr, evalProg_mono (by omega) he2']
          | letE e body =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ ve s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) e env ve s₁ h1 with ⟨s₁', hs1', he1'⟩
              rcases ih.1 (g - s₁) (by omega) body (ve :: env) vr s₂ h2 with ⟨s₂', hs2', he2'⟩
              refine ⟨s₁' + s₂' + 1, by omega, ?_⟩; rw [show 3 * (s₁ + s₂ + 1) = (3 * (s₁ + s₂) + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
              rw [evalProg_mono (by omega) he2']
          | loopBits xs init step =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vxs s₁ h1 _ vinit s₂ h2 _ vr s₃ h3
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) xs env vxs s₁ h1 with ⟨s₁', hs1', he1'⟩
              rcases ih.1 (g - s₁) (by omega) init env vinit s₂ h2 with ⟨s₂', hs2', he2'⟩
              rcases ih.2 (g - s₁ - s₂) (by omega) vxs vinit step env vr s₃ h3 with ⟨s₃', hs3', he3'⟩
              refine ⟨s₁' + s₂' + s₃' + 1, by omega, ?_⟩
              rw [show 3 * (s₁ + s₂ + s₃ + 1) = (3 * (s₁ + s₂ + s₃) + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
              rw [evalProg_mono (by omega) he2']; dsimp only; rw [evalLoop_mono (by omega) he3']
          | oracleQuery q =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ vq s₁ h1; simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) q env vq s₁ h1 with ⟨s₁', hs1', he1'⟩
              refine ⟨s₁' + 2 + 1, by omega, ?_⟩; rw [show 3 * (s₁ + 1) = (3 * s₁ + 2) + 1 by omega]
              simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
              obtain ⟨m, hm⟩ : ∃ m, 3 * s₁ + 2 - s₁' = m + 1 := ⟨3 * s₁ + 2 - s₁' - 1, by omega⟩
              rw [hm]; simp [evalProg, emptyOracle, show 1 ≤ m by omega]
          | simProg codeE argE budE =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vc s₁ h1 _ va s₂ h2 _ vb s₃ h3; split at he <;> [skip; simp at he]
              rcases ih.1 g (by omega) codeE env vc s₁ h1 with ⟨s₁', hs1', he1'⟩
              rcases ih.1 (g - s₁) (by omega) argE env va s₂ h2 with ⟨s₂', hs2', he2'⟩
              rcases ih.1 (g - s₁ - s₂) (by omega) budE env vb s₃ h3 with ⟨s₃', hs3', he3'⟩
              cases h4 : evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] <;> (
                simp only [h4, Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                refine ⟨s₁' + s₂' + s₃' + vb.length + 1, by omega, ?_⟩
                rw [show 3 * (s₁ + s₂ + s₃ + vb.length + 1) = (3 * (s₁ + s₂ + s₃ + vb.length) + 2) + 1 by omega]
                simp only [eraseEmptyOracle, evalProg]; rw [evalProg_mono (by omega) he1']; dsimp only
                rw [evalProg_mono (by omega) he2']; dsimp only; rw [evalProg_mono (by omega) he3']; dsimp only
                simp only [show vb.length ≤ 3 * (s₁ + s₂ + s₃ + vb.length) + 2 - s₁' - s₂' - s₃' by omega,
                  ↓reduceDIte, h4])

/-! ## Section 3: Concrete Clocked Complexity Classes & Syntactic Combinators -/

/-- Program `p` computes word function `f` under oracle `B` within polynomial bound `pb`. -/
def ComputesInPoly (p : OracleProg) (B : Oracle) (pb : PolyBound) (f : Word → Word) : Prop :=
  ∀ x : Word, ∃ s, evalProg (pb.eval x.length) p B [x] = some (f x, s)

/-- Program `p` decides language `L` under oracle `B` within polynomial bound `pb`. -/
def DecidesInPoly (p : OracleProg) (B : Oracle) (pb : PolyBound) (L : Lang) : Prop :=
  ∀ x : Word, ∃ v s, evalProg (pb.eval x.length) p B [x] = some (v, s) ∧ wordToBool v = L x

/-- Deterministic polynomial-time computable word function (`FP`). -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : OracleProg) (pb : PolyBound), OracleFree p ∧ ComputesInPoly p emptyOracle pb f

/-- Deterministic polynomial-time decision class (`P`). -/
def InP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (pb : PolyBound), OracleFree p ∧ DecidesInPoly p emptyOracle pb L

/-- Relativized deterministic polynomial-time decision class (`P^B`). -/
def InPOracle (B : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (pb : PolyBound), DecidesInPoly p B pb L

/-- Relativized nondeterministic polynomial-time decision class (`NP^B`). -/
def InNPOracle (B : Oracle) (L : Lang) : Prop :=
  ∃ (V : Lang) (p : OracleProg) (pbTime pbWit : PolyBound),
    DecidesInPoly p B pbTime V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ pbWit.eval x.length ∧ V (pairWord x w) = true

/-- Relativized co-nondeterministic polynomial-time decision class (`co-NP^B`). -/
def InCoNPOracle (B : Oracle) (L : Lang) : Prop :=
  InNPOracle B (compLang L)

/-- Unrelativized nondeterministic polynomial-time decision class (`NP`). -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (p : OracleProg) (pbTime pbWit : PolyBound),
    OracleFree p ∧ DecidesInPoly p emptyOracle pbTime V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ pbWit.eval x.length ∧ V (pairWord x w) = true

/-- Unrelativized co-nondeterministic polynomial-time decision class (`co-NP`). -/
def InCoNP (L : Lang) : Prop :=
  InNP (compLang L)

/-- Relativized second level of the polynomial hierarchy (`Σ_2^{P, B}`). -/
def InSigma2Oracle (B : Oracle) (L : Lang) : Prop :=
  ∃ (V : Lang) (p : OracleProg) (pbTime pbWit : PolyBound),
    DecidesInPoly p B pbTime V ∧
    ∀ x : Word, L x = true ↔
      ∃ w₁ : Word, w₁.length ≤ pbWit.eval x.length ∧
        ∀ w₂ : Word, w₂.length ≤ pbWit.eval x.length →
          V (pairWord x (pairWord w₁ w₂)) = true

/-- Unrelativized second level of the polynomial hierarchy (`Σ_2^P`). -/
def InSigma2 (L : Lang) : Prop :=
  InSigma2Oracle emptyOracle L

/-- Deterministic single-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : OracleProg) (eb : ExpBound),
    OracleFree p ∧
    ∀ x : Word, ∃ v s, evalProg (eb.eval x.length) p emptyOracle [x] = some (v, s) ∧
      wordToBool v = L x

/-- Deterministic doubly-exponential time `EEXP = DTIME(2^{2^{O(n)}})`. -/
def InEEXP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (eb : EExpBound),
    OracleFree p ∧
    ∀ x : Word, ∃ v s, evalProg (eb.eval x.length) p emptyOracle [x] = some (v, s) ∧
      wordToBool v = L x

/-- `P` coincides with `P^{∅}`. -/
theorem inP_iff_inPOracle_empty (L : Lang) : InP L ↔ InPOracle emptyOracle L := by
  constructor
  · rintro ⟨p, pb, _, hdec⟩; exact ⟨p, pb, hdec⟩
  · rintro ⟨p, pb, hdec⟩
    refine ⟨eraseEmptyOracle p, ⟨3 * pb.c, pb.d⟩, eraseEmptyOracle_oracleFree p, fun x => ?_⟩
    rcases hdec x with ⟨v, s, hev, hvb⟩
    have hs := (evalProg_steps_le_fuel hev).2
    rcases evalProg_eraseEmptyOracle _ p [x] v s hev with ⟨s', _, hev'⟩
    have hle : 3 * s ≤ (PolyBound.mk (3 * pb.c) pb.d).eval x.length := by
      dsimp only [PolyBound.eval] at hs ⊢; nlinarith
    exact ⟨v, s', evalProg_mono hle hev', hvb⟩

/-- `NP` coincides with `NP^{∅}`. -/
theorem inNP_iff_inNPOracle_empty (L : Lang) : InNP L ↔ InNPOracle emptyOracle L := by
  constructor
  · rintro ⟨V, p, pbT, pbW, _, hdec, hiff⟩; exact ⟨V, p, pbT, pbW, hdec, hiff⟩
  · rintro ⟨V, p, pbT, pbW, hdec, hiff⟩
    rcases (inP_iff_inPOracle_empty V).mpr ⟨p, pbT, hdec⟩ with ⟨p', pbT', hof', hdec'⟩
    exact ⟨V, p', pbT', pbW, hof', hdec', hiff⟩

/-- `co-NP` coincides with `co-NP^{∅}`. -/
theorem inCoNP_iff_inCoNPOracle_empty (L : Lang) : InCoNP L ↔ InCoNPOracle emptyOracle L :=
  inNP_iff_inNPOracle_empty (compLang L)

/-! ### Step-Compositional `evalProg` Helpers -/

/-- Stepping helper for `.var`. -/
theorem evalProg_var_of {f : Nat} (hf : 1 ≤ f) (idx : Nat) (B : Oracle) (env : List Word) :
    evalProg f (.var idx) B env = some (env.getD idx [], 1) := by
  cases f with | zero => omega | succ _ => simp [evalProg]

/-- Stepping helper for `.const`. -/
theorem evalProg_const_of {f : Nat} {w : Word} (hf : w.length + 1 ≤ f) (B : Oracle)
    (env : List Word) :
    evalProg f (.const w) B env = some (w, w.length + 1) := by
  cases f with
  | zero => omega
  | succ g => simp [evalProg, show w.length ≤ g by omega]

/-- Stepping helper for `.unary`. -/
theorem evalProg_unary_of {f f₁ s : Nat} {op : UnaryOp} {e : OracleProg} {B : Oracle}
    {env : List Word} {v : Word} (h : evalProg f₁ e B env = some (v, s)) (hf : f₁ + 1 ≤ f) :
    evalProg f (.unary op e) B env = some (evalUnaryOp op v, s + 1) := by
  cases f with
  | zero => omega
  | succ g => simp only [evalProg]; rw [evalProg_mono (by omega) h]

/-- Stepping helper for `.binary`. -/
theorem evalProg_binary_of {f f₁ f₂ s₁ s₂ : Nat} {op : BinOp} {e₁ e₂ : OracleProg} {B : Oracle}
    {env : List Word} {v₁ v₂ : Word}
    (h₁ : evalProg f₁ e₁ B env = some (v₁, s₁)) (h₂ : evalProg f₂ e₂ B env = some (v₂, s₂))
    (hf : f₁ + f₂ + binOpCost op v₁ v₂ + 1 ≤ f) :
    evalProg f (.binary op e₁ e₂) B env =
      some (evalBinOp op v₁ v₂, s₁ + s₂ + binOpCost op v₁ v₂ + 1) := by
  have hs₁ := (evalProg_steps_le_fuel h₁).2
  have hs₂ := (evalProg_steps_le_fuel h₂).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalProg]
      rw [evalProg_mono (by omega) h₁]; dsimp only
      rw [evalProg_mono (by omega) h₂]; dsimp only
      simp only [show s₁ + s₂ + binOpCost op v₁ v₂ ≤ g by omega, ↓reduceIte]

/-- Stepping helper for `.ite`. -/
theorem evalProg_ite_of {f f₁ f₂ s₁ s₂ : Nat} {c t f' : OracleProg} {B : Oracle}
    {env : List Word} {vc vr : Word}
    (hc : evalProg f₁ c B env = some (vc, s₁))
    (hbr : evalProg f₂ (if wordToBool vc then t else f') B env = some (vr, s₂))
    (hf : f₁ + f₂ + 1 ≤ f) :
    evalProg f (.ite c t f') B env = some (vr, s₁ + s₂ + 1) := by
  have hs₁ := (evalProg_steps_le_fuel hc).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalProg]
      rw [evalProg_mono (by omega) hc]; dsimp only
      rw [evalProg_mono (by omega) hbr]

/-- Stepping helper for `.letE`. -/
theorem evalProg_letE_of {f f₁ f₂ s₁ s₂ : Nat} {e body : OracleProg} {B : Oracle}
    {env : List Word} {ve vr : Word}
    (he : evalProg f₁ e B env = some (ve, s₁))
    (hb : evalProg f₂ body B (ve :: env) = some (vr, s₂))
    (hf : f₁ + f₂ + 1 ≤ f) :
    evalProg f (.letE e body) B env = some (vr, s₁ + s₂ + 1) := by
  have hs₁ := (evalProg_steps_le_fuel he).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalProg]
      rw [evalProg_mono (by omega) he]; dsimp only
      rw [evalProg_mono (by omega) hb]

/-- Stepping helper for `.loopBits`. -/
theorem evalProg_loopBits_of {f f₁ f₂ f₃ s₁ s₂ s₃ : Nat} {xs init step : OracleProg} {B : Oracle}
    {env : List Word} {vxs vinit vr : Word}
    (hx : evalProg f₁ xs B env = some (vxs, s₁))
    (hi : evalProg f₂ init B env = some (vinit, s₂))
    (hl : evalLoop f₃ vxs vinit step B env = some (vr, s₃))
    (hf : f₁ + f₂ + f₃ + 1 ≤ f) :
    evalProg f (.loopBits xs init step) B env = some (vr, s₁ + s₂ + s₃ + 1) := by
  have hs₁ := (evalProg_steps_le_fuel hx).2
  have hs₂ := (evalProg_steps_le_fuel hi).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalProg]
      rw [evalProg_mono (by omega) hx]; dsimp only
      rw [evalProg_mono (by omega) hi]; dsimp only
      rw [evalLoop_mono (by omega) hl]

/-- Stepping helper for `.oracleQuery`. -/
theorem evalProg_query_of {f f₁ s : Nat} {q : OracleProg} {B : Oracle}
    {env : List Word} {vq : Word} (h : evalProg f₁ q B env = some (vq, s)) (hf : f₁ + 1 ≤ f) :
    evalProg f (.oracleQuery q) B env = some ([B vq], s + 1) := by
  cases f with
  | zero => omega
  | succ g => simp only [evalProg]; rw [evalProg_mono (by omega) h]

/-- Stepping helper for `.simProg`. -/
theorem evalProg_simProg_of {f f₁ f₂ f₃ s₁ s₂ s₃ : Nat} {c a b : OracleProg} {B : Oracle}
    {env : List Word} {vc va vb : Word}
    (hc : evalProg f₁ c B env = some (vc, s₁))
    (ha : evalProg f₂ a B env = some (va, s₂))
    (hb : evalProg f₃ b B env = some (vb, s₃))
    (hf : f₁ + f₂ + f₃ + vb.length + 1 ≤ f) :
    evalProg f (.simProg c a b) B env =
      match evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] with
      | none => some ([], s₁ + s₂ + s₃ + vb.length + 1)
      | some (res, _) => some (true :: res, s₁ + s₂ + s₃ + vb.length + 1) := by
  have hs₁ := (evalProg_steps_le_fuel hc).2
  have hs₂ := (evalProg_steps_le_fuel ha).2
  have hs₃ := (evalProg_steps_le_fuel hb).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalProg]
      rw [evalProg_mono (by omega) hc]; dsimp only
      rw [evalProg_mono (by omega) ha]; dsimp only
      rw [evalProg_mono (by omega) hb]; dsimp only
      simp only [show vb.length ≤ g - s₁ - s₂ - s₃ by omega, ↓reduceDIte]

/-- Stepping helper for `evalLoop` on a cons list. -/
theorem evalLoop_cons_of {f f₁ f₂ s₁ s₂ : Nat} {b : Bool} {bs acc acc' vr : Word}
    {step : OracleProg} {B : Oracle} {env : List Word}
    (h₁ : evalProg f₁ step B ([b] :: acc :: env) = some (acc', s₁))
    (h₂ : evalLoop f₂ bs acc' step B env = some (vr, s₂))
    (hf : f₁ + f₂ + 1 ≤ f) :
    evalLoop f (b :: bs) acc step B env = some (vr, s₁ + s₂ + 1) := by
  have hs₁ := (evalProg_steps_le_fuel h₁).2
  cases f with
  | zero => omega
  | succ g =>
      simp only [evalLoop]
      rw [evalProg_mono (by omega) h₁]; dsimp only
      rw [evalLoop_mono (by omega) h₂]

/-! ### Basic `PolyFn`, `InP`, and `InPOracle` Combinators -/

/-- Enlarge the polynomial time bound of `ComputesInPoly`. -/
theorem computesInPoly_mono {p : OracleProg} {B : Oracle} {pb₁ pb₂ : PolyBound} {f : Word → Word}
    (h : ComputesInPoly p B pb₁ f) (hle : ∀ n, pb₁.eval n ≤ pb₂.eval n) :
    ComputesInPoly p B pb₂ f := fun x => by
  rcases h x with ⟨s, hs⟩
  exact ⟨s, evalProg_mono (hle x.length) hs⟩

/-- Enlarge the polynomial time bound of `DecidesInPoly`. -/
theorem decidesInPoly_mono {p : OracleProg} {B : Oracle} {pb₁ pb₂ : PolyBound} {L : Lang}
    (h : DecidesInPoly p B pb₁ L) (hle : ∀ n, pb₁.eval n ≤ pb₂.eval n) :
    DecidesInPoly p B pb₂ L := fun x => by
  rcases h x with ⟨v, s, hs, hvb⟩
  exact ⟨v, s, evalProg_mono (hle x.length) hs, hvb⟩

/-- Every `PolyFn` has polynomial output length (`|(f x)| ≤ pb.eval |x|`). -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ pb : PolyBound, ∀ x : Word, (f x).length ≤ pb.eval x.length := by
  rcases hf with ⟨p, pb, _, hc⟩
  refine ⟨pb.add (PolyBound.linear 1), fun x => ?_⟩
  rcases hc x with ⟨s, hs⟩
  have hl := evalProg_length_le hs
  have hst := (evalProg_steps_le_fuel hs).2
  have hadd := pb.le_add (PolyBound.linear 1) x.length
  simp only [maxEnv, Nat.max_zero] at hl
  simp only [PolyBound.eval_linear] at hadd
  omega

/-- Identity function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨.var 0, PolyBound.const 2, trivial, fun x =>
    ⟨1, evalProg_var_of (by simp) 0 emptyOracle [x]⟩⟩

/-- Any constant word function is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) :=
  ⟨.const w, PolyBound.const (w.length + 2), trivial, fun x =>
    ⟨w.length + 1, evalProg_const_of (by simp; omega) emptyOracle [x]⟩⟩

/-- `fstWord` is in `PolyFn`. -/
theorem polyFn_fst : PolyFn fstWord :=
  ⟨.fstE (.var 0), PolyBound.const 4, trivial, fun x =>
    ⟨2, evalProg_unary_of (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x]) (by simp)⟩⟩

/-- `sndWord` is in `PolyFn`. -/
theorem polyFn_snd : PolyFn sndWord :=
  ⟨.sndE (.var 0), PolyBound.const 4, trivial, fun x =>
    ⟨2, evalProg_unary_of (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x]) (by simp)⟩⟩

/-- Composition of two `PolyFn`s is in `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, pbf, hoff, hcf⟩
  rcases hg with ⟨pg, pbg, hofg, hcg⟩
  rcases polyFn_length_bound ⟨pg, pbg, hofg, hcg⟩ with ⟨pbl, hbl⟩
  let pbTot := (pbg.add (pbf.comp pbl)).add (PolyBound.const 2)
  refine ⟨.letE pg (clampVars 1 pf), pbTot, ⟨hofg, clampVars_oracleFree 1 pf hoff⟩, fun x => ?_⟩
  rcases hcg x with ⟨sg, hsg⟩
  rcases hcf (g x) with ⟨sf, hsf⟩
  have hfl : pbf.eval (g x).length ≤ (pbf.comp pbl).eval x.length :=
    le_trans (pbf.eval_mono (hbl x)) (pbf.le_comp pbl x.length)
  have h1 := pbg.le_add (pbf.comp pbl) x.length
  have h2 := (pbg.add (pbf.comp pbl)).le_add (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at h2
  have hsf' : evalProg (pbf.eval (g x).length) (clampVars 1 pf) emptyOracle [g x, x] =
      some (f (g x), sf) := by rw [evalProg_clamp1_cons]; exact hsf
  exact ⟨sg + sf + 1, evalProg_letE_of hsg hsf' (by dsimp only [pbTot]; omega)⟩

/-- Pairing two `PolyFn`s is in `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨pf, pbf, hoff, hcf⟩
  rcases hg with ⟨pg, pbg, hofg, hcg⟩
  rcases polyFn_length_bound ⟨pf, pbf, hoff, hcf⟩ with ⟨pblf, hblf⟩
  rcases polyFn_length_bound ⟨pg, pbg, hofg, hcg⟩ with ⟨pblg, hblg⟩
  let pbTot := ((pbf.add pbg).add ((pblf.add pblf).add pblg)).add (PolyBound.const 4)
  refine ⟨.pairE pf pg, pbTot, ⟨hoff, hofg⟩, fun x => ?_⟩
  rcases hcf x with ⟨sf, hsf⟩
  rcases hcg x with ⟨sg, hsg⟩
  have h1 := pbf.le_add pbg x.length
  have h2 := pblf.le_add pblf x.length
  have h3 := (pblf.add pblf).le_add pblg x.length
  have h4 := (pbf.add pbg).le_add ((pblf.add pblf).add pblg) x.length
  have h5 := ((pbf.add pbg).add ((pblf.add pblf).add pblg)).le_add (PolyBound.const 4) x.length
  simp only [PolyBound.eval_const] at h5
  have hlf := hblf x; have hlg := hblg x
  exact ⟨_, evalProg_binary_of hsf hsg (by dsimp only [pbTot]; simp [binOpCost]; omega)⟩

/-- Precomposing an `InPOracle B` language with a `PolyFn` stays in `InPOracle B`. -/
theorem inPOracle_comp_polyFn {B : Oracle} {L : Lang} {f : Word → Word}
    (hL : InPOracle B L) (hf : PolyFn f) : InPOracle B (fun x => L (f x)) := by
  rcases hL with ⟨pL, pbL, hdecL⟩
  rcases hf with ⟨pf, pbf, hoff, hcf⟩
  rcases polyFn_length_bound ⟨pf, pbf, hoff, hcf⟩ with ⟨pbl, hbl⟩
  let pbTot := (pbf.add (pbL.comp pbl)).add (PolyBound.const 2)
  refine ⟨.letE pf (clampVars 1 pL), pbTot, fun x => ?_⟩
  rcases hcf x with ⟨sf, hsf⟩
  rcases hdecL (f x) with ⟨v, sL, hsL, hvb⟩
  have hfl : pbL.eval (f x).length ≤ (pbL.comp pbl).eval x.length :=
    le_trans (pbL.eval_mono (hbl x)) (pbL.le_comp pbl x.length)
  have h1 := pbf.le_add (pbL.comp pbl) x.length
  have h2 := (pbf.add (pbL.comp pbl)).le_add (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at h2
  have hsfB : evalProg (pbf.eval x.length) pf B [x] = some (f x, sf) := by
    rw [evalProg_oracle_irrel _ pf B emptyOracle [x] hoff]; exact hsf
  have hsL' : evalProg (pbL.eval (f x).length) (clampVars 1 pL) B [f x, x] = some (v, sL) := by
    rw [evalProg_clamp1_cons]; exact hsL
  exact ⟨v, sf + sL + 1, evalProg_letE_of hsfB hsL' (by dsimp only [pbTot]; omega), hvb⟩

/-- Precomposing an `InP` language with a `PolyFn` stays in `InP`. -/
theorem inP_comp_polyFn {L : Lang} {f : Word → Word} (hL : InP L) (hf : PolyFn f) :
    InP (fun x => L (f x)) :=
  (inP_iff_inPOracle_empty _).mpr (inPOracle_comp_polyFn ((inP_iff_inPOracle_empty L).mp hL) hf)

/-- `InPOracle B` is closed under complement. -/
theorem inPOracle_not {B : Oracle} {L : Lang} (hL : InPOracle B L) :
    InPOracle B (compLang L) := by
  rcases hL with ⟨p, pb, hdec⟩
  refine ⟨.notE p, pb.add (PolyBound.const 2), fun x => ?_⟩
  rcases hdec x with ⟨v, s, hs, hvb⟩
  have h1 := pb.le_add (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at h1
  exact ⟨[!wordToBool v], s + 1, evalProg_unary_of hs (by omega), by simp [compLang, hvb]⟩

/-- `InP` is closed under complement. -/
theorem inP_not {L : Lang} (hL : InP L) : InP (compLang L) :=
  (inP_iff_inPOracle_empty _).mpr (inPOracle_not ((inP_iff_inPOracle_empty L).mp hL))

/-- `InPOracle B` is closed under conjunction. -/
theorem inPOracle_and {B : Oracle} {L₁ L₂ : Lang} (h₁ : InPOracle B L₁) (h₂ : InPOracle B L₂) :
    InPOracle B (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨p₁, pb₁, hd₁⟩
  rcases h₂ with ⟨p₂, pb₂, hd₂⟩
  let pbTot := (pb₁.add pb₂).add (PolyBound.const 4)
  refine ⟨.ite p₁ p₂ (.const [false]), pbTot, fun x => ?_⟩
  rcases hd₁ x with ⟨v₁, s₁, hs₁, hvb₁⟩
  rcases hd₂ x with ⟨v₂, s₂, hs₂, hvb₂⟩
  have h1 := pb₁.le_add pb₂ x.length
  have h2 := (pb₁.add pb₂).le_add (PolyBound.const 4) x.length
  simp only [PolyBound.eval_const] at h2
  by_cases hb : wordToBool v₁
  · have hbr : evalProg (pb₂.eval x.length) (if wordToBool v₁ then p₂ else .const [false]) B [x] =
        some (v₂, s₂) := by simp [hb, hs₂]
    exact ⟨v₂, s₁ + s₂ + 1, evalProg_ite_of hs₁ hbr (by dsimp only [pbTot]; omega),
      by simp [← hvb₁, ← hvb₂, hb]⟩
  · have hbf : wordToBool v₁ = false := Bool.eq_false_iff.mpr hb
    have hbr : evalProg 2 (if wordToBool v₁ then p₂ else .const [false]) B [x] =
        some ([false], 2) := by
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact evalProg_const_of (by simp) B [x]
    exact ⟨[false], s₁ + 2 + 1, evalProg_ite_of hs₁ hbr (by dsimp only [pbTot]; omega),
      by simp [← hvb₁, hbf]⟩

/-- `InP` is closed under conjunction. -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) :=
  (inP_iff_inPOracle_empty _).mpr
    (inPOracle_and ((inP_iff_inPOracle_empty L₁).mp h₁) ((inP_iff_inPOracle_empty L₂).mp h₂))

/-- `InPOracle B` is closed under disjunction. -/
theorem inPOracle_or {B : Oracle} {L₁ L₂ : Lang} (h₁ : InPOracle B L₁) (h₂ : InPOracle B L₂) :
    InPOracle B (fun x => L₁ x || L₂ x) := by
  have h := inPOracle_not (inPOracle_and (inPOracle_not h₁) (inPOracle_not h₂))
  have heq : compLang (fun x => compLang L₁ x && compLang L₂ x) = fun x => L₁ x || L₂ x := by
    funext x; simp [compLang]
  rwa [heq] at h

/-- `InP` is closed under disjunction. -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) :=
  (inP_iff_inPOracle_empty _).mpr
    (inPOracle_or ((inP_iff_inPOracle_empty L₁).mp h₁) ((inP_iff_inPOracle_empty L₂).mp h₂))

/-- Every constant boolean language is in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨.const [b], PolyBound.const 4, trivial, fun x =>
    ⟨[b], 2, evalProg_const_of (by simp) emptyOracle [x], by simp⟩⟩

/-- Every oracle `B` is in `InPOracle B`. -/
theorem inPOracle_self (B : Oracle) : InPOracle B B :=
  ⟨.oracleQuery (.var 0), PolyBound.const 4, fun x =>
    ⟨[B x], 2, evalProg_query_of (evalProg_var_of (f := 1) (by omega) 0 B [x]) (by simp), by simp⟩⟩

/-- `InP L` implies `InPOracle B L` for every oracle `B`. -/
theorem inP_subset_inPOracle {L : Lang} (h : InP L) (B : Oracle) : InPOracle B L := by
  rcases h with ⟨p, pb, hof, hdec⟩
  exact ⟨p, pb, fun x => by
    rcases hdec x with ⟨v, s, hs, hvb⟩
    rw [evalProg_oracle_irrel _ p emptyOracle B [x] hof] at hs
    exact ⟨v, s, hs, hvb⟩⟩

/-- `InPOracle B L` implies `InNPOracle B L`. -/
theorem inPOracle_subset_inNPOracle {B : Oracle} {L : Lang} (h : InPOracle B L) :
    InNPOracle B L := by
  rcases inPOracle_comp_polyFn h polyFn_fst with ⟨p, pb, hdec⟩
  refine ⟨fun z => L (fstWord z), p, pb, PolyBound.const 0, hdec, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simpa using hx⟩
  · rintro ⟨w, _, hw⟩; simpa using hw

/-- `InP L` implies `InNP L` and `InCoNP L`. -/
theorem inP_subset_inNP_and_inCoNP {L : Lang} (h : InP L) : InNP L ∧ InCoNP L :=
  ⟨(inNP_iff_inNPOracle_empty L).mpr (inPOracle_subset_inNPOracle ((inP_iff_inPOracle_empty L).mp h)),
   (inCoNP_iff_inCoNPOracle_empty L).mpr
     (inPOracle_subset_inNPOracle ((inP_iff_inPOracle_empty _).mp (inP_not h)))⟩

/-- `InP L` implies `InE L`. -/
theorem inP_subset_inE {L : Lang} (h : InP L) : InE L := by
  rcases h with ⟨p, pb, hof, hdec⟩
  rcases polyBound_le_expBound pb with ⟨eb, heb⟩
  exact ⟨p, eb, hof, fun x => by
    rcases hdec x with ⟨v, s, hs, hvb⟩
    exact ⟨v, s, evalProg_mono (heb x.length) hs, hvb⟩⟩

/-- `InE L` implies `InEEXP L`. -/
theorem inE_subset_inEEXP {L : Lang} (h : InE L) : InEEXP L := by
  rcases h with ⟨p, eb, hof, hdec⟩
  exact ⟨p, ⟨eb.c⟩, hof, fun x => by
    rcases hdec x with ⟨v, s, hs, hvb⟩
    exact ⟨v, s, evalProg_mono (expBound_le_eexpBound eb x.length) hs, hvb⟩⟩

/-- Bit-loop repeating word `w` (`var 2`) `xs.length` times onto `acc` (`var 1`). -/
theorem evalLoop_append_const (xs acc w : Word) (B : Oracle) (env : List Word) :
    ∃ s, s ≤ xs.length * (acc.length + xs.length * w.length + w.length + 6) ∧
      evalLoop (xs.length * (acc.length + xs.length * w.length + w.length + 6)) xs acc
        (.appendE (.var 1) (.var 2)) B (w :: env) =
        some (acc ++ List.flatten (List.replicate xs.length w), s) := by
  induction xs generalizing acc with
  | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
  | cons b bs ih =>
      rcases ih (acc ++ w) with ⟨s₂, hs₂, he₂⟩
      have he₁ : evalProg (acc.length + w.length + 3) (.appendE (.var 1) (.var 2)) B
          ([b] :: acc :: w :: env) = some (acc ++ w, 1 + 1 + (acc.length + w.length) + 1) :=
        evalProg_binary_of (evalProg_var_of (f := 1) (by omega) 1 B _)
          (evalProg_var_of (f := 1) (by omega) 2 B _) (by simp [binOpCost]; omega)
      have hlen : (acc ++ w).length = acc.length + w.length := List.length_append
      have hbound : (acc.length + w.length + 3) +
          bs.length * ((acc ++ w).length + bs.length * w.length + w.length + 6) + 1 ≤
          (bs.length + 1) * (acc.length + (bs.length + 1) * w.length + w.length + 6) := by
        rw [hlen]; nlinarith
      refine ⟨(1 + 1 + (acc.length + w.length) + 1) + s₂ + 1,
        by simp only [List.length_cons]; omega, ?_⟩
      simpa [List.length_cons, List.replicate_succ, List.flatten_cons, List.append_assoc] using
        evalLoop_cons_of he₁ he₂ hbound

/-- Concrete `OracleProg` computing a word of length `(x.length + 1) ^ d` from `x` in `var 0`. -/
def powSuccLenProg : Nat → OracleProg
  | 0 => .const [true]
  | d + 1 =>
      .letE (powSuccLenProg d)
        (.loopBits (.consBit true (.var 1)) (.const []) (.appendE (.var 1) (.var 2)))

/-- `powSuccLenProg d` is `OracleFree`. -/
theorem powSuccLenProg_oracleFree : ∀ d, OracleFree (powSuccLenProg d)
  | 0 => trivial
  | d + 1 => ⟨powSuccLenProg_oracleFree d, trivial, trivial, trivial, trivial⟩

/-- `powSuccLenProg d` builds a word of exact length `(x.length + 1) ^ d` in polynomial time. -/
theorem powSuccLenProg_poly (d : Nat) :
    ∃ pb : PolyBound, ∀ (B : Oracle) (x : Word),
      ∃ v s, evalProg (pb.eval x.length) (powSuccLenProg d) B [x] = some (v, s) ∧
        v.length = (x.length + 1) ^ d := by
  induction d with
  | zero =>
      exact ⟨PolyBound.const 4, fun B x => ⟨[true], 2, evalProg_const_of (by simp) B [x], by simp⟩⟩
  | succ d ih =>
      rcases ih with ⟨pb, hpb⟩
      let pbLoop : PolyBound := ⟨12, 2 * d + 2⟩
      refine ⟨pb.add pbLoop, fun B x => ?_⟩
      rcases hpb B x with ⟨vd, sd, hsd, hvlen⟩
      rcases evalLoop_append_const (true :: x) [] vd B [x] with ⟨sl, hsl, hel⟩
      have hpow_ge : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow2 : (x.length + 1) ^ (2 * d + 2) =
          (x.length + 1) * (x.length + 1) * ((x.length + 1) ^ d * (x.length + 1) ^ d) := by
        calc (x.length + 1) ^ (2 * d + 2) = (x.length + 1) ^ (2 + (d + d)) := by ring_nf
          _ = (x.length + 1) ^ 2 * (x.length + 1) ^ (d + d) := Nat.pow_add _ _ _
          _ = (x.length + 1) * (x.length + 1) * ((x.length + 1) ^ d * (x.length + 1) ^ d) := by
              rw [Nat.pow_two, Nat.pow_add]
      have hsl_bound : (x.length + 1) * (0 + (x.length + 1) * vd.length + vd.length + 6) + 12 ≤
          pbLoop.eval x.length := by
        dsimp only [pbLoop, PolyBound.eval]; rw [hvlen, hpow2]
        have hsq : (x.length + 1) ^ d ≤ (x.length + 1) ^ d * (x.length + 1) ^ d :=
          Nat.le_mul_of_pos_right _ hpow_ge
        have hlin : (x.length + 1) ≤ (x.length + 1) * (x.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hprod : (x.length + 1) * (x.length + 1) * (x.length + 1) ^ d ≤
            (x.length + 1) * (x.length + 1) * ((x.length + 1) ^ d * (x.length + 1) ^ d) :=
          Nat.mul_le_mul_left _ hsq
        nlinarith
      have hadd := pb.le_add pbLoop x.length
      have hxs : evalProg 2 (.consBit true (.var 1)) B [vd, x] = some (true :: x, 2) :=
        evalProg_unary_of (f := 2) (evalProg_var_of (f := 1) (by omega) 1 B [vd, x]) (by omega)
      have hinit : evalProg 1 (.const []) B [vd, x] = some ([], 1) :=
        evalProg_const_of (f := 1) (by simp) B [vd, x]
      have hloop_pos : 12 ≤ pbLoop.eval x.length := by dsimp only [pbLoop, PolyBound.eval]; omega
      have hbody := evalProg_loopBits_of (f := pbLoop.eval x.length - 1) hxs hinit hel (by
        simp only [List.length_cons, List.length_nil] at hsl_bound ⊢; omega)
      exact ⟨_, _, evalProg_letE_of hsd hbody (by omega), by
        simp [hvlen, Nat.pow_succ, Nat.mul_comm]⟩

/-- Concrete `OracleProg` computing a word of exact length `pb.eval x.length` from `x` in `var 0`. -/
def polyPadProg (pb : PolyBound) : OracleProg :=
  .letE (powSuccLenProg pb.d)
    (.appendE
      (.loopBits (.const (List.replicate pb.c true)) (.const []) (.appendE (.var 1) (.var 2)))
      (.const (List.replicate pb.c true)))

/-- `polyPadProg pb` is `OracleFree`. -/
theorem polyPadProg_oracleFree (pb : PolyBound) : OracleFree (polyPadProg pb) :=
  ⟨powSuccLenProg_oracleFree pb.d, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩

/-- `polyPadProg pb` produces a word of exact length `pb.eval x.length` in polynomial time. -/
theorem polyPadProg_poly (pb : PolyBound) :
    ∃ pbTime : PolyBound, ∀ (B : Oracle) (x : Word),
      ∃ v s, evalProg (pbTime.eval x.length) (polyPadProg pb) B [x] = some (v, s) ∧
        v.length = pb.eval x.length := by
  rcases powSuccLenProg_poly pb.d with ⟨pbD, hpbD⟩
  let pbExtra : PolyBound := ⟨(pb.c + 2) * (pb.c + 2) * 8 + 32, pb.d⟩
  refine ⟨pbD.add pbExtra, fun B x => ?_⟩
  rcases hpbD B x with ⟨vd, sd, hsd, hvlen⟩
  rcases evalLoop_append_const (List.replicate pb.c true) [] vd B [x] with ⟨sl, hsl, hel⟩
  have hfl_len : ([] ++ List.flatten (List.replicate (List.replicate pb.c true).length vd)).length =
      pb.c * (x.length + 1) ^ pb.d := by simp [hvlen]
  have hpow_ge : 1 ≤ (x.length + 1) ^ pb.d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hextra : pb.c * (0 + pb.c * vd.length + vd.length + 6) +
      pb.c * (x.length + 1) ^ pb.d + 3 * pb.c + 16 ≤ pbExtra.eval x.length := by
    dsimp only [pbExtra, PolyBound.eval]; rw [hvlen]; nlinarith
  have hadd := pbD.le_add pbExtra x.length
  have hextra_pos : 16 ≤ pbExtra.eval x.length := by dsimp only [pbExtra, PolyBound.eval]; omega
  have hL := evalProg_loopBits_of
    (f := (pb.c + 1) + 1 + pb.c * (0 + pb.c * vd.length + vd.length + 6) + 1)
    (evalProg_const_of (f := pb.c + 1) (by simp) B [vd, x])
    (evalProg_const_of (f := 1) (by simp) B [vd, x]) hel (by simp)
  have hR := evalProg_const_of (f := pb.c + 1) (w := List.replicate pb.c true) (by simp) B [vd, x]
  have hApp := evalProg_binary_of (op := .appendW) (f := pbExtra.eval x.length - 1) hL hR (by
    simp only [binOpCost, List.length_replicate]
    have hl' : ([] ++ (List.replicate pb.c vd).flatten).length = pb.c * (x.length + 1) ^ pb.d := by
      simpa using hfl_len
    rw [hl']; omega)
  exact ⟨_, _, evalProg_letE_of hsd hApp (by omega), by simp [evalBinOp, PolyBound.eval, hvlen]⟩

/-- Concrete `OracleProg` deciding `a.length ≤ b.length` given `a` at `var 0` and `b` at `var 1`. -/
def lenLeCoreProg : OracleProg :=
  .sndE (.loopBits (.var 0) (.pairE (.var 1) (.const [true]))
    (.ite (.isNil (.fstE (.var 1)))
      (.pairE (.const []) (.const [false]))
      (.pairE (.tailW (.fstE (.var 1))) (.sndE (.var 1)))))

private theorem evalLoop_lenLe (xs b : Word) (ok : Bool) (B : Oracle) (env : List Word) :
    ∃ s, s ≤ xs.length * (2 * b.length + 20) ∧
      evalLoop (xs.length * (2 * b.length + 20)) xs (pairWord b [ok])
        (.ite (.isNil (.fstE (.var 1)))
          (.pairE (.const []) (.const [false]))
          (.pairE (.tailW (.fstE (.var 1))) (.sndE (.var 1)))) B env =
        some (pairWord (b.drop xs.length) [ok && decide (xs.length ≤ b.length)], s) := by
  induction xs generalizing b ok with
  | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
  | cons x xs ih =>
      cases b with
      | nil =>
          rcases ih [] false with ⟨s₂, hs₂, he₂⟩
          have hc : evalProg 3 (.isNil (.fstE (.var 1))) B ([x] :: pairWord [] [ok] :: env) =
              some ([true], 3) :=
            evalProg_unary_of (f := 3)
              (evalProg_unary_of (f := 2) (evalProg_var_of (f := 1) (by omega) 1 B _) (by omega))
              (by omega)
          have hbr : evalProg 6 (.pairE (.const []) (.const [false])) B
              ([x] :: pairWord [] [ok] :: env) = some (pairWord [] [false], 5) :=
            evalProg_binary_of (f := 6) (evalProg_const_of (f := 1) (by simp) B _)
              (evalProg_const_of (f := 2) (by simp) B _) (by simp [binOpCost])
          have he₁ := evalProg_ite_of (f := 16)
            (f' := .pairE (.tailW (.fstE (.var 1))) (.sndE (.var 1)))
            hc (by simpa [wordToBool] using hbr) (by omega)
          have hs₁ := (evalProg_steps_le_fuel he₁).2
          refine ⟨(3 + 5 + 1) + s₂ + 1,
            by simp only [List.length_cons, List.length_nil] at hs₂ ⊢; omega, ?_⟩
          simpa using evalLoop_cons_of he₁ he₂ (f := (xs.length + 1) * (2 * 0 + 20))
            (by simp only [List.length_nil]; omega)
      | cons b0 bs =>
          rcases ih bs ok with ⟨s₂, hs₂, he₂⟩
          have hc : evalProg 3 (.isNil (.fstE (.var 1))) B
              ([x] :: pairWord (b0 :: bs) [ok] :: env) = some ([false], 3) := by
            simpa [evalUnaryOp] using
              evalProg_unary_of (f := 3) (op := .isNil)
                (evalProg_unary_of (f := 2) (op := .fstW)
                  (evalProg_var_of (f := 1) (by omega) 1 B ([x] :: pairWord (b0 :: bs) [ok] :: env))
                  (by omega))
                (by omega)
          have htl : evalProg 3 (.tailW (.fstE (.var 1))) B
              ([x] :: pairWord (b0 :: bs) [ok] :: env) = some (bs, 3) := by
            simpa [evalUnaryOp] using
              evalProg_unary_of (f := 3) (op := .tailW)
                (evalProg_unary_of (f := 2) (op := .fstW)
                  (evalProg_var_of (f := 1) (by omega) 1 B ([x] :: pairWord (b0 :: bs) [ok] :: env))
                  (by omega))
                (by omega)
          have hsnd : evalProg 2 (.sndE (.var 1)) B
              ([x] :: pairWord (b0 :: bs) [ok] :: env) = some ([ok], 2) := by
            simpa [evalUnaryOp] using
              evalProg_unary_of (f := 2) (op := .sndW)
                (evalProg_var_of (f := 1) (by omega) 1 B ([x] :: pairWord (b0 :: bs) [ok] :: env))
                (by omega)
          have hbr := evalProg_binary_of (op := .pairW) (f := 2 * bs.length + 7) htl hsnd
            (by simp [binOpCost]; omega)
          have he₁ := evalProg_ite_of (f := 2 * bs.length + 18)
            (t := .pairE (.const []) (.const [false]))
            hc (by simpa [wordToBool, evalBinOp] using hbr) (by omega)
          have hle_b : (2 * bs.length + 18) + xs.length * (2 * bs.length + 20) + 1 ≤
              (xs.length + 1) * (2 * (bs.length + 1) + 20) := by nlinarith
          have hs₁ := (evalProg_steps_le_fuel he₁).2
          refine ⟨(3 + (3 + 2 + binOpCost BinOp.pairW bs [ok] + 1) + 1) + s₂ + 1,
            by simp only [List.length_cons, binOpCost] at hs₁ ⊢; nlinarith,
            ?_⟩
          simpa using evalLoop_cons_of he₁ he₂ hle_b

/-- Checking `|(sndWord z)| ≤ pb.eval |(fstWord z)|` is in `InP`. -/
theorem inP_snd_length_le_polyBound (pb : PolyBound) :
    InP (fun z => decide ((sndWord z).length ≤ pb.eval (fstWord z).length)) := by
  rcases polyPadProg_poly pb with ⟨pbPad, hpad⟩
  let prog : OracleProg :=
    .letE (.letE (.fstE (.var 0)) (clampVars 1 (polyPadProg pb)))
      (.letE (.sndE (.var 1)) lenLeCoreProg)
  have hof : OracleFree prog :=
    ⟨⟨trivial, clampVars_oracleFree 1 _ (polyPadProg_oracleFree pb)⟩,
      ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
  let pbTot : PolyBound := (pbPad.add (pb.mul (PolyBound.linear 4))).add (PolyBound.linear 40)
  refine ⟨prog, pbTot, hof, fun z => ?_⟩
  rcases hpad emptyOracle (fstWord z) with ⟨vpad, spad, hspad, hvpad⟩
  rcases evalLoop_lenLe (sndWord z) vpad true emptyOracle [sndWord z, vpad, z] with ⟨sl, hsl, hel⟩
  have hfst := fstWord_length_le z; have hsnd := sndWord_length_le z
  have hpad_mono := pbPad.eval_mono hfst; have hpb_mono := pb.eval_mono hfst
  have hmul := pb.le_mul (PolyBound.linear 4) z.length
  have ha1 := pbPad.le_add (pb.mul (PolyBound.linear 4)) z.length
  have ha2 := (pbPad.add (pb.mul (PolyBound.linear 4))).le_add (PolyBound.linear 40) z.length
  simp only [PolyBound.eval_linear] at hmul ha2
  have hspad' : evalProg (pbPad.eval (fstWord z).length) (clampVars 1 (polyPadProg pb))
      emptyOracle [fstWord z, z] = some (vpad, spad) := by
    rw [evalProg_clamp1_cons]; exact hspad
  have h1 := evalProg_letE_of (f := pbPad.eval z.length + 3)
    (evalProg_unary_of (f := 2) (op := .fstW) (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z])
      (by omega))
    hspad' (by omega)
  have hpair := evalProg_binary_of (op := .pairW) (f := 2 * vpad.length + 6)
    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle [sndWord z, vpad, z])
    (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle [sndWord z, vpad, z])
    (by simp [binOpCost]; omega)
  have hloop := evalProg_loopBits_of
    (f := 1 + (2 * vpad.length + 6) + (sndWord z).length * (2 * vpad.length + 20) + 1)
    (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [sndWord z, vpad, z]) hpair
    (by simpa [evalBinOp] using hel) (by omega)
  have hcore := evalProg_unary_of (op := .sndW)
    (f := 1 + (2 * vpad.length + 6) + (sndWord z).length * (2 * vpad.length + 20) + 2)
    hloop (by omega)
  have hinner := evalProg_letE_of
    (f := 2 + (1 + (2 * vpad.length + 6) + (sndWord z).length * (2 * vpad.length + 20) + 2) + 1)
    (evalProg_unary_of (f := 2) (op := .sndW)
      (evalProg_var_of (f := 1) (by omega) 1 emptyOracle [vpad, z]) (by omega))
    hcore (by omega)
  have htot : (pbPad.eval z.length + 3) +
      (2 + (1 + (2 * vpad.length + 6) + (sndWord z).length * (2 * vpad.length + 20) + 2) + 1) + 1 ≤
      pbTot.eval z.length := by dsimp only [pbTot]; rw [hvpad]; nlinarith
  exact ⟨_, _, evalProg_letE_of h1 hinner htot, by simp [evalUnaryOp, hvpad]⟩

/-! ## Section 4: Strong Nondeterministic Reducibilities (`≤_m^{SN}`, `≤_{tt}^{SN}`, `≤_T^{SN}`) -/

/-- Deterministic polynomial-time many-one reducibility (`≤_m^p`). -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Deterministic polynomial-time truth-table reducibility (`≤_{tt}^p`). -/
def PolyTruthTableRed (A B : Lang) : Prop :=
  ∃ (qFn : Word → Word) (ePred : Lang),
    PolyFn qFn ∧ InP ePred ∧
    ∀ x : Word, A x = ePred (pairWord x ((decodeWordList (qFn x)).map B))

/-- Deterministic `k`-bounded polynomial-time truth-table reducibility (`≤_{k-tt}^p`). -/
def PolyBttRed (k : Nat) (A B : Lang) : Prop :=
  ∃ (qFn : Word → Word) (ePred : Lang),
    PolyFn qFn ∧ InP ePred ∧
    (∀ x : Word, (decodeWordList (qFn x)).length ≤ k) ∧
    ∀ x : Word, A x = ePred (pairWord x ((decodeWordList (qFn x)).map B))

/-- Deterministic polynomial-time Turing reducibility (`≤_T^p`). -/
def PolyTuringRed (A B : Lang) : Prop :=
  InPOracle B A

/-- Adleman–Manders / Long strong nondeterministic many-one reducibility (`≤_m^{SN}`).
There exist polynomial-time oracle-free predicate `validPred` and transducer `outFn` with
polynomial witness bound `pbWit` (and automatic polynomial output bound from `PolyFn outFn`)
satisfying totality and consistency. -/
def SNManyOneRed (A B : Lang) : Prop :=
  ∃ (validPred : Lang) (outFn : Word → Word) (pbWit : PolyBound),
    InP validPred ∧ PolyFn outFn ∧
    (∀ x : Word, ∃ w : Word, w.length ≤ pbWit.eval x.length ∧ validPred (pairWord x w) = true) ∧
    (∀ x w : Word, w.length ≤ pbWit.eval x.length → validPred (pairWord x w) = true →
      A x = B (outFn (pairWord x w)))

/-- Long strong nondeterministic truth-table reducibility (`≤_{tt}^{SN}`). -/
def SNTruthTableRed (A B : Lang) : Prop :=
  ∃ (validPred : Lang) (qFn : Word → Word) (ePred : Lang) (pb : PolyBound),
    InP validPred ∧ PolyFn qFn ∧ InP ePred ∧
    (∀ x : Word, ∃ w : Word, w.length ≤ pb.eval x.length ∧ validPred (pairWord x w) = true) ∧
    (∀ x w : Word, w.length ≤ pb.eval x.length → validPred (pairWord x w) = true →
      A x = ePred (pairWord (pairWord x w) ((decodeWordList (qFn (pairWord x w))).map B)))

/-- Long `k`-bounded strong nondeterministic truth-table reducibility (`≤_{k-tt}^{SN}`). -/
def SNBttRed (k : Nat) (A B : Lang) : Prop :=
  ∃ (validPred : Lang) (qFn : Word → Word) (ePred : Lang) (pb : PolyBound),
    InP validPred ∧ PolyFn qFn ∧ InP ePred ∧
    (∀ x w : Word, w.length ≤ pb.eval x.length → validPred (pairWord x w) = true →
      (decodeWordList (qFn (pairWord x w))).length ≤ k) ∧
    (∀ x : Word, ∃ w : Word, w.length ≤ pb.eval x.length ∧ validPred (pairWord x w) = true) ∧
    (∀ x w : Word, w.length ≤ pb.eval x.length → validPred (pairWord x w) = true →
      A x = ePred (pairWord (pairWord x w) ((decodeWordList (qFn (pairWord x w))).map B)))

/-- Three-valued output of a strong nondeterministic oracle Turing machine (`{accept, reject, ?}`). -/
inductive SNOutcome : Type where
  -- Definite acceptance.
  | accept
  -- Definite rejection.
  | reject
  -- Indeterminate / invalid nondeterministic branch (`?`).
  | unknown
  deriving DecidableEq, Repr

/-- Canonical decoding of a binary word into `SNOutcome`. -/
def decodeSNOutcome : Word → SNOutcome
  | [] => .unknown
  | true :: _ => .accept
  | false :: _ => .reject

/-- Long strong nondeterministic Turing reducibility (`≤_T^{SN}`):
a concrete clocked polynomial-time 3-valued oracle program `p` with oracle `B` satisfying
totality (at least one non-`unknown` witness) and zero false positives / zero false negatives. -/
def SNTuringRed (A B : Lang) : Prop :=
  ∃ (p : OracleProg) (pbTime pbWit : PolyBound),
    (∀ z : Word, ∃ v s, evalProg (pbTime.eval z.length) p B [z] = some (v, s)) ∧
    (∀ x : Word, ∃ w : Word, w.length ≤ pbWit.eval x.length ∧
      ∃ v s, evalProg (pbTime.eval (pairWord x w).length) p B [pairWord x w] = some (v, s) ∧
        decodeSNOutcome v ≠ .unknown) ∧
    (∀ x w v s, w.length ≤ pbWit.eval x.length →
      evalProg (pbTime.eval (pairWord x w).length) p B [pairWord x w] = some (v, s) →
      (decodeSNOutcome v = .accept → A x = true) ∧
      (decodeSNOutcome v = .reject → A x = false))

private theorem decides_snOutcome_bit (b : Bool) {p : OracleProg} {B : Oracle} {pbTime : PolyBound}
    (htot : ∀ z : Word, ∃ v s, evalProg (pbTime.eval z.length) p B [z] = some (v, s)) :
    ∃ (V : Lang) (p' : OracleProg) (pb' : PolyBound),
      DecidesInPoly p' B pb' V ∧
      ∀ z v s, evalProg (pbTime.eval z.length) p B [z] = some (v, s) →
        (V z = true ↔ decodeSNOutcome v = if b then .accept else .reject) := by
  let p' : OracleProg := .eqWord (.headBit p) (.const [b])
  let pb' : PolyBound := pbTime.add (PolyBound.const 6)
  let V : Lang := fun z =>
    match evalProg (pbTime.eval z.length) p B [z] with
    | some (v, _) => decide (decodeSNOutcome v = if b then .accept else .reject)
    | none => false
  refine ⟨V, p', pb', fun z => ?_, fun z v s hev => ?_⟩
  · rcases htot z with ⟨v, s, hs⟩
    have h1 := pbTime.le_add (PolyBound.const 6) z.length; simp only [PolyBound.eval_const] at h1
    have hhd := evalProg_unary_of (op := .headBit) (f := pbTime.eval z.length + 1) hs (by omega)
    have hct := evalProg_const_of (w := [b]) (f := 2) (by simp) B [z]
    have heq := evalProg_binary_of (op := .eqWord) (f := pb'.eval z.length) hhd hct
      (by simp [binOpCost]; dsimp only [pb']; omega)
    refine ⟨evalBinOp .eqWord (evalUnaryOp .headBit v) [b], _, heq, ?_⟩
    cases v with
    | nil => cases b <;> simp [V, hs, evalUnaryOp, evalBinOp, wordToBool, decodeSNOutcome]
    | cons b' tl =>
        cases b <;> cases b' <;> simp [V, hs, evalUnaryOp, evalBinOp, wordToBool, decodeSNOutcome]
  · simp [V, hev]

/-- **Flagship Theorem 1A (Long 1982, Theorem 3.1):**
For every pair of languages `A, B`, strong nondeterministic Turing reducibility `A ≤_T^{SN} B`
holds if and only if `A ∈ NP^B ∩ co-NP^B`. -/
theorem long82_sn_turing_iff_np_inter_conp_oracle (A B : Lang) :
    SNTuringRed A B ↔ InNPOracle B A ∧ InCoNPOracle B A := by
  constructor
  · rintro ⟨p, pbT, pbW, htot, hne, hsound⟩
    rcases decides_snOutcome_bit true htot with ⟨Vp, pp, pbp, hdecp, hiffp⟩
    rcases decides_snOutcome_bit false htot with ⟨Vn, pn, pbn, hdecn, hiffn⟩
    refine ⟨⟨Vp, pp, pbp, pbW, hdecp, fun x => ?_⟩, ⟨Vn, pn, pbn, pbW, hdecn, fun x => ?_⟩⟩
    · constructor
      · intro hAx
        rcases hne x with ⟨w, hw, v, s, hev, hne_u⟩
        have hsd := hsound x w v s hw hev
        have hacc : decodeSNOutcome v = .accept := by
          cases ho : decodeSNOutcome v with
          | accept => rfl
          | reject => have := hsd.2 ho; rw [hAx] at this; cases this
          | unknown => exact absurd ho hne_u
        exact ⟨w, hw, (hiffp (pairWord x w) v s hev).mpr hacc⟩
      · rintro ⟨w, hw, hv⟩
        rcases htot (pairWord x w) with ⟨v, s, hev⟩
        exact (hsound x w v s hw hev).1 ((hiffp (pairWord x w) v s hev).mp hv)
    · constructor
      · intro hAx
        have hAf : A x = false := by simpa [compLang] using hAx
        rcases hne x with ⟨w, hw, v, s, hev, hne_u⟩
        have hsd := hsound x w v s hw hev
        have hrej : decodeSNOutcome v = .reject := by
          cases ho : decodeSNOutcome v with
          | reject => rfl
          | accept => have := hsd.1 ho; rw [hAf] at this; cases this
          | unknown => exact absurd ho hne_u
        exact ⟨w, hw, (hiffn (pairWord x w) v s hev).mpr hrej⟩
      · rintro ⟨w, hw, hv⟩
        rcases htot (pairWord x w) with ⟨v, s, hev⟩
        have hAf := (hsound x w v s hw hev).2 ((hiffn (pairWord x w) v s hev).mp hv)
        simp [compLang, hAf]
  · rintro ⟨⟨Vp, pp, pbTp, pbWp, hdecp, hiffp⟩, ⟨Vn, pn, pbTn, pbWn, hdecn, hiffn⟩⟩
    have hVpg : InPOracle B (fun z =>
        decide ((sndWord z).length ≤ pbWp.eval (fstWord z).length) && Vp z) :=
      inPOracle_and (inP_subset_inPOracle (inP_snd_length_le_polyBound pbWp) B) ⟨pp, pbTp, hdecp⟩
    have hVng : InPOracle B (fun z =>
        decide ((sndWord z).length ≤ pbWn.eval (fstWord z).length) && Vn z) :=
      inPOracle_and (inP_subset_inPOracle (inP_snd_length_le_polyBound pbWn) B) ⟨pn, pbTn, hdecn⟩
    have htail : PolyFn (fun z => pairWord (fstWord z) (sndWord z).tail) := by
      refine ⟨.pairE (.fstE (.var 0)) (.tailW (.sndE (.var 0))), PolyBound.linear 10,
        ⟨trivial, trivial⟩, fun z => ?_⟩
      have h1 := evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
      have h2 := evalProg_unary_of (op := .tailW) (f := 3)
        (evalProg_unary_of (op := .sndW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)
      have hfst := fstWord_length_le z; have hsnd := sndWord_length_le z
      have htl : (sndWord z).tail.length ≤ (sndWord z).length := by cases sndWord z <;> simp
      exact ⟨_, evalProg_binary_of (op := .pairW) h1 h2 (by simp [binOpCost]; omega)⟩
    rcases inPOracle_comp_polyFn hVpg htail with ⟨qp, pbQp, hdecQp⟩
    rcases inPOracle_comp_polyFn hVng htail with ⟨qn, pbQn, hdecQn⟩
    let prog : OracleProg :=
      .ite (.isNil (.sndE (.var 0))) (.const [])
        (.ite (.headBit (.sndE (.var 0)))
          (.ite qp (.const [true]) (.const []))
          (.ite qn (.const [false]) (.const [])))
    let pbT := (pbQp.add pbQn).add (PolyBound.const 20)
    let pbW := (pbWp.add pbWn).add (PolyBound.const 1)
    have hbrHelper : ∀ (b : Bool) (q : OracleProg) (pbQ : PolyBound) (P : Bool) (z : Word),
        (∃ v s, evalProg (pbQ.eval z.length) q B [z] = some (v, s) ∧ wordToBool v = P) →
        ∃ s, evalProg (pbQ.eval z.length + 4) (.ite q (.const [b]) (.const [])) B [z] =
          some (if P then [b] else [], s) := by
      intro b q pbQ P z ⟨vq, sq, hsq, hvb⟩
      cases hP : P with
      | true =>
          exact ⟨_, evalProg_ite_of (f := pbQ.eval z.length + 4) (f' := .const []) hsq
            (by simpa [hvb, hP] using evalProg_const_of (w := [b]) (f := 2) (by simp) B [z]) (by omega)⟩
      | false =>
          exact ⟨_, evalProg_ite_of (f := pbQ.eval z.length + 4) (t := .const [b]) hsq
            (by simpa [hvb, hP] using evalProg_const_of (w := []) (f := 1) (by simp) B [z]) (by omega)⟩
    have hrun : ∀ z : Word, ∃ v s, evalProg (pbT.eval z.length) prog B [z] = some (v, s) ∧
        v = (match sndWord z with
          | [] => []
          | true :: w =>
              if decide (w.length ≤ pbWp.eval (fstWord z).length) && Vp (pairWord (fstWord z) w)
              then [true] else []
          | false :: w =>
              if decide (w.length ≤ pbWn.eval (fstWord z).length) && Vn (pairWord (fstWord z) w)
              then [false] else []) := by
      intro z
      have ha1 := pbQp.le_add pbQn z.length
      have ha2 := (pbQp.add pbQn).le_add (PolyBound.const 20) z.length
      simp only [PolyBound.eval_const] at ha2
      have hnil := evalProg_unary_of (op := .isNil) (f := 3)
        (evalProg_unary_of (op := .sndW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 0 B [z]) (by omega)) (by omega)
      cases hsz : sndWord z with
      | nil =>
          have hbr := evalProg_const_of (w := []) (f := 1) (by simp) B [z]
          exact ⟨[], _, evalProg_ite_of hnil
            (by simpa [evalUnaryOp, hsz, wordToBool] using hbr) (by dsimp only [pbT]; omega), rfl⟩
      | cons b w =>
          have hhd := evalProg_unary_of (op := .headBit) (f := 3)
            (evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 B [z]) (by omega)) (by omega)
          cases b with
          | true =>
              rcases hbrHelper true qp pbQp _ z (by simpa [hsz] using hdecQp z) with ⟨s1, hinner⟩
              have hmid := evalProg_ite_of (f := pbQp.eval z.length + 9)
                (f' := .ite qn (.const [false]) (.const [])) hhd
                (by simpa [evalUnaryOp, hsz, wordToBool] using hinner) (by omega)
              exact ⟨_, _, evalProg_ite_of hnil
                (by simpa [evalUnaryOp, hsz, wordToBool] using hmid)
                (by dsimp only [pbT]; omega), rfl⟩
          | false =>
              rcases hbrHelper false qn pbQn _ z (by simpa [hsz] using hdecQn z) with ⟨s1, hinner⟩
              have hmid := evalProg_ite_of (f := pbQn.eval z.length + 9)
                (t := .ite qp (.const [true]) (.const [])) hhd
                (by simpa [evalUnaryOp, hsz, wordToBool] using hinner) (by omega)
              exact ⟨_, _, evalProg_ite_of hnil
                (by simpa [evalUnaryOp, hsz, wordToBool] using hmid)
                (by dsimp only [pbT]; omega), rfl⟩
    refine ⟨prog, pbT, pbW, fun z => by rcases hrun z with ⟨v, s, hs, _⟩; exact ⟨v, s, hs⟩,
      fun x => ?_, fun x w v s _ hev => ?_⟩
    · have ha1 := pbWp.le_add pbWn x.length
      have ha2 := (pbWp.add pbWn).le_add (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha2
      cases hAx : A x with
      | true =>
          rcases (hiffp x).mp hAx with ⟨w, hw, hvw⟩
          rcases hrun (pairWord x (true :: w)) with ⟨v, s, hev, hv⟩
          exact ⟨true :: w, by dsimp only [pbW]; simp; omega, v, s, hev,
            by simp [hv, hw, hvw, decodeSNOutcome]⟩
      | false =>
          have hAc : compLang A x = true := by simp [compLang, hAx]
          rcases (hiffn x).mp hAc with ⟨w, hw, hvw⟩
          rcases hrun (pairWord x (false :: w)) with ⟨v, s, hev, hv⟩
          exact ⟨false :: w, by dsimp only [pbW]; simp; omega, v, s, hev,
            by simp [hv, hw, hvw, decodeSNOutcome]⟩
    · rcases hrun (pairWord x w) with ⟨v', s', hev', hv'⟩
      have hv_eq : v = v' := (evalProg_det hev hev').1; subst hv_eq
      cases w with
      | nil => simp [hv', decodeSNOutcome]
      | cons b w' =>
          cases b with
          | true =>
              by_cases hok : w'.length ≤ pbWp.eval x.length ∧ Vp (pairWord x w') = true
              · rw [show v = [true] by simp [hv', hok.1, hok.2]]; simp only [decodeSNOutcome]
                exact ⟨fun _ => (hiffp x).mpr ⟨w', hok.1, hok.2⟩, fun h => by cases h⟩
              · have hf : (decide (w'.length ≤ pbWp.eval x.length) && Vp (pairWord x w')) = false :=
                  Bool.eq_false_iff.mpr fun ht => by simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hok ht
                simp [hv', hf, decodeSNOutcome]
          | false =>
              by_cases hok : w'.length ≤ pbWn.eval x.length ∧ Vn (pairWord x w') = true
              · rw [show v = [false] by simp [hv', hok.1, hok.2]]; simp only [decodeSNOutcome]
                refine ⟨fun h => (by cases h), fun _ => ?_⟩
                have hAc := (hiffn x).mpr ⟨w', hok.1, hok.2⟩; simpa [compLang] using hAc
              · have hf : (decide (w'.length ≤ pbWn.eval x.length) && Vn (pairWord x w')) = false :=
                  Bool.eq_false_iff.mpr fun ht => by simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hok ht
                simp [hv', hf, decodeSNOutcome]

/-- Corollary: `A ≤_T^{SN} ∅` if and only if `A ∈ NP ∩ co-NP`. -/
theorem snTuring_empty_iff_np_inter_conp (A : Lang) :
    SNTuringRed A emptyOracle ↔ InNP A ∧ InCoNP A := by
  rw [long82_sn_turing_iff_np_inter_conp_oracle, ← inNP_iff_inNPOracle_empty,
    ← inCoNP_iff_inCoNPOracle_empty]

/-! ### Part 4B: Inclusion Lattice, `≤_m^{SN}` & `≤_{tt}^{SN}` Transitivity, and Oracle Substitution -/

/-- `encodeWordList` is a monoid homomorphism `(List Word, ++) → (Word, ++)`. -/
theorem encodeWordList_append (l₁ l₂ : List Word) :
    encodeWordList (l₁ ++ l₂) = encodeWordList l₁ ++ encodeWordList l₂ := by
  induction l₁ with
  | nil => simp [encodeWordList]
  | cons w ws ih => simp [encodeWordList, pairWord, ih, List.append_assoc]

/-- Every `SNManyOneRed` transducer automatically satisfies a polynomial output-length bound. -/
theorem snManyOneRed_output_poly {outFn : Word → Word} (ho : PolyFn outFn) (pbWit : PolyBound) :
    ∃ pbOut : PolyBound, ∀ x w : Word, w.length ≤ pbWit.eval x.length →
      (outFn (pairWord x w)).length ≤ pbOut.eval x.length := by
  rcases polyFn_length_bound ho with ⟨pbo, hbo⟩
  let pbIn := pbWit.add (PolyBound.linear 2)
  refine ⟨pbo.comp pbIn, fun x w hw => ?_⟩
  have h1 := pbWit.le_add (PolyBound.linear 2) x.length
  simp only [PolyBound.eval_linear] at h1
  have hle : (pairWord x w).length ≤ pbIn.eval x.length := by
    simp only [pairWord_length]; dsimp only [pbIn]; omega
  exact le_trans (hbo _) (le_trans (pbo.eval_mono hle) (pbo.le_comp pbIn x.length))

/-- Reflexivity of `SNManyOneRed`. -/
theorem snManyOneRed_refl (A : Lang) : SNManyOneRed A A :=
  ⟨fun _ => true, fstWord, PolyBound.const 0, inP_const true, polyFn_fst,
   fun _ => ⟨[], by simp, rfl⟩,
   fun _ _ _ _ => by simp⟩

/-- Unconditional transitivity of `SNManyOneRed` (`≤_m^{SN}`). -/
theorem snManyOneRed_trans {A B C : Lang} (hAB : SNManyOneRed A B) (hBC : SNManyOneRed B C) :
    SNManyOneRed A C := by
  rcases hAB with ⟨v₁, o₁, pb₁, hv₁, ho₁, htot₁, hcon₁⟩
  rcases hBC with ⟨v₂, o₂, pb₂, hv₂, ho₂, htot₂, hcon₂⟩
  rcases snManyOneRed_output_poly ho₁ pb₁ with ⟨pbo₁, hbo₁⟩
  let toXw1 : Word → Word := fun z => pairWord (fstWord z) (fstWord (sndWord z))
  let toYw2 : Word → Word := fun z => pairWord (o₁ (toXw1 z)) (sndWord (sndWord z))
  have hXw1 : PolyFn toXw1 :=
    polyFn_pair polyFn_fst (polyFn_comp polyFn_fst polyFn_snd)
  have hYw2 : PolyFn toYw2 :=
    polyFn_pair (polyFn_comp ho₁ hXw1) (polyFn_comp polyFn_snd polyFn_snd)
  let valid12 : Lang := fun z =>
    decide ((sndWord (toXw1 z)).length ≤ pb₁.eval (fstWord (toXw1 z)).length) &&
    v₁ (toXw1 z) &&
    decide ((sndWord (toYw2 z)).length ≤ pb₂.eval (fstWord (toYw2 z)).length) &&
    v₂ (toYw2 z)
  have hV12 : InP valid12 :=
    inP_and
      (inP_and
        (inP_and (inP_comp_polyFn (inP_snd_length_le_polyBound pb₁) hXw1)
          (inP_comp_polyFn hv₁ hXw1))
        (inP_comp_polyFn (inP_snd_length_le_polyBound pb₂) hYw2))
      (inP_comp_polyFn hv₂ hYw2)
  have hO12 : PolyFn (fun z => o₂ (toYw2 z)) := polyFn_comp ho₂ hYw2
  let pbW := ((pb₁.add pb₁).add (pb₂.comp pbo₁)).add (PolyBound.const 2)
  refine ⟨valid12, fun z => o₂ (toYw2 z), pbW, hV12, hO12, ?_, ?_⟩
  · intro x
    rcases htot₁ x with ⟨w₁, hw₁, hv₁t⟩
    have hy : (o₁ (pairWord x w₁)).length ≤ pbo₁.eval x.length := hbo₁ x w₁ hw₁
    rcases htot₂ (o₁ (pairWord x w₁)) with ⟨w₂, hw₂, hv₂t⟩
    have hw₂' : w₂.length ≤ (pb₂.comp pbo₁).eval x.length :=
      le_trans hw₂ (le_trans (pb₂.eval_mono hy) (pb₂.le_comp pbo₁ x.length))
    have ha1 := pb₁.le_add pb₁ x.length
    have ha2 := (pb₁.add pb₁).le_add (pb₂.comp pbo₁) x.length
    have ha3 := ((pb₁.add pb₁).add (pb₂.comp pbo₁)).le_add (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at ha3
    refine ⟨pairWord w₁ w₂, by simp only [pairWord_length]; dsimp only [pbW]; omega, ?_⟩
    simp [valid12, toXw1, toYw2, hw₁, hv₁t, hw₂, hv₂t]
  · intro x w _ hval
    simp only [valid12, toXw1, toYw2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨hw₁, hv₁t⟩, hw₂⟩, hv₂t⟩
    simpa [toYw2, toXw1] using (hcon₁ x _ hw₁ hv₁t).trans (hcon₂ _ _ hw₂ hv₂t)

/-- `≤_m^p ⊆ ≤_m^{SN}`. -/
theorem polyManyOne_imp_snManyOne {A B : Lang} (h : PolyManyOneRed A B) : SNManyOneRed A B := by
  rcases h with ⟨f, hf, hred⟩
  refine ⟨fun _ => true, fun z => f (fstWord z), PolyBound.const 0, inP_const true,
    polyFn_comp hf polyFn_fst, fun _ => ⟨[], by simp, rfl⟩, fun x _ _ _ => by simpa using hred x⟩

/-- `≤_m^{SN} ⊆ ≤_{1-tt}^{SN}`. -/
theorem snManyOne_imp_snBtt1 {A B : Lang} (h : SNManyOneRed A B) : SNBttRed 1 A B := by
  rcases h with ⟨vp, ofn, pb, hvp, hofn, htot, hcon⟩
  have hq : PolyFn (fun z => encodeWordList [ofn z]) := by
    simpa [encodeWordList] using polyFn_pair hofn (polyFn_const [])
  have he : InP (fun z => wordToBool (sndWord z)) :=
    ⟨.sndE (.var 0), PolyBound.const 4, trivial, fun z =>
      ⟨sndWord z, 2,
        evalProg_unary_of (op := .sndW) (f := 8)
          (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega), rfl⟩⟩
  refine ⟨vp, fun z => encodeWordList [ofn z], fun z => wordToBool (sndWord z), pb,
    hvp, hq, he,
    fun x w _ _ => by rw [decodeWordList_encodeWordList]; simp,
    htot,
    fun x w hw hv => by rw [decodeWordList_encodeWordList]; simp [hcon x w hw hv]⟩

/-- Monotonicity of `SNBttRed` in query bound `k`. -/
theorem snBtt_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {A B : Lang} (h : SNBttRed k₁ A B) :
    SNBttRed k₂ A B := by
  rcases h with ⟨vp, qf, ep, pb, hvp, hqf, hep, hlen, htot, hcon⟩
  exact ⟨vp, qf, ep, pb, hvp, hqf, hep, fun x w hw hv => le_trans (hlen x w hw hv) hle, htot, hcon⟩

/-- `≤_{k-tt}^{SN} ⊆ ≤_{tt}^{SN}`. -/
theorem snBtt_imp_snTruthTable {k : Nat} {A B : Lang} (h : SNBttRed k A B) :
    SNTruthTableRed A B := by
  rcases h with ⟨vp, qf, ep, pb, hvp, hqf, hep, _, htot, hcon⟩
  exact ⟨vp, qf, ep, pb, hvp, hqf, hep, htot, hcon⟩

/-- `≤_{k-tt}^p ⊆ ≤_{k-tt}^{SN}`. -/
theorem polyBtt_imp_snBtt {k : Nat} {A B : Lang} (h : PolyBttRed k A B) : SNBttRed k A B := by
  rcases h with ⟨qf, ep, hqf, hep, hlen, hred⟩
  refine ⟨fun _ => true, fun z => qf (fstWord z), fun z => ep (pairWord (fstWord (fstWord z)) (sndWord z)),
    PolyBound.const 0, inP_const true, polyFn_comp hqf polyFn_fst,
    inP_comp_polyFn hep (polyFn_pair (polyFn_comp polyFn_fst polyFn_fst) polyFn_snd),
    fun x _ _ _ => by simpa using hlen x,
    fun _ => ⟨[], by simp, rfl⟩,
    fun x _ _ _ => by simpa using hred x⟩

/-- `≤_{tt}^p ⊆ ≤_{tt}^{SN}`. -/
theorem polyTruthTable_imp_snTruthTable {A B : Lang} (h : PolyTruthTableRed A B) :
    SNTruthTableRed A B := by
  rcases h with ⟨qf, ep, hqf, hep, hred⟩
  refine ⟨fun _ => true, fun z => qf (fstWord z), fun z => ep (pairWord (fstWord (fstWord z)) (sndWord z)),
    PolyBound.const 0, inP_const true, polyFn_comp hqf polyFn_fst,
    inP_comp_polyFn hep (polyFn_pair (polyFn_comp polyFn_fst polyFn_fst) polyFn_snd),
    fun _ => ⟨[], by simp, rfl⟩,
    fun x _ _ _ => by simpa using hred x⟩

/-- `≤_T^p ⊆ ≤_T^{SN}`. -/
theorem polyTuring_imp_snTuring {A B : Lang} (h : PolyTuringRed A B) : SNTuringRed A B :=
  (long82_sn_turing_iff_np_inter_conp_oracle A B).mpr
    ⟨inPOracle_subset_inNPOracle h, inPOracle_subset_inNPOracle (inPOracle_not h)⟩

/-- Exact `OracleProg` test for whether expression `r` is a valid self-delimiting pair. -/
def isPairProg (r : OracleProg) : OracleProg :=
  .eqWord (.pairE (.fstE r) (.sndE r)) r

/-- `pairWord (fstWord r) (sndWord r) == r` holds iff `unpairWord r ≠ none`. -/
theorem isPair_iff (r : Word) : (pairWord (fstWord r) (sndWord r) == r) = true ↔
    ∃ h t, unpairWord r = some (h, t) := by
  simp only [beq_iff_eq]
  constructor
  · intro heq; refine ⟨fstWord r, sndWord r, ?_⟩
    conv_lhs => rw [← heq]
    exact unpairWord_pairWord _ _
  · rintro ⟨h, t, hu⟩; simp [fstWord, sndWord, hu, (unpairWord_sound hu).symm]

/-- Helper `OracleProg` mapping oracle `B` over an encoded word list in `var 0`, returning
`(decodeWordList xs).map B` in polynomial time. -/
def mapOracleListProg : OracleProg :=
  .sndE (.loopBits (.var 0) (.pairE (.var 0) (.const []))
    (.letE (.fstE (.var 1))
      (.ite (isPairProg (.var 0))
        (.pairE (.sndE (.var 0)) (.appendE (.sndE (.var 2)) (.oracleQuery (.fstE (.var 0)))))
        (.var 2))))

private theorem evalLoop_mapOracleList (xs rem ans : Word) (B : Oracle) (env : List Word) :
    ∃ rem' s, s ≤ xs.length * (6 * rem.length + 2 * ans.length + 2 * xs.length + 40) ∧
      evalLoop (xs.length * (6 * rem.length + 2 * ans.length + 2 * xs.length + 40))
        xs (pairWord rem ans)
        (.letE (.fstE (.var 1))
          (.ite (isPairProg (.var 0))
            (.pairE (.sndE (.var 0)) (.appendE (.sndE (.var 2)) (.oracleQuery (.fstE (.var 0)))))
            (.var 2)))
        B env =
        some (pairWord rem' (ans ++ (decodeWordListAux xs.length rem).map B), s) := by
  induction xs generalizing rem ans with
  | nil => exact ⟨rem, 0, by simp, by simp [evalLoop, decodeWordListAux]⟩
  | cons b bs ih =>
      have hfst : evalProg 2 (.fstE (.var 1)) B ([b] :: pairWord rem ans :: env) = some (rem, 2) := by
        simpa [evalUnaryOp] using
          evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 B ([b] :: pairWord rem ans :: env)) (by omega)
      have hfl := fstWord_length_le rem; have hsl := sndWord_length_le rem
      have hisp := evalProg_binary_of (op := .eqWord) (f := 3 * rem.length + 12)
        (evalProg_binary_of (op := .pairW) (f := 3 * rem.length + 6)
          (evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 0 B (rem :: [b] :: pairWord rem ans :: env)) (by omega))
          (evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 0 B (rem :: [b] :: pairWord rem ans :: env)) (by omega))
          (by simp [binOpCost, evalUnaryOp]; omega))
        (evalProg_var_of (f := 1) (by omega) 0 B (rem :: [b] :: pairWord rem ans :: env))
        (by simp [binOpCost])
      simp only [evalUnaryOp, evalBinOp, List.getD_cons_zero] at hisp
      cases hu : unpairWord rem with
      | none =>
          have hbf : (pairWord (fstWord rem) (sndWord rem) == rem) = false :=
            Bool.eq_false_iff.mpr fun ht => by
              rcases (isPair_iff rem).mp ht with ⟨h, t, hu'⟩; rw [hu] at hu'; cases hu'
          have hbr := evalProg_var_of (f := 1) (by omega) 2 B (rem :: [b] :: pairWord rem ans :: env)
          have hite := evalProg_ite_of (f := 3 * rem.length + 16)
            (t := .pairE (.sndE (.var 0)) (.appendE (.sndE (.var 2)) (.oracleQuery (.fstE (.var 0)))))
            hisp (by simpa [wordToBool, hbf] using hbr) (by omega)
          have hstep := evalProg_letE_of (f := 3 * rem.length + 20) hfst hite (by omega)
          rcases ih rem ans with ⟨rem', s₂, hs₂, he₂⟩
          have hdec : decodeWordListAux bs.length rem = [] := by
            cases bs with | nil => rfl | cons _ _ => simp [decodeWordListAux, hu]
          have hbound : (3 * rem.length + 20) +
              bs.length * (6 * rem.length + 2 * ans.length + 2 * bs.length + 40) + 1 ≤
              (bs.length + 1) * (6 * rem.length + 2 * ans.length + 2 * (bs.length + 1) + 40) := by
            nlinarith
          have hres := evalLoop_cons_of hstep he₂ hbound
          have hs_tot := evalLoop_steps_le_fuel hres
          rw [hdec] at hres
          refine ⟨rem', _, by simp only [List.length_cons]; exact hs_tot, ?_⟩
          simpa [List.length_cons, decodeWordListAux, hu, isPairProg] using hres
      | some ht =>
          rcases ht with ⟨hd, tl⟩
          have hbt : (pairWord (fstWord rem) (sndWord rem) == rem) = true :=
            (isPair_iff rem).mpr ⟨hd, tl, hu⟩
          have htlen : tl.length < rem.length := sndWord_length_lt_of_unpair hu
          have hfst_eq : fstWord rem = hd := by simp [fstWord, hu]
          have hsnd_eq : sndWord rem = tl := by simp [sndWord, hu]
          have hq := evalProg_query_of (f := 3)
            (evalProg_unary_of (op := .fstW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 B (rem :: [b] :: pairWord rem ans :: env)) (by omega))
            (by omega)
          have happ := evalProg_binary_of (op := .appendW) (f := ans.length + 8)
            (evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 2 B (rem :: [b] :: pairWord rem ans :: env)) (by omega))
            hq (by simp [binOpCost, evalUnaryOp]; omega)
          have hpr := evalProg_binary_of (op := .pairW) (f := 2 * tl.length + 2 * ans.length + 14)
            (evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 B (rem :: [b] :: pairWord rem ans :: env)) (by omega))
            happ (by simp [binOpCost, evalUnaryOp, evalBinOp, hsnd_eq]; omega)
          have hite := evalProg_ite_of (f := 5 * rem.length + 2 * ans.length + 30)
            (f' := .var 2) hisp (by simpa [wordToBool, hbt] using hpr) (by omega)
          have hstep := evalProg_letE_of (f := 5 * rem.length + 2 * ans.length + 34) hfst hite (by omega)
          simp only [evalUnaryOp, evalBinOp, sndWord_pairWord, hfst_eq, hsnd_eq] at hstep
          rcases ih tl (ans ++ [B hd]) with ⟨rem', s₂, hs₂, he₂⟩
          have hbound : (5 * rem.length + 2 * ans.length + 34) +
              bs.length * (6 * tl.length + 2 * (ans ++ [B hd]).length + 2 * bs.length + 40) + 1 ≤
              (bs.length + 1) * (6 * rem.length + 2 * ans.length + 2 * (bs.length + 1) + 40) := by
            simp only [List.length_append, List.length_singleton]; nlinarith
          have hres := evalLoop_cons_of hstep he₂ hbound
          have hs_tot := evalLoop_steps_le_fuel hres
          refine ⟨rem', _, by simp only [List.length_cons]; exact hs_tot, ?_⟩
          simpa [List.length_cons, decodeWordListAux, hu, List.append_assoc, isPairProg] using hres

/-- `≤_{tt}^{SN} ⊆ ≤_T^{SN}`: every strong nondeterministic truth-table reduction is simulated by
an `NP^B ∩ co-NP^B` (equivalently `≤_T^{SN}`) machine. -/
theorem snTruthTable_imp_snTuring {A B : Lang} (h : SNTruthTableRed A B) : SNTuringRed A B := by
  rcases h with ⟨vp, qf, ep, pb, hvp, hqf, hep, htot, hcon⟩
  have hmap : ∃ pbM : PolyBound, ∀ x : Word, ∃ s,
      evalProg (pbM.eval x.length) mapOracleListProg B [x] =
        some ((decodeWordList x).map B, s) := by
    refine ⟨⟨60, 2⟩, fun x => ?_⟩
    rcases evalLoop_mapOracleList x x [] B [x] with ⟨rem', sl, hsl, hel⟩
    simp only [List.length_nil] at hsl hel
    have hinit := evalProg_binary_of (op := .pairW) (f := 2 * x.length + 6)
      (evalProg_var_of (f := 1) (by omega) 0 B [x])
      (evalProg_const_of (w := []) (f := 1) (by simp) B [x]) (by simp [binOpCost]; omega)
    have hloop := evalProg_loopBits_of
      (f := 1 + (2 * x.length + 6) + x.length * (6 * x.length + 2 * 0 + 2 * x.length + 40) + 1)
      (evalProg_var_of (f := 1) (by omega) 0 B [x]) hinit
      (by simpa [evalBinOp] using hel) (by simp)
    have hle : 1 + (2 * x.length + 6) + x.length * (6 * x.length + 2 * 0 + 2 * x.length + 40) + 1 + 1 ≤
        (PolyBound.mk 60 2).eval x.length := by
      dsimp only [PolyBound.eval]; nlinarith
    exact ⟨_, by simpa [mapOracleListProg, evalUnaryOp, decodeWordList] using
      evalProg_unary_of (op := .sndW) (f := (PolyBound.mk 60 2).eval x.length) hloop hle⟩
  rcases hmap with ⟨pbM, hpbM⟩
  rcases hqf with ⟨pq, pbq, hofq, hcq⟩
  rcases polyFn_length_bound ⟨pq, pbq, hofq, hcq⟩ with ⟨pbql, hbql⟩
  rcases hep with ⟨pe, pbe, hofe, hdece⟩
  -- Build an `InPOracle B` evaluator for `z ↦ ep (pairWord z ((decodeWordList (qf z)).map B))`
  let evalAns : Lang := fun z => ep (pairWord z ((decodeWordList (qf z)).map B))
  have hEvalAns : InPOracle B evalAns := by
    let pAns : OracleProg :=
      .letE (.pairE (.var 0) (.letE pq (clampVars 1 mapOracleListProg))) (clampVars 1 pe)
    let pbMapIn := pbM.comp pbql
    let pbPair := ((pbq.add pbMapIn).add (PolyBound.linear 4)).add (pbql.add (PolyBound.const 6))
    let pbInLen := pbql.add (PolyBound.linear 3)
    let pbTot := (pbPair.add (pbe.comp pbInLen)).add (PolyBound.const 4)
    refine ⟨pAns, pbTot, fun z => ?_⟩
    rcases hcq z with ⟨sq, hsq⟩
    rcases hpbM (qf z) with ⟨sm, hsm⟩
    have hqlen := hbql z
    have hmlen : ((decodeWordList (qf z)).map B).length ≤ pbql.eval z.length := by
      simp only [List.length_map]
      exact le_trans (decodeWordList_length_le (qf z)) hqlen
    have hsqB : evalProg (pbq.eval z.length) pq B [z] = some (qf z, sq) := by
      rw [evalProg_oracle_irrel _ pq B emptyOracle [z] hofq]; exact hsq
    have hsm' : evalProg (pbM.eval (qf z).length) (clampVars 1 mapOracleListProg) B [qf z, z] =
        some ((decodeWordList (qf z)).map B, sm) := by rw [evalProg_clamp1_cons]; exact hsm
    have hm1 : pbM.eval (qf z).length ≤ pbMapIn.eval z.length :=
      le_trans (pbM.eval_mono hqlen) (pbM.le_comp pbql z.length)
    have hletMap := evalProg_letE_of (f := pbq.eval z.length + pbMapIn.eval z.length + 1)
      hsqB hsm' (by omega)
    have hpr := evalProg_binary_of (op := .pairW) (f := pbPair.eval z.length)
      (evalProg_var_of (f := 1) (by omega) 0 B [z]) hletMap (by
        have h1 := pbq.le_add pbMapIn z.length
        have h2 := (pbq.add pbMapIn).le_add (PolyBound.linear 4) z.length
        have h3 := pbql.le_add (PolyBound.const 6) z.length
        have h4 := ((pbq.add pbMapIn).add (PolyBound.linear 4)).le_add (pbql.add (PolyBound.const 6)) z.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const, binOpCost, List.getD_cons_zero] at h2 h3 h4 ⊢
        dsimp only [pbPair]; omega)
    rcases hdece (pairWord z ((decodeWordList (qf z)).map B)) with ⟨ve, se, hse, hvbe⟩
    have hseB : evalProg (pbe.eval (pairWord z ((decodeWordList (qf z)).map B)).length)
        (clampVars 1 pe) B [pairWord z ((decodeWordList (qf z)).map B), z] = some (ve, se) := by
      rw [evalProg_clamp1_cons, evalProg_oracle_irrel _ pe B emptyOracle _ hofe]; exact hse
    have hin : (pairWord z ((decodeWordList (qf z)).map B)).length ≤ pbInLen.eval z.length := by
      have h1 := pbql.le_add (PolyBound.linear 3) z.length
      simp only [PolyBound.eval_linear, pairWord_length] at h1 ⊢; dsimp only [pbInLen]; omega
    have he1 : pbe.eval (pairWord z ((decodeWordList (qf z)).map B)).length ≤
        (pbe.comp pbInLen).eval z.length :=
      le_trans (pbe.eval_mono hin) (pbe.le_comp pbInLen z.length)
    have ha1 := pbPair.le_add (pbe.comp pbInLen) z.length
    have ha2 := (pbPair.add (pbe.comp pbInLen)).le_add (PolyBound.const 4) z.length
    simp only [PolyBound.eval_const] at ha2
    exact ⟨ve, _, evalProg_letE_of (f := pbTot.eval z.length) hpr
      (by simpa [evalBinOp] using hseB)
      (by dsimp only [pbTot]; simp only [pairWord_length, List.length_map] at he1 ⊢; omega), hvbe⟩
  rw [long82_sn_turing_iff_np_inter_conp_oracle]
  have hPos : InPOracle B (fun z => vp z && evalAns z) :=
    inPOracle_and (inP_subset_inPOracle hvp B) hEvalAns
  have hNeg : InPOracle B (fun z => vp z && compLang evalAns z) :=
    inPOracle_and (inP_subset_inPOracle hvp B) (inPOracle_not hEvalAns)
  rcases hPos with ⟨pPos, pbPos, hdecPos⟩
  rcases hNeg with ⟨pNeg, pbNeg, hdecNeg⟩
  refine ⟨⟨_, pPos, pbPos, pb, hdecPos, fun x => ?_⟩, ⟨_, pNeg, pbNeg, pb, hdecNeg, fun x => ?_⟩⟩
  · constructor
    · intro hAx; rcases htot x with ⟨w, hw, hvw⟩
      refine ⟨w, hw, ?_⟩
      have heq := hcon x w hw hvw
      simp [evalAns, hvw, ← heq, hAx]
    · rintro ⟨w, hw, hv⟩
      simp only [Bool.and_eq_true] at hv
      have heq := hcon x w hw hv.1
      rw [heq]; exact hv.2
  · constructor
    · intro hAc; rcases htot x with ⟨w, hw, hvw⟩
      refine ⟨w, hw, ?_⟩
      have hAf : A x = false := by simpa [compLang] using hAc
      have heq := hcon x w hw hvw
      simp [evalAns, compLang, hvw, ← heq, hAf]
    · rintro ⟨w, hw, hv⟩
      simp only [Bool.and_eq_true, compLang, Bool.not_eq_true'] at hv
      have heq := hcon x w hw hv.1
      dsimp only [evalAns] at hv
      simp [compLang, heq, hv.2]

/-! ### Part 4C: Clocked Simulation, Variable Shifting, Oracle-Table Substitution, & Transitivity -/

/-- Clocked universal-simulation wrapper: runs an `OracleFree` program `p` on `var 0` for at most
`pbClock.eval x.length` steps, returning `true :: v` on completion or `[]` on timeout. -/
def simClockProg (p : OracleProg) (pbClock : PolyBound) : OracleProg :=
  .simProg (.const (natToBits (encodeProg p))) (.var 0) (polyPadProg pbClock)

/-- `simClockProg p pbClock` is always `OracleFree`. -/
theorem simClockProg_oracleFree (p : OracleProg) (pbClock : PolyBound) :
    OracleFree (simClockProg p pbClock) :=
  ⟨trivial, trivial, polyPadProg_oracleFree pbClock⟩

/-- `simClockProg p pbClock` always halts in polynomial time on every input `x` and oracle `B`. -/
theorem simClockProg_poly (p : OracleProg) (pbClock : PolyBound) :
    ∃ pbTot : PolyBound, ∀ (B : Oracle) (x : Word),
      ∃ s, evalProg (pbTot.eval x.length) (simClockProg p pbClock) B [x] =
        some (match evalProg (pbClock.eval x.length) p emptyOracle [x] with
              | none => []
              | some (res, _) => true :: res, s) := by
  rcases polyPadProg_poly pbClock with ⟨pbPad, hpad⟩
  let codeW := natToBits (encodeProg p)
  let pbTot := (pbPad.add pbClock).add (PolyBound.const (codeW.length + 10))
  refine ⟨pbTot, fun B x => ?_⟩
  rcases hpad B x with ⟨vpad, spad, hspad, hvpad⟩
  have h1 := pbPad.le_add pbClock x.length
  have h2 := (pbPad.add pbClock).le_add (PolyBound.const (codeW.length + 10)) x.length
  simp only [PolyBound.eval_const] at h2
  have hc := evalProg_const_of (w := codeW) (f := codeW.length + 1) (by omega) B [x]
  have ha := evalProg_var_of (f := 1) (by omega) 0 B [x]
  have hsim := evalProg_simProg_of (f := pbTot.eval x.length) hc ha hspad
    (by dsimp only [pbTot]; rw [hvpad]; omega)
  simp only [codeW, bitsToNat_natToBits, decodeProg_encodeProg, List.getD_cons_zero, hvpad] at hsim
  cases he : evalProg (pbClock.eval x.length) p emptyOracle [x] with
  | none => exact ⟨_, by simpa [simClockProg, codeW, he] using hsim⟩
  | some pr => exact ⟨_, by simpa [simClockProg, codeW, he] using hsim⟩

/-- Shift all free de Bruijn variables `idx ≥ cut` by `+delta`. -/
def shiftVarsN (delta cut : Nat) : OracleProg → OracleProg
  | .var idx => if idx < cut then .var idx else .var (idx + delta)
  | .const w => .const w
  | .unary op e => .unary op (shiftVarsN delta cut e)
  | .binary op e₁ e₂ => .binary op (shiftVarsN delta cut e₁) (shiftVarsN delta cut e₂)
  | .ite c t f => .ite (shiftVarsN delta cut c) (shiftVarsN delta cut t) (shiftVarsN delta cut f)
  | .letE e b => .letE (shiftVarsN delta cut e) (shiftVarsN delta (cut + 1) b)
  | .loopBits xs i s =>
      .loopBits (shiftVarsN delta cut xs) (shiftVarsN delta cut i) (shiftVarsN delta (cut + 2) s)
  | .oracleQuery q => .oracleQuery (shiftVarsN delta cut q)
  | .simProg c a b =>
      .simProg (shiftVarsN delta cut c) (shiftVarsN delta cut a) (shiftVarsN delta cut b)

/-- `shiftVarsN` preserves `OracleFree`. -/
theorem shiftVarsN_oracleFree (delta cut : Nat) (p : OracleProg) (h : OracleFree p) :
    OracleFree (shiftVarsN delta cut p) := by
  induction p generalizing cut with
  | var _ => unfold shiftVarsN; split <;> trivial
  | const _ => trivial
  | unary _ _ ih => exact ih cut h
  | binary _ _ _ ih₁ ih₂ => exact ⟨ih₁ cut h.1, ih₂ cut h.2⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc cut h.1, iht cut h.2.1, ihf cut h.2.2⟩
  | letE _ _ ihe ihb => exact ⟨ihe cut h.1, ihb (cut + 1) h.2⟩
  | loopBits _ _ _ ihx ihi ihs => exact ⟨ihx cut h.1, ihi cut h.2.1, ihs (cut + 2) h.2.2⟩
  | oracleQuery _ => exact False.elim h
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc cut h.1, iha cut h.2.1, ihb cut h.2.2⟩

/-- `shiftVarsN delta cut p` skips an inserted middle slice `mid` of length `delta` after `env₁` of
length `cut`, with identical output and step count. -/
theorem evalProg_shiftVarsN :
    ∀ (fuel delta cut : Nat) (p : OracleProg) (B : Oracle) (env₁ mid env₂ : List Word),
      env₁.length = cut → mid.length = delta →
      evalProg fuel (shiftVarsN delta cut p) B (env₁ ++ mid ++ env₂) =
        evalProg fuel p B (env₁ ++ env₂) := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ delta cut p B env₁ mid env₂, env₁.length = cut → mid.length = delta →
        evalProg f (shiftVarsN delta cut p) B (env₁ ++ mid ++ env₂) =
          evalProg f p B (env₁ ++ env₂)) ∧
      (∀ f, f ≤ n → ∀ delta cut xs acc step B env₁ mid env₂,
        env₁.length = cut → mid.length = delta →
        evalLoop f xs acc (shiftVarsN delta (cut + 2) step) B (env₁ ++ mid ++ env₂) =
          evalLoop f xs acc step B (env₁ ++ env₂)) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ _ _ _ _ => ?_, fun f hf _ _ xs _ _ _ _ _ _ _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg]
      · have h0 : f = 0 := by omega
        subst h0; cases xs <;> simp [evalLoop]
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ delta cut xs acc step B env₁ mid env₂,
          env₁.length = cut → mid.length = delta →
          evalLoop f xs acc (shiftVarsN delta (cut + 2) step) B (env₁ ++ mid ++ env₂) =
            evalLoop f xs acc step B (env₁ ++ env₂) := by
        intro f hf delta cut xs acc step B env₁ mid env₂ h1 h2
        cases xs with
        | nil => simp [evalLoop]
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop]
            | succ g =>
                simp only [evalLoop]
                have hs := ih.1 g (by omega) delta (cut + 2) step B ([b] :: acc :: env₁) mid env₂
                  (by simp [h1]) h2
                simp only [List.cons_append] at hs; rw [hs]
                cases evalProg g step B ([b] :: acc :: (env₁ ++ env₂)) with
                | none => rfl
                | some p1 =>
                    rcases p1 with ⟨acc', s₁⟩; dsimp only
                    rw [ih.2 (g - s₁) (by omega) delta cut bs acc' step B env₁ mid env₂ h1 h2]
      refine ⟨fun f hf delta cut p B env₁ mid env₂ h1 h2 => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg]
      | succ g =>
          cases p with
          | var idx =>
              unfold shiftVarsN; split
              · rename_i hlt
                simp only [evalProg, List.getD_eq_getElem?_getD, List.append_assoc,
                  List.getElem?_append_left (by omega : idx < env₁.length)]
              · rename_i hge
                have hge' : env₁.length ≤ idx := by omega
                have hge2 : (env₁ ++ mid).length ≤ idx + delta := by simp [h1, h2]; omega
                have hsub : idx + delta - (env₁ ++ mid).length = idx - env₁.length := by
                  simp [h1, h2]; omega
                simp only [evalProg, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right hge2, List.getElem?_append_right hge', hsub]
          | const _ => simp [shiftVarsN, evalProg]
          | unary _ e => simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut e B env₁ mid env₂ h1 h2]
          | binary _ e₁ e₂ =>
              simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut e₁ B env₁ mid env₂ h1 h2]
              cases evalProg g e₁ B (env₁ ++ env₂) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) delta cut e₂ B env₁ mid env₂ h1 h2]
          | ite c t f' =>
              simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut c B env₁ mid env₂ h1 h2]
              cases evalProg g c B (env₁ ++ env₂) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vc, s₁⟩; dsimp only
                  cases wordToBool vc <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · rw [ih.1 (g - s₁) (by omega) delta cut f' B env₁ mid env₂ h1 h2]
                  · rw [ih.1 (g - s₁) (by omega) delta cut t B env₁ mid env₂ h1 h2]
          | letE e body =>
              simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut e B env₁ mid env₂ h1 h2]
              cases evalProg g e B (env₁ ++ env₂) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨ve, s₁⟩; dsimp only
                  have hb := ih.1 (g - s₁) (by omega) delta (cut + 1) body B (ve :: env₁) mid env₂ (by simp [h1]) h2
                  simp only [List.cons_append] at hb; rw [hb]
          | loopBits xs init step =>
              simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut xs B env₁ mid env₂ h1 h2]
              cases evalProg g xs B (env₁ ++ env₂) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vxs, s₁⟩; dsimp only
                  rw [ih.1 (g - s₁) (by omega) delta cut init B env₁ mid env₂ h1 h2]
                  cases evalProg (g - s₁) init B (env₁ ++ env₂) with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨vinit, s₂⟩; dsimp only
                      rw [ih.2 (g - s₁ - s₂) (by omega) delta cut vxs vinit step B env₁ mid env₂ h1 h2]
          | oracleQuery q => simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut q B env₁ mid env₂ h1 h2]
          | simProg c a b =>
              simp only [shiftVarsN, evalProg]; rw [ih.1 g (by omega) delta cut c B env₁ mid env₂ h1 h2]
              cases evalProg g c B (env₁ ++ env₂) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) delta cut a B env₁ mid env₂ h1 h2]
                  cases evalProg (g - s₁) a B (env₁ ++ env₂) with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨_, s₂⟩; dsimp only
                      rw [ih.1 (g - s₁ - s₂) (by omega) delta cut b B env₁ mid env₂ h1 h2]

end PNP.Long82SNReducibilityCore
