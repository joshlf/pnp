/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beigel–Buhrman–Fortnow (1998): Relativized Parity Machines and `GF(2)` Polynomial Core

This module lays the machine-level and algebraic foundations for our formalization of
Richard Beigel, Harry Buhrman, and Lance Fortnow, *"NP might not be as easy as detecting unique
solutions"*, *Proceedings of the Thirtieth Annual ACM Symposium on Theory of Computing (STOC
1998)*, pp. 203–208, `doi:10.1145/276698.276737`.

## Main Components

1. **Binary words, self-delimiting pairing, bit codecs, and resource bounds (Section 1).**
   Binary words (`Word := List Bool`), oracles (`Oracle := Word → Bool`), languages (`Lang`),
   exhaustive fixed-length word lists (`allWords`), finite-index word bijections (`wordToFin`,
   `finToWord`), self-delimiting pairing (`pairWord`, `unpairWord`), binary natural-number codecs
   (`natToBits`, `bitsToNat`), and explicit polynomial and exponential bounds (`PolyBound`,
   `ExpBound`) with closure and domination lemmas.
2. **Concrete syntactic clocked oracle programs (Section 2).** A countable syntactic AST
   `OracleProg` with elementary string operations (`PrimOp`), oracle queries (`query`),
   composition (`seq`), pairing (`pair`), branching (`ite`), bounded loops (`loop`), a universal
   clocked simulator (`sim`), and a query-free trace-replay simulator (`replay`). Semantics
   `runProgGen` is unified over a stateful oracle responder, specializing to both live oracle
   execution (`runProg`) and tape-driven replay (`runProgReplay`). Every execution satisfies
   `steps ≤ fuel`, `queries.length ≤ steps`, and `∀ q ∈ queries, q.length < steps`
   (`runProgGen_bounded`), with fuel monotonicity (`runProg_fuel_mono`), oracle congruence
   (`runProg_oracle_congr`), and composable polynomial-time combinators (`PolyQueryFree`,
   `PolyRuns`).
3. **Relativized complexity classes and structural inclusions (Section 3).** Concrete clocked
   definitions of `InP`, `InNP`, `InUP`, `InParityP` (`⊕P^A`), `InRP`, `InBPP`, `InEXP`,
   `SolvesPromiseUSAT`, and `PolyManyOneRed`. Includes `P^A ⊆ UP^A ⊆ ⊕P^A ⊆ EXP^A`,
   `P^A ⊆ NP^A ⊆ EXP^A`, `RP^A ⊆ BPP^A ⊆ EXP^A`, `P^A = ⊕P^A → P^A = UP^A`,
   `P^A = ⊕P^A → PromiseUSAT^A ∈ P^A`, and the relativized deterministic time hierarchy
   `P^A ⊊ EXP^A` (`relativized_time_hierarchy_P_ne_EXP`). (The Papadimitriou–Zachos closure
   `⊕P^{⊕P^A} = ⊕P^A` is proved in `PNP.BBF98ParityClosureAndChevalleyCore`.)
4. **Decision trees and `GF(2)` multilinear polynomials (Section 4).** Every `fuel`-step run of
   an `OracleProg` compiles to a decision tree `DecTree` of depth at most `fuel` querying only
   strings of length strictly less than `fuel` (`runProg_to_decTree`). Over `M` Boolean variables
   (`Fin M → Bool`), multilinear `GF(2)` polynomials (`GF2Poly M`) support XOR addition, Boolean
   multiplication (`x_j^2 = x_j`), and exact degree bounds; any depth-`d` decision tree whose
   queries have `GF(2)` degree at most `D` has `GF(2)` degree at most `d * D`
   (`decTree_to_gf2Poly`), and summing mod `2` over all `2^m` witnesses preserves that degree
   bound (`parityEval_to_gf2Poly`).

## Scope Notes

- **Machine model.** All complexity classes are defined over the concrete clocked syntactic
  program language `OracleProg`. Equivalence with multi-tape oracle Turing machines is not
  formalized here; all theorems are kernel-checked statements about this clocked model.
- **Query cost.** Every `query` instruction charges `x.length + 1` steps, enforcing
  `q.length < steps ≤ fuel` and `queries.length ≤ steps ≤ fuel` uniformly across all programs
  and oracles.
-/

set_option autoImplicit false

namespace PNP.BBF98

/-! ## Section 1: Binary Words, Pairing, Bit Codecs, and Resource Bounds -/

/-- A binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The constant-`false` empty oracle `∅`. -/
def emptyOracle : Oracle := fun _ => false

/-- The leading bit of a word, defaulting to `false` on the empty word. -/
def headBit : Word → Bool
  | b :: _ => b
  | [] => false

/-- The unary word `1^n` consisting of `n` copies of `true`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- Length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- Tests whether every bit of a word is `true`. -/
def isUnary (w : Word) : Bool := w.all id

/-- Every `unary n` passes `isUnary`. -/
@[simp] theorem isUnary_unary (n : Nat) : isUnary (unary n) = true := by
  induction n with
  | zero => rfl
  | succ n _ => simp [unary, isUnary, List.replicate_succ]

/-- A word passing `isUnary` equals `unary w.length`. -/
theorem eq_unary_of_isUnary {w : Word} (h : isUnary w = true) : w = unary w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [isUnary, List.all_cons, id_eq, Bool.and_eq_true] at h
      rcases h with ⟨rfl, hbs⟩
      have hsub := ih hbs
      rw [unary, List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) hsub

/-- Disjoint oracle join `A ⊕ B`, placing `A` on `false`-prefixed words and `B` on
`true`-prefixed words. -/
def join (A B : Oracle) : Oracle
  | false :: w => A w
  | true :: w => B w
  | [] => false

/-- Prefix-doubling encoder used to build self-delimiting pairs. -/
def doubleEncode : Word → Word
  | [] => [false, false]
  | b :: bs => true :: b :: doubleEncode bs

/-- Length of `doubleEncode u` is `2 * u.length + 2`. -/
@[simp] theorem doubleEncode_length (u : Word) : (doubleEncode u).length = 2 * u.length + 2 := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleEncode, ih]; omega

/-- Decodes a prefix-doubled word followed by an arbitrary suffix. -/
def doubleDecode : Word → Option (Word × Word)
  | false :: false :: rest => some ([], rest)
  | true :: b :: rest =>
      match doubleDecode rest with
      | some (u, tail) => some (b :: u, tail)
      | none => none
  | _ => none

/-- `doubleDecode` recovers `(u, v)` from `doubleEncode u ++ v`. -/
@[simp] theorem doubleDecode_append (u v : Word) :
    doubleDecode (doubleEncode u ++ v) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleEncode, doubleDecode, ih]

/-- Self-delimiting pairing of two binary words. -/
def pairWord (u v : Word) : Word := doubleEncode u ++ v

/-- Length of `pairWord u v` is `2 * u.length + v.length + 2`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp only [pairWord, List.length_append, doubleEncode_length]
  omega

/-- Inverse of `pairWord`, returning `none` on malformed words. -/
def unpairWord (w : Word) : Option (Word × Word) := doubleDecode w

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = some (u, v) :=
  doubleDecode_append u v

/-- `unpairWord w = some (u, v)` implies `w = pairWord u v`. -/
theorem eq_pairWord_of_unpairWord {w u v : Word} (h : unpairWord w = some (u, v)) :
    w = pairWord u v := by
  suffices ∀ n (w u v : Word), w.length ≤ n → doubleDecode w = some (u, v) →
      w = doubleEncode u ++ v by
    exact this w.length w u v le_rfl h
  intro n
  induction n with
  | zero =>
      intro w u v hlen hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hw0; simp [doubleDecode] at hw
  | succ n ih =>
      intro w u v hlen hw
      cases w with
      | nil => simp [doubleDecode] at hw
      | cons a l =>
          cases a with
          | false =>
              cases l with
              | nil => simp [doubleDecode] at hw
              | cons b rest =>
                  cases b with
                  | false =>
                      simp only [doubleDecode, Option.some.injEq, Prod.mk.injEq] at hw
                      rcases hw with ⟨rfl, rfl⟩; rfl
                  | true => simp [doubleDecode] at hw
          | true =>
              cases l with
              | nil => simp [doubleDecode] at hw
              | cons b rest =>
                  simp only [doubleDecode] at hw
                  cases hdec : doubleDecode rest with
                  | none => simp [hdec] at hw
                  | some p =>
                      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hw
                      rcases hw with ⟨rfl, rfl⟩
                      have hsub := ih rest p.1 p.2 (by simp at hlen; omega) hdec
                      simp [doubleEncode, hsub]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at this
  exact this

/-- First component of an unpaired word, defaulting to `[]`. -/
def fstWord (w : Word) : Word :=
  match unpairWord w with | some (u, _) => u | none => []

/-- Second component of an unpaired word, defaulting to `[]`. -/
def sndWord (w : Word) : Word :=
  match unpairWord w with | some (_, v) => v | none => []

/-- `fstWord (pairWord u v) = u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord]

/-- `sndWord (pairWord u v) = v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord]

/-- `(fstWord w).length ≤ w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases h : unpairWord w with
  | none => simp
  | some p => rw [eq_pairWord_of_unpairWord h, pairWord_length]; simp; omega

/-- `(sndWord w).length ≤ w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases h : unpairWord w with
  | none => simp
  | some p => rw [eq_pairWord_of_unpairWord h, pairWord_length]; simp; omega

/-- Least-significant-bit-first encoding of a natural number into binary bits. -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Decodes a least-significant-bit-first binary word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` is a left inverse to `natToBits`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ k =>
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
          rw [natToBits, bitsToNat, ih _ hlt]
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ k =>
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
          have hsub := ih _ hlt
          simp only [natToBits, List.length_cons]
          omega

/-- Binary representation of `2 ^ k` in least-significant-bit-first order. -/
def powTwoBits (k : Nat) : Word := List.replicate k false ++ [true]

/-- `bitsToNat (powTwoBits k) = 2 ^ k`. -/
@[simp] theorem bitsToNat_powTwoBits (k : Nat) : bitsToNat (powTwoBits k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [powTwoBits, List.replicate_succ, List.cons_append, bitsToNat, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add, Nat.pow_succ]
      rw [← powTwoBits, ih, Nat.mul_comm]

/-- Length of `powTwoBits k` is `k + 1`. -/
@[simp] theorem powTwoBits_length (k : Nat) : (powTwoBits k).length = k + 1 := by
  simp [powTwoBits]

/-- Fixed-width `m`-bit least-significant-bit-first encoding of a natural number `n`. -/
def natToFixedWord : Nat → Nat → Word
  | 0, _ => []
  | m + 1, n => (n % 2 == 1) :: natToFixedWord m (n / 2)

/-- Length of `natToFixedWord m n` is always `m`. -/
@[simp] theorem natToFixedWord_length (m n : Nat) : (natToFixedWord m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [natToFixedWord, ih]

/-- `bitsToNat (natToFixedWord m n) = n % 2 ^ m`. -/
theorem bitsToNat_natToFixedWord (m n : Nat) : bitsToNat (natToFixedWord m n) = n % 2 ^ m := by
  induction m generalizing n with
  | zero => simp [natToFixedWord, bitsToNat, Nat.mod_one]
  | succ m ih =>
      simp only [natToFixedWord, bitsToNat, ih, Nat.pow_succ]
      have hdiv : n % (2 ^ m * 2) = n % 2 + 2 * ((n / 2) % 2 ^ m) := by
        rw [Nat.mul_comm, Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0, hdiv]
      · simp [h1, hdiv]

/-- `natToFixedWord w.length (bitsToNat w) = w`. -/
theorem natToFixedWord_bitsToNat {w : Word} : natToFixedWord w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [List.length_cons, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            natToFixedWord]
          have hm : 2 * bitsToNat bs % 2 = 0 := by omega
          have hd : 2 * bitsToNat bs / 2 = bitsToNat bs := by omega
          simp [hm, hd, ih]
      | true =>
          simp only [List.length_cons, bitsToNat, ↓reduceIte, natToFixedWord]
          have hm : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
          have hd : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp [hm, hd, ih]

/-- Upper bound `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_pow_two (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih => cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- Maps an index `j : Fin (2 ^ m)` to its canonical `m`-bit binary word. -/
def finToWord (m : Nat) (j : Fin (2 ^ m)) : Word := natToFixedWord m j.val

/-- Length of `finToWord m j` is `m`. -/
@[simp] theorem finToWord_length (m : Nat) (j : Fin (2 ^ m)) : (finToWord m j).length = m :=
  natToFixedWord_length m j.val

/-- Maps a word `w` of length `m` to its canonical index in `Fin (2 ^ m)`. -/
def wordToFin (m : Nat) (w : Word) (hw : w.length = m) : Fin (2 ^ m) :=
  ⟨bitsToNat w, hw ▸ bitsToNat_lt_pow_two w⟩

/-- `wordToFin` is a left inverse to `finToWord`. -/
@[simp] theorem wordToFin_finToWord (m : Nat) (j : Fin (2 ^ m)) :
    wordToFin m (finToWord m j) (finToWord_length m j) = j := by
  apply Fin.ext
  simp [wordToFin, finToWord, bitsToNat_natToFixedWord, Nat.mod_eq_of_lt j.isLt]

/-- `finToWord` is a right inverse to `wordToFin`. -/
@[simp] theorem finToWord_wordToFin (m : Nat) (w : Word) (hw : w.length = m) :
    finToWord m (wordToFin m w hw) = w := by
  subst hw; exact natToFixedWord_bitsToNat

/-- `finToWord m` is injective. -/
theorem finToWord_injective (m : Nat) : Function.Injective (finToWord m) := by
  intro i j hij
  have := congrArg bitsToNat hij
  simp only [finToWord, bitsToNat_natToFixedWord, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at this
  exact Fin.ext this

/-- Exhaustive duplicate-free list of all binary words of length `m`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | m + 1 => (allWords m).map (false :: ·) ++ (allWords m).map (true :: ·)

/-- `allWords m` has length `2 ^ m`. -/
@[simp] theorem allWords_length (m : Nat) : (allWords m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allWords, ih, Nat.pow_succ]; omega

/-- Membership in `allWords m` is equivalent to having length `m`. -/
@[simp] theorem mem_allWords (m : Nat) (w : Word) : w ∈ allWords m ↔ w.length = m := by
  induction m generalizing w with
  | zero => cases w <;> simp [allWords]
  | succ m ih =>
      cases w with
      | nil => simp [allWords]
      | cons b bs => cases b <;> simp [allWords, ih]

/-- `allWords m` contains no duplicate words. -/
theorem allWords_nodup (m : Nat) : (allWords m).Nodup := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
      rw [allWords, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      cases hxy

/-- Increments a fixed-width binary word modulo `2 ^ w.length`, returning `(carry, nextWord)`. -/
def incFixedWord : Word → Bool × Word
  | [] => (true, [])
  | false :: bs => (false, true :: bs)
  | true :: bs =>
      let (c, bs') := incFixedWord bs
      (c, false :: bs')

/-- `incFixedWord` preserves word length. -/
@[simp] theorem incFixedWord_length (w : Word) : (incFixedWord w).2.length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b with | false => rfl | true => simp [incFixedWord, ih]

/-- Arithmetic specification of `incFixedWord`. -/
theorem incFixedWord_spec (w : Word) :
    bitsToNat (incFixedWord w).2 + (if (incFixedWord w).1 then 2 ^ w.length else 0) =
      bitsToNat w + 1 := by
  induction w with
  | nil => simp [incFixedWord, bitsToNat]
  | cons b bs ih =>
      cases b with
      | false => simp [incFixedWord, bitsToNat]; omega
      | true =>
          simp only [incFixedWord, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.length_cons, Nat.pow_succ]
          by_cases hc : (incFixedWord bs).1 = true
          · simp only [hc, ↓reduceIte] at ih ⊢; omega
          · have hcf : (incFixedWord bs).1 = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih ⊢; omega

/-- Explicit polynomial upper bound: `f n ≤ c * (n + 1) ^ d` for all `n`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ d

/-- Explicit exponential upper bound: `f n ≤ 2 ^ (p n)` for some polynomially bounded `p`. -/
def ExpBound (f : Nat → Nat) : Prop :=
  ∃ p : Nat → Nat, PolyBound p ∧ ∀ n : Nat, f n ≤ 2 ^ (p n)

/-- Canonical monotone polynomial `c * (n + 1) ^ d`. -/
def polyVal (c d n : Nat) : Nat := c * (n + 1) ^ d

/-- Every `polyVal c d` is polynomially bounded. -/
theorem polyBound_polyVal (c d : Nat) : PolyBound (polyVal c d) := ⟨c, d, fun _ => le_rfl⟩

/-- `polyVal c d` is monotone in `n`. -/
theorem polyVal_mono (c d : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyVal c d n₁ ≤ polyVal c d n₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ h) d)

/-- Every constant function is polynomially bounded. -/
theorem polyBound_const (k : Nat) : PolyBound (fun _ => k) := ⟨k, 0, fun n => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) := ⟨1, 1, fun n => by simp⟩

/-- Monotonicity of `PolyBound` under pointwise domination. -/
theorem polyBound_of_le {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  rcases hg with ⟨c, d, hcd⟩; exact ⟨c, d, fun n => le_trans (h n) (hcd n)⟩

/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rcases hf with ⟨c₁, d₁, h₁⟩; rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hp1 := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
  have hp2 := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
  calc f n + g n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by ring

/-- Product of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rcases hf with ⟨c₁, d₁, h₁⟩; rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Composition of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  rcases hf with ⟨c₁, d₁, h₁⟩; rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨c₁ * (c₂ + 1) ^ d₁, d₁ * d₂, fun n => ?_⟩
  have hg1 : g n + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have hpow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have := h₂ n; nlinarith
  calc f (g n) ≤ c₁ * (g n + 1) ^ d₁ := h₁ (g n)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg1 d₁)
    _ = c₁ * (c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d₂ d₁, Nat.mul_assoc]

/-- Every polynomially bounded function is dominated by a monotone `polyVal c d` with `c ≥ 1`. -/
theorem polyBound_exists_mono {f : Nat → Nat} (hf : PolyBound f) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ n : Nat, f n ≤ polyVal c d n := by
  rcases hf with ⟨c, d, h⟩
  refine ⟨c + 1, d, by omega, fun n => ?_⟩
  have := h n; unfold polyVal; have : 0 ≤ (n + 1) ^ d := Nat.zero_le _; nlinarith

/-- Elementary inequality `n ≤ 2 ^ n` for all `n`. -/
theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; have := Nat.one_le_pow n 2 (by omega); omega

/-- Every polynomially bounded function is exponentially bounded. -/
theorem expBound_of_polyBound {f : Nat → Nat} (hf : PolyBound f) : ExpBound f :=
  ⟨f, hf, fun n => le_two_pow (f n)⟩

/-- Monotonicity of `ExpBound` under pointwise domination. -/
theorem expBound_of_le {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : ExpBound g) : ExpBound f := by
  rcases hg with ⟨p, hp, hle⟩; exact ⟨p, hp, fun n => le_trans (h n) (hle n)⟩

/-- Exponential `2 ^ k` strictly dominates `c * (a + k) ^ d` for sufficiently large `k`. -/
theorem exists_two_pow_gt_poly (c a d : Nat) : ∃ k : Nat, c * (a + k) ^ d < 2 ^ k := by
  have hsq : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases h5 : t < 5
        · have ht4 : t = 4 := by omega
          subst ht4; decide
        · have ih' := ih (by omega); rw [Nat.pow_succ]
          have : 2 * t + 1 ≤ t * t := by nlinarith
          nlinarith
  let B := c + a + d + 2
  let t := B + 5
  have htsq : t * t < 2 ^ t := hsq t (by omega)
  have ht : B * (t + 1) < 2 ^ t := by
    have : B * (t + 1) ≤ t * t := by dsimp [B, t]; nlinarith
    omega
  refine ⟨(d + 1) * t, ?_⟩
  have hbase : a + (d + 1) * t < 2 ^ t := by
    have : a + (d + 1) * t ≤ B * (t + 1) := by dsimp [B, t]; nlinarith
    omega
  have hc : c + 1 ≤ 2 ^ t := by
    have : c + 1 ≤ B * (t + 1) := by dsimp [B, t]; nlinarith
    omega
  have hpow_d := Nat.pow_le_pow_left (le_of_lt hbase) d
  have hpos : 0 < (2 ^ t) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
  have h1 : c * (a + (d + 1) * t) ^ d < 2 ^ t * (2 ^ t) ^ d := by
    calc c * (a + (d + 1) * t) ^ d ≤ c * (2 ^ t) ^ d := Nat.mul_le_mul_left c hpow_d
      _ < (c + 1) * (2 ^ t) ^ d := by nlinarith
      _ ≤ 2 ^ t * (2 ^ t) ^ d := Nat.mul_le_mul_right _ hc
  have hrhs : 2 ^ t * (2 ^ t) ^ d = 2 ^ ((d + 1) * t) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  omega

/-! ## Section 2: Concrete Syntactic Clocked Oracle Programs -/

/-- Evaluates a `GF(2)` dot product of two bitstrings (truncated to the shorter length). -/
def gf2Dot : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => Bool.xor (a && b) (gf2Dot as bs)

/-- Fuel-bounded helper for evaluating an affine hash word `H · w = b` over `GF(2)`. -/
def evalAffHashWordAux : Nat → Word → Word → Bool
  | 0, h, _ => h.isEmpty
  | n + 1, h, w =>
      match unpairWord h with
      | some (rowEntry, rest) =>
          match unpairWord rowEntry with
          | some (row, offsetWord) =>
              (gf2Dot row w == headBit offsetWord) && evalAffHashWordAux n rest w
          | none => false
      | none => h.isEmpty

/-- Evaluates `k` linear rows `H` against a vector `w` plus offset `b`, returning `true` iff
every coordinate of `H · w ⊕ b` is `false`. -/
def evalAffHashWord (h w : Word) : Bool := evalAffHashWordAux h.length h w

/-- Elementary polynomial-time string operations available to an `OracleProg`. -/
inductive PrimOp : Type
  | id
  | constWord (w : Word)
  | fst
  | snd
  | head
  | tail
  | cons (b : Bool)
  | notHead
  | andHead
  | orHead
  | xorHead
  | eqPair
  | isUnaryOp
  | lenUnary
  | appendPair
  | mulUnary
  | powTwoBin
  | incFixed
  | takeUnary
  | dropUnary
  | evalAffHash
  | unaryToBin
  | isAllFalse
  | geTwoThirds
  | zerosOfLen
  deriving DecidableEq, Repr, Encodable

/-- Semantics of an elementary primitive operation `op` on input word `x`. -/
def evalPrim : PrimOp → Word → Word
  | .id, x => x
  | .constWord w, _ => w
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .head, x => [headBit x]
  | .tail, x => x.tail
  | .cons b, x => b :: x
  | .notHead, x => [!headBit x]
  | .andHead, x => [headBit (fstWord x) && headBit (sndWord x)]
  | .orHead, x => [headBit (fstWord x) || headBit (sndWord x)]
  | .xorHead, x => [Bool.xor (headBit (fstWord x)) (headBit (sndWord x))]
  | .eqPair, x => [fstWord x == sndWord x]
  | .isUnaryOp, x => [isUnary x]
  | .lenUnary, x => unary x.length
  | .appendPair, x => fstWord x ++ sndWord x
  | .mulUnary, x => unary ((fstWord x).length * (sndWord x).length)
  | .powTwoBin, x => powTwoBits x.length
  | .incFixed, x => let (c, w') := incFixedWord x; pairWord [c] w'
  | .takeUnary, x => (sndWord x).take (fstWord x).length
  | .dropUnary, x => (sndWord x).drop (fstWord x).length
  | .evalAffHash, x => [evalAffHashWord (fstWord x) (sndWord x)]
  | .unaryToBin, x => natToBits x.length
  | .isAllFalse, x => [x.all (fun b => !b)]
  | .geTwoThirds, x => [decide (2 * (sndWord x).length ≤ 3 * (fstWord x).length)]
  | .zerosOfLen, x => List.replicate x.length false

/-- Every `PrimOp` produces an output of polynomially bounded length. -/
theorem evalPrim_length_poly (op : PrimOp) :
    ∃ B : Nat → Nat, PolyBound B ∧ ∀ x : Word, (evalPrim op x).length ≤ B x.length := by
  cases op with
  | constWord w => exact ⟨fun _ => w.length, polyBound_const w.length, fun _ => le_rfl⟩
  | mulUnary =>
      refine ⟨fun n => n * n, polyBound_mul polyBound_id polyBound_id, fun x => ?_⟩
      simp only [evalPrim, unary_length]
      exact Nat.mul_le_mul (fstWord_length_le x) (sndWord_length_le x)
  | incFixed =>
      refine ⟨fun n => n + 5, polyBound_add polyBound_id (polyBound_const 5), fun x => ?_⟩
      simp [evalPrim, pairWord_length]; omega
  | unaryToBin =>
      refine ⟨fun n => n, polyBound_id, fun x => natToBits_length_le x.length⟩
  | id | fst | snd | head | tail | cons _ | notHead | andHead | orHead | xorHead
    | eqPair | isUnaryOp | lenUnary | appendPair | powTwoBin
    | takeUnary | dropUnary | evalAffHash | isAllFalse | geTwoThirds | zerosOfLen =>
      refine ⟨fun n => 2 * n + 6,
        polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) (polyBound_const 6),
        fun x => ?_⟩
      have hf := fstWord_length_le x
      have hs := sndWord_length_le x
      simp [evalPrim]; try omega

/-- Explicit step cost charged for executing `op` on `x`. -/
def primCost (op : PrimOp) (x : Word) : Nat := x.length + (evalPrim op x).length + 1

/-- Concrete syntactic clocked oracle programs. -/
inductive OracleProg : Type
  | prim (op : PrimOp)
  | query
  | seq (p₁ p₂ : OracleProg)
  | pair (p₁ p₂ : OracleProg)
  | ite (pc pt pe : OracleProg)
  | loop (body : OracleProg)
  | sim
  | replay
  deriving DecidableEq, Repr, Encodable

/-- Encodes an `OracleProg` as a natural number. -/
def encodeProg (p : OracleProg) : Nat := Encodable.encode p

/-- Decodes a natural number to an `OracleProg`, defaulting to `prim .id` on invalid codes. -/
def decodeProg (e : Nat) : OracleProg := (Encodable.decode e : Option OracleProg).getD (.prim .id)

/-- `decodeProg` is a left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) : decodeProg (encodeProg p) = p := by
  simp [decodeProg, encodeProg]

/-- Encodes a list of query words into a single binary word using nested `pairWord`. -/
def packWords : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packWords ws)

/-- Fuel-bounded helper unpacking `packWords` into a list of words. -/
def unpackWordsAux : Nat → Word → List Word
  | 0, _ => []
  | n + 1, w =>
      match unpairWord w with
      | some (u, rest) => u :: unpackWordsAux n rest
      | none => []

/-- Unpacking with any fuel `≥ (packWords ws).length` recovers `ws`. -/
theorem unpackWordsAux_packWords (ws : List Word) {n : Nat} (hn : (packWords ws).length ≤ n) :
    unpackWordsAux n (packWords ws) = ws := by
  induction ws generalizing n with
  | nil => cases n <;> simp [packWords, unpackWordsAux, unpairWord, doubleDecode]
  | cons w ws ih =>
      cases n with
      | zero => simp [packWords, pairWord_length] at hn
      | succ n =>
          simp only [packWords, unpackWordsAux, unpairWord_pairWord]
          have hsub : (packWords ws).length ≤ n := by
            simp only [packWords, pairWord_length] at hn; omega
          exact congrArg (w :: ·) (ih hsub)

/-- Decodes a word produced by `packWords` back into a list of words. -/
def unpackWords (w : Word) : List Word := unpackWordsAux w.length w

/-- `unpackWords` is a left inverse to `packWords`. -/
@[simp] theorem unpackWords_packWords (ws : List Word) : unpackWords (packWords ws) = ws :=
  unpackWordsAux_packWords ws le_rfl

/-- Unified execution record parametrized by the oracle-responder state `σ`. -/
structure ExecResult (σ : Type) where
  -- Output word (`some y` on clean completion, `none` on fuel exhaustion or missing tape bit).
  out : Option Word
  -- Exact step count consumed (always at most the fuel budget).
  steps : Nat
  -- Ordered transcript of oracle queries issued during execution.
  queries : List Word
  -- Final oracle-responder state.
  state : σ
  deriving DecidableEq, Repr

/-- Boolean acceptance view of an `ExecResult`: `true` iff `out = some y` with `headBit y = true`. -/
def ExecResult.accepts {σ : Type} (r : ExecResult σ) : Bool :=
  match r.out with
  | some y => headBit y
  | none => false

/-- Tape-driven oracle responder consuming one answer bit per query. -/
def tapeResp : Word → Word → Option (Bool × Word)
  | a :: rest, _ => some (a, rest)
  | [], _ => none

/-- Unified total fuel-bounded execution of an `OracleProg` against an arbitrary stateful oracle
responder `resp`. -/
def runProgGen {σ : Type} (resp : σ → Word → Option (Bool × σ)) (st : σ)
    (fuel : Nat) (p : OracleProg) (x : Word) : ExecResult σ :=
  match fuel with
  | 0 => ⟨none, 0, [], st⟩
  | f' + 1 =>
      match p with
      | .prim op =>
          let c := primCost op x
          if c ≤ f' then ⟨some (evalPrim op x), c, [], st⟩ else ⟨none, 0, [], st⟩
      | .query =>
          let c := x.length + 1
          if c ≤ f' then
            match resp st x with
            | some (b, st') => ⟨some [b], c, [x], st'⟩
            | none => ⟨none, 0, [], st⟩
          else ⟨none, 0, [], st⟩
      | .seq p₁ p₂ =>
          let r₁ := runProgGen resp st f' p₁ x
          match r₁.out with
          | none => r₁
          | some y =>
              let r₂ := runProgGen resp r₁.state (f' - r₁.steps) p₂ y
              ⟨r₂.out, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, r₂.state⟩
      | .pair p₁ p₂ =>
          let r₁ := runProgGen resp st f' p₁ x
          match r₁.out with
          | none => r₁
          | some y₁ =>
              let r₂ := runProgGen resp r₁.state (f' - r₁.steps) p₂ x
              ⟨r₂.out.map (pairWord y₁), r₁.steps + r₂.steps + 1,
                r₁.queries ++ r₂.queries, r₂.state⟩
      | .ite pc pt pe =>
          let rc := runProgGen resp st f' pc x
          match rc.out with
          | none => rc
          | some yc =>
              let rb := runProgGen resp rc.state (f' - rc.steps)
                (if headBit yc then pt else pe) x
              ⟨rb.out, rc.steps + rb.steps + 1, rc.queries ++ rb.queries, rb.state⟩
      | .loop body =>
          let r₁ := runProgGen resp st f' body x
          match r₁.out with
          | none => r₁
          | some y₁ =>
              if headBit (fstWord y₁) then
                ⟨some (sndWord y₁), r₁.steps + 1, r₁.queries, r₁.state⟩
              else
                let r₂ := runProgGen resp r₁.state (f' - r₁.steps) (.loop body) (sndWord y₁)
                ⟨r₂.out, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, r₂.state⟩
      | .sim =>
          let budget := bitsToNat (sndWord (sndWord x))
          if budget ≤ f' then
            let rs := runProgGen resp st budget (decodeProg (fstWord x).length) (fstWord (sndWord x))
            ⟨some (rs.out.getD [false]), rs.steps + 1, rs.queries, rs.state⟩
          else ⟨none, 0, [], st⟩
      | .replay =>
          let budget := bitsToNat (fstWord (sndWord (sndWord x)))
          let subTape := sndWord (sndWord (sndWord x))
          if budget ≤ f' then
            let rr := runProgGen tapeResp subTape budget
              (decodeProg (fstWord x).length) (fstWord (sndWord x))
            ⟨some (pairWord [rr.out.isSome]
              (pairWord [rr.accepts] (pairWord (packWords rr.queries) rr.state))),
              rr.steps + 1, [], st⟩
          else ⟨none, 0, [], st⟩
termination_by fuel
decreasing_by all_goals omega

/-- Live oracle execution of `p` on `x` within `fuel` steps relative to `A`. -/
def runProg (A : Oracle) (fuel : Nat) (p : OracleProg) (x : Word) : ExecResult Unit :=
  runProgGen (fun _ q => some (A q, ())) () fuel p x

/-- Query-free trace-replay execution of `p` on `x` against answer tape `tape`. -/
def runProgReplay (tape : Word) (fuel : Nat) (p : OracleProg) (x : Word) : ExecResult Word :=
  runProgGen tapeResp tape fuel p x

/-- Universal resource bounds for `runProgGen`: for EVERY responder, `steps ≤ fuel`,
`queries.length ≤ steps`, and every queried word satisfies `q.length < steps`. -/
theorem runProgGen_bounded {σ : Type} (resp : σ → Word → Option (Bool × σ)) (st : σ)
    (fuel : Nat) (p : OracleProg) (x : Word) :
    let r := runProgGen resp st fuel p x
    r.steps ≤ fuel ∧ r.queries.length ≤ r.steps ∧ ∀ q ∈ r.queries, q.length < r.steps := by
  suffices h : ∀ (fuel : Nat) {τ : Type} (rfn : τ → Word → Option (Bool × τ)) (s : τ)
      (q : OracleProg) (u : Word),
      let r := runProgGen rfn s fuel q u
      r.steps ≤ fuel ∧ r.queries.length ≤ r.steps ∧ ∀ w ∈ r.queries, w.length < r.steps from
    h fuel resp st p x
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro τ rfn s q u
      cases fuel with
      | zero => simp [runProgGen]
      | succ f' =>
          cases q with
          | prim op =>
              simp only [runProgGen]; split
              · rename_i hc; simp; omega
              · simp
          | query =>
              simp only [runProgGen]; split
              · rename_i hc; cases rfn s u with
                | none => simp
                | some b => simp; omega
              · simp
          | seq p₁ p₂ =>
              simp only [runProgGen]
              have h1 := ih f' (by omega) rfn s p₁ u
              cases ho : (runProgGen rfn s f' p₁ u).out with
              | none => dsimp only; exact ⟨by omega, h1.2.1, h1.2.2⟩
              | some y =>
                  dsimp only
                  have h2 := ih (f' - (runProgGen rfn s f' p₁ u).steps) (by omega)
                    rfn (runProgGen rfn s f' p₁ u).state p₂ y
                  refine ⟨by omega, by simp; omega, fun w hw => ?_⟩
                  rcases List.mem_append.mp hw with hw | hw
                  · have := h1.2.2 w hw; omega
                  · have := h2.2.2 w hw; omega
          | pair p₁ p₂ =>
              simp only [runProgGen]
              have h1 := ih f' (by omega) rfn s p₁ u
              cases ho : (runProgGen rfn s f' p₁ u).out with
              | none => dsimp only; exact ⟨by omega, h1.2.1, h1.2.2⟩
              | some y₁ =>
                  dsimp only
                  have h2 := ih (f' - (runProgGen rfn s f' p₁ u).steps) (by omega)
                    rfn (runProgGen rfn s f' p₁ u).state p₂ u
                  refine ⟨by omega, by simp; omega, fun w hw => ?_⟩
                  rcases List.mem_append.mp hw with hw | hw
                  · have := h1.2.2 w hw; omega
                  · have := h2.2.2 w hw; omega
          | ite pc pt pe =>
              simp only [runProgGen]
              have h1 := ih f' (by omega) rfn s pc u
              cases ho : (runProgGen rfn s f' pc u).out with
              | none => dsimp only; exact ⟨by omega, h1.2.1, h1.2.2⟩
              | some yc =>
                  dsimp only
                  have h2 := ih (f' - (runProgGen rfn s f' pc u).steps) (by omega)
                    rfn (runProgGen rfn s f' pc u).state (if headBit yc then pt else pe) u
                  refine ⟨by omega, by simp; omega, fun w hw => ?_⟩
                  rcases List.mem_append.mp hw with hw | hw
                  · have := h1.2.2 w hw; omega
                  · have := h2.2.2 w hw; omega
          | loop body =>
              simp only [runProgGen]
              have h1 := ih f' (by omega) rfn s body u
              cases ho : (runProgGen rfn s f' body u).out with
              | none => dsimp only; exact ⟨by omega, h1.2.1, h1.2.2⟩
              | some y₁ =>
                  dsimp only; split
                  · dsimp only; exact ⟨by omega, by omega, fun w hw => by have := h1.2.2 w hw; omega⟩
                  · dsimp only
                    have h2 := ih (f' - (runProgGen rfn s f' body u).steps) (by omega)
                      rfn (runProgGen rfn s f' body u).state (.loop body) (sndWord y₁)
                    refine ⟨by omega, by simp; omega, fun w hw => ?_⟩
                    rcases List.mem_append.mp hw with hw | hw
                    · have := h1.2.2 w hw; omega
                    · have := h2.2.2 w hw; omega
          | sim =>
              simp only [runProgGen]; split
              · rename_i hbl; dsimp only
                have h1 := ih (bitsToNat (sndWord (sndWord u))) (by omega) rfn s
                  (decodeProg (fstWord u).length) (fstWord (sndWord u))
                exact ⟨by omega, by omega, fun w hw => by have := h1.2.2 w hw; omega⟩
              · simp
          | replay =>
              simp only [runProgGen]; split
              · rename_i hbl; dsimp only
                have h1 := ih (bitsToNat (fstWord (sndWord (sndWord u)))) (by omega) tapeResp
                  (sndWord (sndWord (sndWord u)))
                  (decodeProg (fstWord u).length) (fstWord (sndWord u))
                exact ⟨by omega, by simp, by simp⟩
              · simp

/-- Fuel monotonicity for `runProg`: once `runProg A f₁ p x` completes (`out = some y`), every
larger fuel `f₂ ≥ f₁` returns the exact same `ExecResult`. -/
theorem runProg_fuel_mono (A : Oracle) {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (p : OracleProg) (x : Word)
    (h : (runProg A f₁ p x).out.isSome = true) :
    runProg A f₂ p x = runProg A f₁ p x := by
  induction f₁ using Nat.strong_induction_on generalizing f₂ p x with
  | h f₁ ih =>
      cases f₁ with
      | zero => simp [runProg, runProgGen] at h
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              have hle' : f₁' ≤ f₂' := by omega
              cases p with
              | prim op | query | sim | replay =>
                  simp only [runProg, runProgGen] at h ⊢
                  split at h
                  · rename_i hc; simp only [hc, ↓reduceIte]; split
                    · rfl
                    · omega
                  · simp at h
              | seq p₁ p₂ =>
                  simp only [runProg, runProgGen] at h ⊢
                  cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).out with
                  | none => simp [ho₁] at h
                  | some y =>
                      have h1 : runProg A f₂' p₁ x = runProg A f₁' p₁ x :=
                        ih f₁' (by omega) hle' p₁ x (by simp [runProg, ho₁])
                      simp only [runProg] at h1
                      rw [h1, ho₁]; simp only
                      simp only [ho₁] at h
                      have h2 : runProg A (f₂' - (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).steps) p₂ y =
                          runProg A (f₁' - (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).steps) p₂ y :=
                        ih (f₁' - _) (by omega) (by omega) p₂ y h
                      simp only [runProg] at h2
                      rw [h2]
              | pair p₁ p₂ =>
                  simp only [runProg, runProgGen] at h ⊢
                  cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).out with
                  | none => simp [ho₁] at h
                  | some y₁ =>
                      have h1 : runProg A f₂' p₁ x = runProg A f₁' p₁ x :=
                        ih f₁' (by omega) hle' p₁ x (by simp [runProg, ho₁])
                      simp only [runProg] at h1
                      rw [h1, ho₁]; simp only
                      simp only [ho₁, Option.isSome_map] at h
                      have h2 : runProg A (f₂' - (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).steps) p₂ x =
                          runProg A (f₁' - (runProgGen (fun _ q => some (A q, ())) () f₁' p₁ x).steps) p₂ x :=
                        ih (f₁' - _) (by omega) (by omega) p₂ x h
                      simp only [runProg] at h2
                      rw [h2]
              | ite pc pt pe =>
                  simp only [runProg, runProgGen] at h ⊢
                  cases hoc : (runProgGen (fun _ q => some (A q, ())) () f₁' pc x).out with
                  | none => simp [hoc] at h
                  | some yc =>
                      have h1 : runProg A f₂' pc x = runProg A f₁' pc x :=
                        ih f₁' (by omega) hle' pc x (by simp [runProg, hoc])
                      simp only [runProg] at h1
                      rw [h1, hoc]; simp only
                      simp only [hoc] at h
                      have h2 : runProg A (f₂' - (runProgGen (fun _ q => some (A q, ())) () f₁' pc x).steps)
                          (if headBit yc then pt else pe) x =
                          runProg A (f₁' - (runProgGen (fun _ q => some (A q, ())) () f₁' pc x).steps)
                          (if headBit yc then pt else pe) x :=
                        ih (f₁' - _) (by omega) (by omega) _ x h
                      simp only [runProg] at h2
                      rw [h2]
              | loop body =>
                  simp only [runProg, runProgGen] at h ⊢
                  cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f₁' body x).out with
                  | none => simp [ho₁] at h
                  | some y₁ =>
                      have h1 : runProg A f₂' body x = runProg A f₁' body x :=
                        ih f₁' (by omega) hle' body x (by simp [runProg, ho₁])
                      simp only [runProg] at h1
                      rw [h1, ho₁]; simp only
                      simp only [ho₁] at h
                      split at h
                      · rename_i hf; simp [hf]
                      · rename_i hf
                        simp only [hf, Bool.false_eq_true, ↓reduceIte]
                        have h2 : runProg A (f₂' - (runProgGen (fun _ q => some (A q, ())) () f₁' body x).steps)
                            (.loop body) (sndWord y₁) =
                            runProg A (f₁' - (runProgGen (fun _ q => some (A q, ())) () f₁' body x).steps)
                            (.loop body) (sndWord y₁) :=
                          ih (f₁' - _) (by omega) (by omega) (.loop body) (sndWord y₁) h
                        simp only [runProg] at h2
                        rw [h2]

/-- Oracle congruence along the recorded query transcript of `runProg`. -/
theorem runProg_oracle_congr {A B : Oracle} (fuel : Nat) (p : OracleProg) (x : Word)
    (hagree : ∀ q ∈ (runProg A fuel p x).queries, A q = B q) :
    runProg B fuel p x = runProg A fuel p x := by
  induction fuel using Nat.strong_induction_on generalizing p x with
  | h fuel ih =>
      cases fuel with
      | zero => simp [runProg, runProgGen]
      | succ f' =>
          cases p with
          | prim op | replay => simp [runProg, runProgGen]
          | query =>
              simp only [runProg, runProgGen] at hagree ⊢; split
              · rename_i hc; simp only [hc, ↓reduceIte] at hagree
                simp [hagree x (by simp)]
              · rfl
          | seq p₁ p₂ =>
              simp only [runProg, runProgGen] at hagree ⊢
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out with
              | none =>
                  have h1 : runProg B f' p₁ x = runProg A f' p₁ x :=
                    ih f' (by omega) p₁ x (by simpa [runProg, ho₁] using hagree)
                  simp only [runProg] at h1; rw [h1, ho₁]
              | some y =>
                  simp only [ho₁] at hagree
                  have h1 : runProg B f' p₁ x = runProg A f' p₁ x :=
                    ih f' (by omega) p₁ x (fun q hq => hagree q (List.mem_append_left _ hq))
                  have h2 : runProg B (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ y =
                      runProg A (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ y :=
                    ih (f' - _) (by omega) p₂ y (fun q hq => hagree q (List.mem_append_right _ hq))
                  simp only [runProg] at h1 h2; rw [h1, ho₁]; simp only; rw [h2]
          | pair p₁ p₂ =>
              simp only [runProg, runProgGen] at hagree ⊢
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out with
              | none =>
                  have h1 : runProg B f' p₁ x = runProg A f' p₁ x :=
                    ih f' (by omega) p₁ x (by simpa [runProg, ho₁] using hagree)
                  simp only [runProg] at h1; rw [h1, ho₁]
              | some y₁ =>
                  simp only [ho₁] at hagree
                  have h1 : runProg B f' p₁ x = runProg A f' p₁ x :=
                    ih f' (by omega) p₁ x (fun q hq => hagree q (List.mem_append_left _ hq))
                  have h2 : runProg B (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ x =
                      runProg A (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ x :=
                    ih (f' - _) (by omega) p₂ x (fun q hq => hagree q (List.mem_append_right _ hq))
                  simp only [runProg] at h1 h2; rw [h1, ho₁]; simp only; rw [h2]
          | ite pc pt pe =>
              simp only [runProg, runProgGen] at hagree ⊢
              cases hoc : (runProgGen (fun _ q => some (A q, ())) () f' pc x).out with
              | none =>
                  have h1 : runProg B f' pc x = runProg A f' pc x :=
                    ih f' (by omega) pc x (by simpa [runProg, hoc] using hagree)
                  simp only [runProg] at h1; rw [h1, hoc]
              | some yc =>
                  simp only [hoc] at hagree
                  have h1 : runProg B f' pc x = runProg A f' pc x :=
                    ih f' (by omega) pc x (fun q hq => hagree q (List.mem_append_left _ hq))
                  have h2 : runProg B (f' - (runProgGen (fun _ q => some (A q, ())) () f' pc x).steps)
                      (if headBit yc then pt else pe) x =
                      runProg A (f' - (runProgGen (fun _ q => some (A q, ())) () f' pc x).steps)
                      (if headBit yc then pt else pe) x :=
                    ih (f' - _) (by omega) _ x (fun q hq => hagree q (List.mem_append_right _ hq))
                  simp only [runProg] at h1 h2; rw [h1, hoc]; simp only; rw [h2]
          | loop body =>
              simp only [runProg, runProgGen] at hagree ⊢
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' body x).out with
              | none =>
                  have h1 : runProg B f' body x = runProg A f' body x :=
                    ih f' (by omega) body x (by simpa [runProg, ho₁] using hagree)
                  simp only [runProg] at h1; rw [h1, ho₁]
              | some y₁ =>
                  simp only [ho₁] at hagree
                  by_cases hf : headBit (fstWord y₁) = true
                  · simp only [hf, ↓reduceIte] at hagree ⊢
                    have h1 : runProg B f' body x = runProg A f' body x :=
                      ih f' (by omega) body x (by simpa [runProg] using hagree)
                    simp only [runProg] at h1; rw [h1, ho₁]; simp [hf]
                  · have hff : headBit (fstWord y₁) = false := Bool.eq_false_iff.mpr hf
                    simp only [hff, Bool.false_eq_true, ↓reduceIte] at hagree ⊢
                    have h1 : runProg B f' body x = runProg A f' body x :=
                      ih f' (by omega) body x (fun q hq => hagree q (List.mem_append_left _ hq))
                    have h2 : runProg B (f' - (runProgGen (fun _ q => some (A q, ())) () f' body x).steps)
                        (.loop body) (sndWord y₁) =
                        runProg A (f' - (runProgGen (fun _ q => some (A q, ())) () f' body x).steps)
                        (.loop body) (sndWord y₁) :=
                      ih (f' - _) (by omega) (.loop body) _ (fun q hq => hagree q (List.mem_append_right _ hq))
                    simp only [runProg] at h1 h2; rw [h1, ho₁]; simp [hff, h2]
          | sim =>
              simp only [runProg, runProgGen] at hagree ⊢; split
              · rename_i hbl; simp only [hbl, ↓reduceIte] at hagree
                have h1 : runProg B (bitsToNat (sndWord (sndWord x)))
                    (decodeProg (fstWord x).length) (fstWord (sndWord x)) =
                    runProg A (bitsToNat (sndWord (sndWord x)))
                    (decodeProg (fstWord x).length) (fstWord (sndWord x)) :=
                  ih _ (by omega) _ _ (by simpa [runProg] using hagree)
                simp only [runProg] at h1; rw [h1]
              · rfl

/-- Oracle congruence by query-length horizon: agreement on all words of length `< fuel` yields
identical `runProg` results. -/
theorem runProg_congr_lt {A B : Oracle} (fuel : Nat) (p : OracleProg) (x : Word)
    (hagree : ∀ q : Word, q.length < fuel → A q = B q) :
    runProg A fuel p x = runProg B fuel p x := by
  have hb := runProgGen_bounded (fun _ q => some (A q, ())) () fuel p x
  exact (runProg_oracle_congr fuel p x (fun q hq => hagree q (lt_of_lt_of_le (hb.2.2 q hq) hb.1))).symm

/-! ### Composable Polynomial-Time Program Combinators -/

/-- Program outputting a constant word `w` without oracle queries. -/
def constProg (w : Word) : OracleProg := .prim (.constWord w)

/-- Runs `prim op` cleanly whenever `fuel ≥ primCost op x + 1`. -/
theorem runProg_prim (A : Oracle) (op : PrimOp) (x : Word) (fuel : Nat)
    (h : primCost op x + 1 ≤ fuel) :
    runProg A fuel (.prim op) x = ⟨some (evalPrim op x), primCost op x, [], ()⟩ := by
  cases fuel with
  | zero => omega
  | succ f' => simp [runProg, runProgGen, show primCost op x ≤ f' by omega]

/-- Runs `query` cleanly whenever `fuel ≥ x.length + 2`. -/
theorem runProg_query (A : Oracle) (x : Word) (fuel : Nat) (h : x.length + 2 ≤ fuel) :
    runProg A fuel .query x = ⟨some [A x], x.length + 1, [x], ()⟩ := by
  cases fuel with
  | zero => omega
  | succ f' => simp [runProg, runProgGen, show x.length + 1 ≤ f' by omega]

/-- Runs `seq p₁ p₂` cleanly from completed executions of `p₁` and `p₂`. -/
theorem runProg_seq {A : Oracle} {f₁ f₂ fuel : Nat} {p₁ p₂ : OracleProg} {x y z : Word}
    {s₁ s₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : runProg A f₁ p₁ x = ⟨some y, s₁, qs₁, ()⟩)
    (h₂ : runProg A f₂ p₂ y = ⟨some z, s₂, qs₂, ()⟩)
    (hf : max f₁ (s₁ + f₂) + 1 ≤ fuel) :
    runProg A fuel (.seq p₁ p₂) x = ⟨some z, s₁ + s₂ + 1, qs₁ ++ qs₂, ()⟩ := by
  cases fuel with
  | zero => omega
  | succ f' =>
      have h1' := runProg_fuel_mono A (show f₁ ≤ f' by omega) p₁ x (by simp [h₁])
      rw [h₁] at h1'
      have h2' := runProg_fuel_mono A (show f₂ ≤ f' - s₁ by omega) p₂ y (by simp [h₂])
      rw [h₂] at h2'
      simp only [runProg, runProgGen] at h1' h2' ⊢
      rw [h1']; simp only; rw [h2']

/-- Runs `pair p₁ p₂` cleanly from completed executions of `p₁` and `p₂`. -/
theorem runProg_pair {A : Oracle} {f₁ f₂ fuel : Nat} {p₁ p₂ : OracleProg} {x y₁ y₂ : Word}
    {s₁ s₂ : Nat} {qs₁ qs₂ : List Word}
    (h₁ : runProg A f₁ p₁ x = ⟨some y₁, s₁, qs₁, ()⟩)
    (h₂ : runProg A f₂ p₂ x = ⟨some y₂, s₂, qs₂, ()⟩)
    (hf : max f₁ (s₁ + f₂) + 1 ≤ fuel) :
    runProg A fuel (.pair p₁ p₂) x = ⟨some (pairWord y₁ y₂), s₁ + s₂ + 1, qs₁ ++ qs₂, ()⟩ := by
  cases fuel with
  | zero => omega
  | succ f' =>
      have h1' := runProg_fuel_mono A (show f₁ ≤ f' by omega) p₁ x (by simp [h₁])
      rw [h₁] at h1'
      have h2' := runProg_fuel_mono A (show f₂ ≤ f' - s₁ by omega) p₂ x (by simp [h₂])
      rw [h₂] at h2'
      simp only [runProg, runProgGen] at h1' h2' ⊢
      rw [h1']; simp only; rw [h2']; rfl

/-- Runs `ite pc pt pe` cleanly from completed executions of `pc` and the taken branch. -/
theorem runProg_ite {A : Oracle} {fc fb fuel : Nat} {pc pt pe : OracleProg} {x yc z : Word}
    {sc sb : Nat} {qsc qsb : List Word}
    (hc : runProg A fc pc x = ⟨some yc, sc, qsc, ()⟩)
    (hb : runProg A fb (if headBit yc then pt else pe) x = ⟨some z, sb, qsb, ()⟩)
    (hf : max fc (sc + fb) + 1 ≤ fuel) :
    runProg A fuel (.ite pc pt pe) x = ⟨some z, sc + sb + 1, qsc ++ qsb, ()⟩ := by
  cases fuel with
  | zero => omega
  | succ f' =>
      have hc' := runProg_fuel_mono A (show fc ≤ f' by omega) pc x (by simp [hc])
      rw [hc] at hc'
      have hb' := runProg_fuel_mono A (show fb ≤ f' - sc by omega) (if headBit yc then pt else pe) x
        (by simp [hb])
      rw [hb] at hb'
      simp only [runProg, runProgGen] at hc' hb' ⊢
      rw [hc']; simp only; rw [hb']

/-- Query-free polynomial-time computation of a word transducer `f` by `p`. -/
def PolyQueryFree (p : OracleProg) (f : Word → Word) : Prop :=
  ∃ (T B : Nat → Nat), PolyBound T ∧ PolyBound B ∧
    (∀ x : Word, (f x).length ≤ B x.length) ∧
    (∀ (A : Oracle) (x : Word), ∃ s ≤ T x.length, runProg A (T x.length) p x = ⟨some (f x), s, [], ()⟩)

/-- Oracle-relative polynomial-time computation of a word transducer `f` by `p` under `A`. -/
def PolyRuns (A : Oracle) (p : OracleProg) (f : Word → Word) : Prop :=
  ∃ (T B : Nat → Nat), PolyBound T ∧ PolyBound B ∧
    (∀ x : Word, (f x).length ≤ B x.length) ∧
    (∀ x : Word, ∃ s qs, s ≤ T x.length ∧ runProg A (T x.length) p x = ⟨some (f x), s, qs, ()⟩)

/-- Every `PrimOp` computes `evalPrim op` in query-free polynomial time. -/
theorem polyQueryFree_prim (op : PrimOp) : PolyQueryFree (.prim op) (evalPrim op) := by
  obtain ⟨B, hBp, hB⟩ := evalPrim_length_poly op
  refine ⟨fun n => n + B n + 2, B,
    polyBound_add (polyBound_add polyBound_id hBp) (polyBound_const 2), hBp, hB, fun A x => ?_⟩
  have hc : primCost op x + 1 ≤ x.length + B x.length + 2 := by
    have := hB x; unfold primCost; omega
  exact ⟨primCost op x, by dsimp only; omega, runProg_prim A op x _ hc⟩

/-- Composition closure of `PolyQueryFree`. -/
theorem polyQueryFree_seq {p₁ p₂ : OracleProg} {f₁ f₂ : Word → Word}
    (h₁ : PolyQueryFree p₁ f₁) (h₂ : PolyQueryFree p₂ f₂) :
    PolyQueryFree (.seq p₁ p₂) (fun x => f₂ (f₁ x)) := by
  rcases h₁ with ⟨T₁, B₁, hT₁, hB₁, hl₁, hr₁⟩
  rcases h₂ with ⟨T₂, B₂, hT₂, hB₂, hl₂, hr₂⟩
  obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hT₂
  obtain ⟨cB, dB, _, hcB⟩ := polyBound_exists_mono hB₂
  let T : Nat → Nat := fun n => 2 * T₁ n + polyVal cT dT (B₁ n) + 2
  let B : Nat → Nat := fun n => polyVal cB dB (B₁ n)
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hT₁)
      (polyBound_comp (polyBound_polyVal cT dT) hB₁)) (polyBound_const 2),
    polyBound_comp (polyBound_polyVal cB dB) hB₁,
    fun x => le_trans (hl₂ (f₁ x)) (le_trans (hcB _) (polyVal_mono cB dB (hl₁ x))),
    fun A x => ?_⟩
  obtain ⟨s₁, hs₁, he₁⟩ := hr₁ A x
  obtain ⟨s₂, hs₂, he₂⟩ := hr₂ A (f₁ x)
  have hle₂ : T₂ (f₁ x).length ≤ polyVal cT dT (B₁ x.length) :=
    le_trans (hcT _) (polyVal_mono cT dT (hl₁ x))
  have he₂' : runProg A (polyVal cT dT (B₁ x.length)) p₂ (f₁ x) = ⟨some (f₂ (f₁ x)), s₂, [], ()⟩ := by
    rw [runProg_fuel_mono A hle₂ p₂ (f₁ x) (by simp [he₂]), he₂]
  have hseq := runProg_seq he₁ he₂' (fuel := T x.length) (by simp only [T]; omega)
  have hsb := (runProgGen_bounded (fun _ q => some (A q, ())) () (T x.length) (.seq p₁ p₂) x).1
  rw [show runProgGen (fun _ q => some (A q, ())) () (T x.length) (.seq p₁ p₂) x =
      runProg A (T x.length) (.seq p₁ p₂) x from rfl, hseq] at hsb
  exact ⟨s₁ + s₂ + 1, hsb, by simpa using hseq⟩

/-- Pairing closure of `PolyQueryFree`. -/
theorem polyQueryFree_pair {p₁ p₂ : OracleProg} {f₁ f₂ : Word → Word}
    (h₁ : PolyQueryFree p₁ f₁) (h₂ : PolyQueryFree p₂ f₂) :
    PolyQueryFree (.pair p₁ p₂) (fun x => pairWord (f₁ x) (f₂ x)) := by
  rcases h₁ with ⟨T₁, B₁, hT₁, hB₁, hl₁, hr₁⟩
  rcases h₂ with ⟨T₂, B₂, hT₂, hB₂, hl₂, hr₂⟩
  let T : Nat → Nat := fun n => 2 * T₁ n + T₂ n + 2
  let B : Nat → Nat := fun n => 2 * B₁ n + B₂ n + 2
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hT₁) hT₂) (polyBound_const 2),
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hB₁) hB₂) (polyBound_const 2),
    fun x => by simp only [pairWord_length, B]; have := hl₁ x; have := hl₂ x; omega,
    fun A x => ?_⟩
  obtain ⟨s₁, hs₁, he₁⟩ := hr₁ A x
  obtain ⟨s₂, hs₂, he₂⟩ := hr₂ A x
  have hp := runProg_pair he₁ he₂ (fuel := T x.length) (by simp only [T]; omega)
  exact ⟨s₁ + s₂ + 1, by simp only [T]; omega, by simpa using hp⟩

/-- Conditional closure of `PolyQueryFree`. -/
theorem polyQueryFree_ite {pc pt pe : OracleProg} {fc ft fe : Word → Word}
    (hc : PolyQueryFree pc fc) (ht : PolyQueryFree pt ft) (he : PolyQueryFree pe fe) :
    PolyQueryFree (.ite pc pt pe) (fun x => if headBit (fc x) then ft x else fe x) := by
  rcases hc with ⟨Tc, _, hTc, _, _, hrc⟩
  rcases ht with ⟨Tt, Bt, hTt, hBt, hlt, hrt⟩
  rcases he with ⟨Te, Be, hTe, hBe, hle, hre⟩
  let T : Nat → Nat := fun n => 2 * Tc n + Tt n + Te n + 2
  let B : Nat → Nat := fun n => Bt n + Be n
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hTc) hTt) hTe)
      (polyBound_const 2),
    polyBound_add hBt hBe,
    fun x => by dsimp only [B]; split <;> [exact le_trans (hlt x) (Nat.le_add_right _ _);
      exact le_trans (hle x) (Nat.le_add_left _ _)],
    fun A x => ?_⟩
  obtain ⟨sc, hsc, hec⟩ := hrc A x
  by_cases hb : headBit (fc x) = true
  · obtain ⟨st, hst, het⟩ := hrt A x
    have hi := runProg_ite (pt := pt) (pe := pe) hec (by simpa [hb] using het)
      (fuel := T x.length) (by simp only [T]; omega)
    exact ⟨sc + st + 1, by simp only [T]; omega, by simpa [hb] using hi⟩
  · have hbf : headBit (fc x) = false := Bool.eq_false_iff.mpr hb
    obtain ⟨se, hse, hee⟩ := hre A x
    have hi := runProg_ite (pt := pt) (pe := pe) hec (by simpa [hbf] using hee)
      (fuel := T x.length) (by simp only [T]; omega)
    exact ⟨sc + se + 1, by simp only [T]; omega, by simpa [hbf] using hi⟩

/-- Every `PolyQueryFree` program is `PolyRuns A` for every oracle `A`. -/
theorem polyQueryFree_to_polyRuns (A : Oracle) {p : OracleProg} {f : Word → Word}
    (h : PolyQueryFree p f) : PolyRuns A p f := by
  rcases h with ⟨T, B, hT, hB, hl, hr⟩
  exact ⟨T, B, hT, hB, hl, fun x => let ⟨s, hs, he⟩ := hr A x; ⟨s, [], hs, he⟩⟩

/-- `query` satisfies `PolyRuns A .query (fun x => [A x])`. -/
theorem polyRuns_query (A : Oracle) : PolyRuns A .query (fun x => [A x]) :=
  ⟨fun n => n + 2, fun _ => 1, polyBound_add polyBound_id (polyBound_const 2), polyBound_const 1,
    fun _ => le_rfl, fun x => ⟨x.length + 1, [x], by dsimp only; omega, runProg_query A x _ le_rfl⟩⟩

/-- Composition closure of `PolyRuns A`. -/
theorem polyRuns_seq {A : Oracle} {p₁ p₂ : OracleProg} {f₁ f₂ : Word → Word}
    (h₁ : PolyRuns A p₁ f₁) (h₂ : PolyRuns A p₂ f₂) :
    PolyRuns A (.seq p₁ p₂) (fun x => f₂ (f₁ x)) := by
  rcases h₁ with ⟨T₁, B₁, hT₁, hB₁, hl₁, hr₁⟩
  rcases h₂ with ⟨T₂, B₂, hT₂, hB₂, hl₂, hr₂⟩
  obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hT₂
  obtain ⟨cB, dB, _, hcB⟩ := polyBound_exists_mono hB₂
  let T : Nat → Nat := fun n => 2 * T₁ n + polyVal cT dT (B₁ n) + 2
  let B : Nat → Nat := fun n => polyVal cB dB (B₁ n)
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hT₁)
      (polyBound_comp (polyBound_polyVal cT dT) hB₁)) (polyBound_const 2),
    polyBound_comp (polyBound_polyVal cB dB) hB₁,
    fun x => le_trans (hl₂ (f₁ x)) (le_trans (hcB _) (polyVal_mono cB dB (hl₁ x))),
    fun x => ?_⟩
  obtain ⟨s₁, qs₁, hs₁, he₁⟩ := hr₁ x
  obtain ⟨s₂, qs₂, hs₂, he₂⟩ := hr₂ (f₁ x)
  have hle₂ : T₂ (f₁ x).length ≤ polyVal cT dT (B₁ x.length) :=
    le_trans (hcT _) (polyVal_mono cT dT (hl₁ x))
  have he₂' : runProg A (polyVal cT dT (B₁ x.length)) p₂ (f₁ x) = ⟨some (f₂ (f₁ x)), s₂, qs₂, ()⟩ := by
    rw [runProg_fuel_mono A hle₂ p₂ (f₁ x) (by simp [he₂]), he₂]
  have hseq := runProg_seq he₁ he₂' (fuel := T x.length) (by simp only [T]; omega)
  exact ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simp only [T]; omega, hseq⟩

/-- Pairing closure of `PolyRuns A`. -/
theorem polyRuns_pair {A : Oracle} {p₁ p₂ : OracleProg} {f₁ f₂ : Word → Word}
    (h₁ : PolyRuns A p₁ f₁) (h₂ : PolyRuns A p₂ f₂) :
    PolyRuns A (.pair p₁ p₂) (fun x => pairWord (f₁ x) (f₂ x)) := by
  rcases h₁ with ⟨T₁, B₁, hT₁, hB₁, hl₁, hr₁⟩
  rcases h₂ with ⟨T₂, B₂, hT₂, hB₂, hl₂, hr₂⟩
  let T : Nat → Nat := fun n => 2 * T₁ n + T₂ n + 2
  let B : Nat → Nat := fun n => 2 * B₁ n + B₂ n + 2
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hT₁) hT₂) (polyBound_const 2),
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hB₁) hB₂) (polyBound_const 2),
    fun x => by simp only [pairWord_length, B]; have := hl₁ x; have := hl₂ x; omega,
    fun x => ?_⟩
  obtain ⟨s₁, qs₁, hs₁, he₁⟩ := hr₁ x
  obtain ⟨s₂, qs₂, hs₂, he₂⟩ := hr₂ x
  exact ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simp only [T]; omega,
    runProg_pair he₁ he₂ (fuel := T x.length) (by simp only [T]; omega)⟩

/-- Conditional closure of `PolyRuns A`. -/
theorem polyRuns_ite {A : Oracle} {pc pt pe : OracleProg} {fc ft fe : Word → Word}
    (hc : PolyRuns A pc fc) (ht : PolyRuns A pt ft) (he : PolyRuns A pe fe) :
    PolyRuns A (.ite pc pt pe) (fun x => if headBit (fc x) then ft x else fe x) := by
  rcases hc with ⟨Tc, _, hTc, _, _, hrc⟩
  rcases ht with ⟨Tt, Bt, hTt, hBt, hlt, hrt⟩
  rcases he with ⟨Te, Be, hTe, hBe, hle, hre⟩
  let T : Nat → Nat := fun n => 2 * Tc n + Tt n + Te n + 2
  let B : Nat → Nat := fun n => Bt n + Be n
  refine ⟨T, B,
    polyBound_add (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hTc) hTt) hTe)
      (polyBound_const 2),
    polyBound_add hBt hBe,
    fun x => by dsimp only [B]; split <;> [exact le_trans (hlt x) (Nat.le_add_right _ _);
      exact le_trans (hle x) (Nat.le_add_left _ _)],
    fun x => ?_⟩
  obtain ⟨sc, qsc, hsc, hec⟩ := hrc x
  by_cases hb : headBit (fc x) = true
  · obtain ⟨st, qst, hst, het⟩ := hrt x
    have hi := runProg_ite (pt := pt) (pe := pe) hec (by simpa [hb] using het)
      (fuel := T x.length) (by simp only [T]; omega)
    exact ⟨sc + st + 1, qsc ++ qst, by simp only [T]; omega, by simpa [hb] using hi⟩
  · have hbf : headBit (fc x) = false := Bool.eq_false_iff.mpr hb
    obtain ⟨se, qse, hse, hee⟩ := hre x
    have hi := runProg_ite (pt := pt) (pe := pe) hec (by simpa [hbf] using hee)
      (fuel := T x.length) (by simp only [T]; omega)
    exact ⟨sc + se + 1, qsc ++ qse, by simp only [T]; omega, by simpa [hbf] using hi⟩

/-- Program computing `unary ((x.length + 1) ^ d)` without oracle queries. -/
def powUnaryProg : Nat → OracleProg
  | 0 => constProg (unary 1)
  | d + 1 =>
      .seq (.pair (.seq (.prim .lenUnary) (.prim (.cons true))) (powUnaryProg d)) (.prim .mulUnary)

/-- Program computing `unary (polyVal c d x.length)` without oracle queries. -/
def polyUnaryProg (c d : Nat) : OracleProg :=
  .seq (.pair (constProg (unary c)) (powUnaryProg d)) (.prim .mulUnary)

/-- Query-free polynomial-time correctness of `powUnaryProg d`. -/
theorem polyQueryFree_powUnaryProg (d : Nat) :
    PolyQueryFree (powUnaryProg d) (fun x => unary ((x.length + 1) ^ d)) := by
  induction d with
  | zero =>
      have h0 : (fun x : Word => unary ((x.length + 1) ^ 0)) = evalPrim (.constWord (unary 1)) := by
        funext x; simp [evalPrim]
      rw [powUnaryProg, constProg, h0]
      exact polyQueryFree_prim (.constWord (unary 1))
  | succ d ih =>
      have h1 : PolyQueryFree (.seq (.prim .lenUnary) (.prim (.cons true)))
          (fun x => unary (x.length + 1)) := by
        simpa [evalPrim, unary, List.replicate_succ] using
          polyQueryFree_seq (polyQueryFree_prim .lenUnary) (polyQueryFree_prim (.cons true))
      have h2 := polyQueryFree_seq (polyQueryFree_pair h1 ih) (polyQueryFree_prim .mulUnary)
      simpa [powUnaryProg, evalPrim, unary_length, Nat.pow_succ, Nat.mul_comm] using h2

/-- Query-free polynomial-time correctness of `polyUnaryProg c d`. -/
theorem polyQueryFree_polyUnaryProg (c d : Nat) :
    PolyQueryFree (polyUnaryProg c d) (fun x => unary (polyVal c d x.length)) := by
  have h1 := polyQueryFree_pair (polyQueryFree_prim (.constWord (unary c)))
    (polyQueryFree_powUnaryProg d)
  have h2 := polyQueryFree_seq h1 (polyQueryFree_prim .mulUnary)
  simpa [polyUnaryProg, constProg, evalPrim, unary_length, polyVal] using h2

/-! ## Section 3: Relativized Complexity Classes and Structural Inclusions -/

/-- A program `p` decides language `L` relative to `A` within time budget `T`. -/
def DecidesIn (A : Oracle) (p : OracleProg) (T : Nat → Nat) (L : Lang) : Prop :=
  ∀ x : Word, ∃ y s qs, runProg A (T x.length) p x = ⟨some y, s, qs, ()⟩ ∧ headBit y = L x

/-- Relativized deterministic polynomial time `P^A`. -/
def InP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T : Nat → Nat), PolyBound T ∧ DecidesIn A p T L

/-- Extracting `InP A L` from `PolyRuns A p f`. -/
theorem inP_of_polyRuns {A : Oracle} {p : OracleProg} {f : Word → Word} {L : Lang}
    (h : PolyRuns A p f) (hL : ∀ x, headBit (f x) = L x) : InP A L := by
  rcases h with ⟨T, _, hT, _, _, hr⟩
  exact ⟨p, T, hT, fun x => let ⟨s, qs, _, he⟩ := hr x; ⟨f x, s, qs, he, hL x⟩⟩

/-- Relativized deterministic exponential time `EXP^A = DTIME^A(2^{poly(n)})`. -/
def InEXP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T : Nat → Nat), ExpBound T ∧ DecidesIn A p T L

/-- Counts the number of `m`-bit witnesses `w ∈ allWords m` accepted by `p` on `pairWord x w`
within fuel `t` relative to `A`. -/
def acceptWitnessCount (A : Oracle) (p : OracleProg) (x : Word) (m t : Nat) : Nat :=
  ((allWords m).filter (fun w => (runProg A t p (pairWord x w)).accepts)).length

/-- Parity (`mod 2`) of the number of accepting `m`-bit witnesses for `p` on `x` within fuel `t`. -/
def parityEval (A : Oracle) (p : OracleProg) (x : Word) (m t : Nat) : Bool :=
  (acceptWitnessCount A p x m t % 2) == 1

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (cw dw : Nat) (T : Nat → Nat), PolyBound T ∧
    (∀ x w, w.length = polyVal cw dw x.length →
      (runProg A (T x.length) p (pairWord x w)).out.isSome = true) ∧
    ∀ x : Word, L x = true ↔ 0 < acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)

/-- Relativized unambiguous nondeterministic polynomial time `UP^A`. -/
def InUP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (cw dw : Nat) (T : Nat → Nat), PolyBound T ∧
    (∀ x w, w.length = polyVal cw dw x.length →
      (runProg A (T x.length) p (pairWord x w)).out.isSome = true) ∧
    (∀ x : Word, acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length) ≤ 1) ∧
    ∀ x : Word, L x = true ↔ acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length) = 1

/-- Relativized parity polynomial time `⊕P^A`. -/
def InParityP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (cw dw : Nat) (T : Nat → Nat), PolyBound T ∧
    (∀ x w, w.length = polyVal cw dw x.length →
      (runProg A (T x.length) p (pairWord x w)).out.isSome = true) ∧
    ∀ x : Word, L x = parityEval A p x (polyVal cw dw x.length) (T x.length)

/-- Relativized one-sided-error randomized polynomial time `RP^A`. -/
def InRP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (cr dr : Nat) (T : Nat → Nat), PolyBound T ∧
    (∀ x ρ, ρ.length = polyVal cr dr x.length →
      (runProg A (T x.length) p (pairWord x ρ)).out.isSome = true) ∧
    (∀ x : Word, L x = false →
      acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) = 0) ∧
    (∀ x : Word, L x = true →
      2 ^ (polyVal cr dr x.length) ≤
        2 * acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length))

/-- Relativized two-sided-error bounded-error probabilistic polynomial time `BPP^A`. -/
def InBPP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (cr dr : Nat) (T : Nat → Nat), PolyBound T ∧
    (∀ x ρ, ρ.length = polyVal cr dr x.length →
      (runProg A (T x.length) p (pairWord x ρ)).out.isSome = true) ∧
    (∀ x : Word, L x = false →
      3 * acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) ≤
        2 ^ (polyVal cr dr x.length)) ∧
    (∀ x : Word, L x = true →
      2 * 2 ^ (polyVal cr dr x.length) ≤
        3 * acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length))

/-- Unique-witness YES promise set for `PromiseUSAT^A`. -/
def IsUniqueWitness (A : Oracle) (z : Word) : Prop :=
  ∃ (e : Nat) (x : Word) (m t : Nat),
    z = pairWord (unary e) (pairWord x (pairWord (unary m) (unary t))) ∧
    acceptWitnessCount A (decodeProg e) x m t = 1

/-- Zero-witness NO promise set for `PromiseUSAT^A`. -/
def PromiseUSATNo (A : Oracle) (z : Word) : Prop :=
  ∃ (e : Nat) (x : Word) (m t : Nat),
    z = pairWord (unary e) (pairWord x (pairWord (unary m) (unary t))) ∧
    acceptWitnessCount A (decodeProg e) x m t = 0

/-- A language `D` solves `PromiseUSAT^A` iff `D z = true` on unique-witness instances and
`D z = false` on zero-witness instances. -/
def SolvesPromiseUSAT (A : Oracle) (D : Lang) : Prop :=
  (∀ z, IsUniqueWitness A z → D z = true) ∧ (∀ z, PromiseUSATNo A z → D z = false)

/-- Query-free polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Lang) : Prop :=
  ∃ (f : Word → Word) (p : OracleProg), PolyQueryFree p f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Witness count at length `0` is `1` iff `p` accepts `pairWord x []`. -/
theorem acceptWitnessCount_zero (A : Oracle) (p : OracleProg) (x : Word) (t : Nat) :
    acceptWitnessCount A p x 0 t = if (runProg A t p (pairWord x [])).accepts then 1 else 0 := by
  cases h : (runProg A t p (pairWord x [])).accepts <;> simp [acceptWitnessCount, allWords, h]

/-- Witness count is bounded by `2 ^ m`. -/
theorem acceptWitnessCount_le_two_pow (A : Oracle) (p : OracleProg) (x : Word) (m t : Nat) :
    acceptWitnessCount A p x m t ≤ 2 ^ m := by
  unfold acceptWitnessCount
  calc ((allWords m).filter _).length ≤ (allWords m).length := List.length_filter_le _ _
    _ = 2 ^ m := allWords_length m

/-- Filtered counts over `allWords n` when the trailing `n - m` bits are forced to `false`. -/
theorem count_prefix_pad_false {n m : Nat} (hmn : m ≤ n) (P : Word → Bool) :
    ((allWords n).filter (fun w => (w.drop m).all (fun b => !b) && P (w.take m))).length =
      ((allWords m).filter P).length := by
  have hgen : ∀ a b : Nat, ∀ R : Word → Bool,
      ((allWords (a + b)).filter
        (fun w => (w.drop a).all (fun c => !c) && R (w.take a))).length =
        ((allWords a).filter R).length := by
    intro a
    induction a with
    | zero =>
        intro b R
        simp only [Nat.zero_add, List.drop_zero, List.take_zero]
        induction b with
        | zero => cases hR : R [] <;> simp [allWords, List.filter, hR]
        | succ b ihb =>
            change ((allWords b).map (false :: ·) ++ (allWords b).map (true :: ·)
              |>.filter (fun w => w.all (fun c => !c) && R [])).length = ((allWords 0).filter R).length
            rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
              List.length_map, List.length_map]
            have h1 : ((allWords b).filter (fun x => (List.all (true :: x) (fun c => !c) && R []))).length = 0 := by
              simp
            have h2 : ((allWords b).filter (fun x => (List.all (false :: x) (fun c => !c) && R []))).length =
                ((allWords b).filter (fun x => (x.all (fun c => !c) && R []))).length := by
              simp
            simpa [Function.comp_def, h1, h2] using ihb
    | succ a iha =>
        intro b R
        have hadd : a + 1 + b = (a + b) + 1 := by omega
        rw [hadd]
        simp only [allWords, List.filter_append, List.length_append, List.filter_map,
          List.length_map, Function.comp_def]
        exact congrArg₂ (· + ·) (iha b (fun u => R (false :: u))) (iha b (fun u => R (true :: u)))
  have hnk : n = m + (n - m) := by omega
  rw [hnk]; exact hgen m (n - m) P

/-- `P^A ⊆ UP^A`. -/
theorem inP_sub_inUP (A : Oracle) {L : Lang} (hL : InP A L) : InUP A L := by
  rcases hL with ⟨p, T, hTp, hdec⟩
  let q : OracleProg := .seq (.prim .fst) p
  let T' : Nat → Nat := fun n => 3 * n + T n + 10
  have hTp' : PolyBound T' :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 3) polyBound_id) hTp)
      (polyBound_const 10)
  have hrun0 : ∀ x : Word, ∃ y s qs,
      runProg A (T' x.length) q (pairWord x []) = ⟨some y, s, qs, ()⟩ ∧ headBit y = L x := by
    intro x
    obtain ⟨y, s, qs, hrun, hy⟩ := hdec x
    have hfst : runProg A (3 * x.length + 4) (.prim .fst) (pairWord x []) =
        ⟨some x, 3 * x.length + 3, [], ()⟩ := by
      have heval : evalPrim .fst (pairWord x []) = x := by simp [evalPrim]
      have hcost : primCost .fst (pairWord x []) = 3 * x.length + 3 := by
        simp [primCost, evalPrim, pairWord_length]; omega
      have hp := runProg_prim A .fst (pairWord x []) (3 * x.length + 4) (by omega)
      rwa [heval, hcost] at hp
    exact ⟨y, _, qs, runProg_seq hfst hrun (fuel := T' x.length) (by simp only [T']; omega), hy⟩
  refine ⟨q, 0, 0, T', hTp', ?_, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [polyVal] using hw)
    subst hw0; obtain ⟨y, s, qs, hq, _⟩ := hrun0 x; simp [hq]
  · intro x
    simp only [polyVal, Nat.zero_mul, acceptWitnessCount_zero]; split <;> omega
  · intro x
    obtain ⟨y, s, qs, hq, hy⟩ := hrun0 x
    simp only [polyVal, Nat.zero_mul, acceptWitnessCount_zero, hq, ExecResult.accepts, hy]
    cases L x <;> simp

/-- `UP^A ⊆ NP^A`. -/
theorem inUP_sub_inNP (A : Oracle) {L : Lang} (hL : InUP A L) : InNP A L := by
  rcases hL with ⟨p, cw, dw, T, hTp, htot, hle1, hiff⟩
  exact ⟨p, cw, dw, T, hTp, htot, fun x => by rw [hiff x]; have := hle1 x; omega⟩

/-- `UP^A ⊆ ⊕P^A`. -/
theorem inUP_sub_inParityP (A : Oracle) {L : Lang} (hL : InUP A L) : InParityP A L := by
  rcases hL with ⟨p, cw, dw, T, hTp, htot, hle1, hiff⟩
  refine ⟨p, cw, dw, T, hTp, htot, fun x => Bool.eq_iff_iff.mpr ?_⟩
  rw [hiff x]; unfold parityEval; have := hle1 x; simp only [beq_iff_eq]; omega

/-- `P^A ⊆ NP^A`. -/
theorem inP_sub_inNP (A : Oracle) {L : Lang} (hL : InP A L) : InNP A L :=
  inUP_sub_inNP A (inP_sub_inUP A hL)

/-- `P^A ⊆ ⊕P^A`. -/
theorem inP_sub_inParityP (A : Oracle) {L : Lang} (hL : InP A L) : InParityP A L :=
  inUP_sub_inParityP A (inP_sub_inUP A hL)

/-- `P^A = ⊕P^A` implies `P^A = UP^A`. -/
theorem inP_eq_inParityP_imp_inP_eq_inUP (A : Oracle)
    (h : ∀ L, InP A L ↔ InParityP A L) : ∀ L, InP A L ↔ InUP A L :=
  fun L => ⟨inP_sub_inUP A, fun hU => (h L).mpr (inUP_sub_inParityP A hU)⟩

/-- `P^A ⊆ EXP^A`. -/
theorem inP_sub_inEXP (A : Oracle) {L : Lang} (hL : InP A L) : InEXP A L := by
  rcases hL with ⟨p, T, hTp, hdec⟩
  exact ⟨p, T, expBound_of_polyBound hTp, hdec⟩

/-- `NP^A` is closed under query-free polynomial-time many-one reductions. -/
theorem inNP_closed_under_polyManyOneRed {A : Oracle} {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (hL₂ : InNP A L₂) : InNP A L₁ := by
  rcases hred with ⟨f, pf, hpf, hiff⟩
  rcases hpf with ⟨Tf, Bf, hTf, hBf, hlenf, hrunf⟩
  rcases hL₂ with ⟨pv, cw, dw, Tv, hTv, htotv, hL₂iff⟩
  obtain ⟨cB, dB, _, hcB⟩ := polyBound_exists_mono hBf
  obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hTv
  let cw' := cw * (cB + 1) ^ dw
  let dw' := dw * dB
  have hge : ∀ x : Word, polyVal cw dw (f x).length ≤ polyVal cw' dw' x.length := by
    intro x
    have hfx : (f x).length + 1 ≤ (cB + 1) * (x.length + 1) ^ dB := by
      have h1 := le_trans (hlenf x) (hcB x.length)
      have hp : 1 ≤ (x.length + 1) ^ dB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      unfold polyVal at h1; nlinarith
    unfold polyVal
    calc cw * ((f x).length + 1) ^ dw
        ≤ cw * ((cB + 1) * (x.length + 1) ^ dB) ^ dw :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfx dw)
      _ = cw' * (x.length + 1) ^ dw' := by
          dsimp [cw', dw']; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dB dw, Nat.mul_assoc]
  let getFx : OracleProg := .seq (.prim .fst) pf
  let getM : OracleProg := .seq getFx (polyUnaryProg cw dw)
  let getW : OracleProg := .prim .snd
  let wOk : OracleProg := .seq (.seq (.pair getM getW) (.prim .dropUnary)) (.prim .isAllFalse)
  let argV : OracleProg := .pair getFx (.seq (.pair getM getW) (.prim .takeUnary))
  let verif : OracleProg := .ite wOk (.seq argV pv) (constProg [false])
  have hgetFx : PolyQueryFree getFx (fun u => f (fstWord u)) :=
    polyQueryFree_seq (polyQueryFree_prim .fst) ⟨Tf, Bf, hTf, hBf, hlenf, hrunf⟩
  have hgetM : PolyQueryFree getM (fun u => unary (polyVal cw dw (f (fstWord u)).length)) :=
    polyQueryFree_seq hgetFx (polyQueryFree_polyUnaryProg cw dw)
  have hwOk : PolyQueryFree wOk
      (fun u => [((sndWord u).drop (polyVal cw dw (f (fstWord u)).length)).all (fun b => !b)]) := by
    simpa [wOk, getW, evalPrim, unary_length] using
      polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_pair hgetM (polyQueryFree_prim .snd))
        (polyQueryFree_prim .dropUnary)) (polyQueryFree_prim .isAllFalse)
  have hargV : PolyQueryFree argV
      (fun u => pairWord (f (fstWord u)) ((sndWord u).take (polyVal cw dw (f (fstWord u)).length))) := by
    simpa [argV, getW, evalPrim, unary_length] using
      polyQueryFree_pair hgetFx (polyQueryFree_seq (polyQueryFree_pair hgetM (polyQueryFree_prim .snd))
        (polyQueryFree_prim .takeUnary))
  rcases hwOk with ⟨Tok, _, hTokp, _, _, hTok⟩
  rcases hargV with ⟨Ta, _, hTap, _, _, hTa⟩
  obtain ⟨cOk, dOk, _, hcOk⟩ := polyBound_exists_mono hTokp
  obtain ⟨cA, dA, _, hcA⟩ := polyBound_exists_mono hTap
  let inpLen : Nat → Nat := fun n => 2 * n + polyVal cw' dw' n + 2
  have hinpLenP : PolyBound inpLen :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id)
      (polyBound_polyVal cw' dw')) (polyBound_const 2)
  let T' : Nat → Nat := fun n =>
    2 * polyVal cOk dOk (inpLen n) + 2 * polyVal cA dA (inpLen n) +
      polyVal cT dT (polyVal cB dB n) + inpLen n + 20
  have hT'p : PolyBound T' :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_const 2) (polyBound_comp (polyBound_polyVal cOk dOk) hinpLenP))
      (polyBound_mul (polyBound_const 2) (polyBound_comp (polyBound_polyVal cA dA) hinpLenP)))
      (polyBound_comp (polyBound_polyVal cT dT) (polyBound_polyVal cB dB))) hinpLenP)
      (polyBound_const 20)
  have hrunV : ∀ x w, w.length = polyVal cw' dw' x.length →
      (runProg A (T' x.length) verif (pairWord x w)).out.isSome = true ∧
      (runProg A (T' x.length) verif (pairWord x w)).accepts =
        ((w.drop (polyVal cw dw (f x).length)).all (fun b => !b) &&
          (runProg A (Tv (f x).length) pv
            (pairWord (f x) (w.take (polyVal cw dw (f x).length)))).accepts) := by
    intro x w hw
    have hil : (pairWord x w).length = inpLen x.length := by simp [inpLen, hw]
    obtain ⟨sok, hsok, hok⟩ := hTok A (pairWord x w)
    have hleOk : Tok (pairWord x w).length ≤ polyVal cOk dOk (inpLen x.length) := by
      rw [← hil]; exact hcOk _
    have hok' : runProg A (polyVal cOk dOk (inpLen x.length)) wOk (pairWord x w) =
        ⟨some [(w.drop (polyVal cw dw (f x).length)).all (fun b => !b)], sok, [], ()⟩ := by
      have hm := runProg_fuel_mono A hleOk wOk (pairWord x w) (by rw [hok]; rfl)
      rw [hm, hok]; simp
    have hsok_le : sok ≤ polyVal cOk dOk (inpLen x.length) := le_trans hsok hleOk
    by_cases hpad : (w.drop (polyVal cw dw (f x).length)).all (fun b => !b) = true
    · obtain ⟨sa, hsa, ha⟩ := hTa A (pairWord x w)
      have hleA : Ta (pairWord x w).length ≤ polyVal cA dA (inpLen x.length) := by
        rw [← hil]; exact hcA _
      have ha' : runProg A (polyVal cA dA (inpLen x.length)) argV (pairWord x w) =
          ⟨some (pairWord (f x) (w.take (polyVal cw dw (f x).length))), sa, [], ()⟩ := by
        have hm := runProg_fuel_mono A hleA argV (pairWord x w) (by rw [ha]; rfl)
        rw [hm, ha]; simp
      have hsa_le : sa ≤ polyVal cA dA (inpLen x.length) := le_trans hsa hleA
      have htake_len : (w.take (polyVal cw dw (f x).length)).length = polyVal cw dw (f x).length :=
        List.length_take_of_le (hw ▸ hge x)
      have htv_ok := htotv (f x) _ htake_len
      cases hr : runProg A (Tv (f x).length) pv
          (pairWord (f x) (w.take (polyVal cw dw (f x).length))) with
      | mk outv sv qsv uv =>
          cases outv with
          | none => simp [hr] at htv_ok
          | some yv =>
              have htv_le : Tv (f x).length ≤ polyVal cT dT (polyVal cB dB x.length) :=
                le_trans (hcT _) (polyVal_mono cT dT (le_trans (hlenf x) (hcB x.length)))
              have hr' : runProg A (polyVal cT dT (polyVal cB dB x.length)) pv
                  (pairWord (f x) (w.take (polyVal cw dw (f x).length))) = ⟨some yv, sv, qsv, ()⟩ := by
                rw [runProg_fuel_mono A htv_le pv _ (by simp [hr]), hr]
              have hseq := runProg_seq ha' hr'
                (fuel := 2 * polyVal cA dA (inpLen x.length) + polyVal cT dT (polyVal cB dB x.length) + 2)
                (by omega)
              have hite := runProg_ite (pt := .seq argV pv) (pe := constProg [false])
                hok' (by simpa [headBit, hpad] using hseq)
                (fuel := T' x.length) (by simp only [T']; omega)
              simp [verif, hite, hpad, ExecResult.accepts]
    · have hpadf : (w.drop (polyVal cw dw (f x).length)).all (fun b => !b) = false :=
        Bool.eq_false_iff.mpr hpad
      have hc0 := runProg_prim A (.constWord [false]) (pairWord x w) (inpLen x.length + 3)
        (by simp [primCost, evalPrim, hil])
      have hite := runProg_ite (pt := .seq argV pv) (pe := constProg [false])
        hok' (by simpa [constProg, headBit, hpadf] using hc0)
        (fuel := T' x.length) (by simp only [T']; omega)
      have hv : runProg A (T' x.length) verif (pairWord x w) =
          ⟨some [false], sok + primCost (.constWord [false]) (pairWord x w) + 1, [], ()⟩ := by
        simpa [verif, constProg, evalPrim] using hite
      rw [hv]; simp [ExecResult.accepts, headBit, hpadf]
  refine ⟨verif, cw', dw', T', hT'p, fun x w hw => (hrunV x w hw).1, fun x => ?_⟩
  rw [hiff x, hL₂iff (f x)]
  have heq_cnt : acceptWitnessCount A verif x (polyVal cw' dw' x.length) (T' x.length) =
      acceptWitnessCount A pv (f x) (polyVal cw dw (f x).length) (Tv (f x).length) := by
    unfold acceptWitnessCount
    have hfilt : ((allWords (polyVal cw' dw' x.length)).filter
        (fun w => (runProg A (T' x.length) verif (pairWord x w)).accepts)) =
        ((allWords (polyVal cw' dw' x.length)).filter
          (fun w => (w.drop (polyVal cw dw (f x).length)).all (fun b => !b) &&
            (runProg A (Tv (f x).length) pv
              (pairWord (f x) (w.take (polyVal cw dw (f x).length)))).accepts)) := by
      apply List.filter_congr
      intro w hw
      exact (hrunV x w ((mem_allWords _ w).mp hw)).2
    rw [hfilt]
    exact count_prefix_pad_false (hge x) (fun u => (runProg A (Tv (f x).length) pv (pairWord (f x) u)).accepts)
  rw [heq_cnt]

/-- Canonical `⊕P^A` language evaluating parity of `(e, x, m, t)` encoded as
`pairWord (unary e) (pairWord x (pairWord (unary m) (unary t)))`. -/
def univParityLang (A : Oracle) (z : Word) : Bool :=
  match unpairWord z with
  | some (eu, r1) =>
      match unpairWord r1 with
      | some (x, r2) =>
          match unpairWord r2 with
          | some (mu, tu) =>
              if isUnary eu && isUnary mu && isUnary tu then
                parityEval A (decodeProg eu.length) x mu.length tu.length
              else false
          | none => false
      | none => false
  | none => false

/-- `univParityLang A` solves `PromiseUSAT^A` for every oracle `A`. -/
theorem univParityLang_solves_promiseUSAT (A : Oracle) :
    SolvesPromiseUSAT A (univParityLang A) := by
  constructor
  · intro z ⟨e, x, m, t, hz, hc⟩; subst hz; simp [univParityLang, parityEval, hc]
  · intro z ⟨e, x, m, t, hz, hc⟩; subst hz; simp [univParityLang, parityEval, hc]

/-- `univParityLang A` belongs to `⊕P^A` for every oracle `A`. -/
theorem univParityLang_inParityP (A : Oracle) : InParityP A (univParityLang A) := by
  let getZ : OracleProg := .prim .fst
  let getW : OracleProg := .prim .snd
  let getEU : OracleProg := .seq getZ (.prim .fst)
  let getR1 : OracleProg := .seq getZ (.prim .snd)
  let getX : OracleProg := .seq getR1 (.prim .fst)
  let getR2 : OracleProg := .seq getR1 (.prim .snd)
  let getMU : OracleProg := .seq getR2 (.prim .fst)
  let getTU : OracleProg := .seq getR2 (.prim .snd)
  let validHdr : OracleProg :=
    .seq (.pair (.seq (.pair (.seq getEU (.prim .isUnaryOp)) (.seq getMU (.prim .isUnaryOp)))
        (.prim .andHead))
      (.seq getTU (.prim .isUnaryOp))) (.prim .andHead)
  let zRebuilt : OracleProg := .pair getEU (.pair getX (.pair getMU getTU))
  let validFmt : OracleProg :=
    .seq (.pair validHdr (.seq (.pair getZ zRebuilt) (.prim .eqPair))) (.prim .andHead)
  let wSuffixOk : OracleProg := .seq (.seq (.pair getMU getW) (.prim .dropUnary)) (.prim .isAllFalse)
  let condOk : OracleProg := .seq (.pair validFmt wSuffixOk) (.prim .andHead)
  let simArg : OracleProg :=
    .pair getEU (.pair (.pair getX (.seq (.pair getMU getW) (.prim .takeUnary)))
      (.seq getTU (.prim .unaryToBin)))
  let verif : OracleProg := .ite condOk (.seq simArg .sim) (constProg [false])
  have hZ := polyQueryFree_prim .fst
  have hW := polyQueryFree_prim .snd
  have hEU := polyQueryFree_seq hZ (polyQueryFree_prim .fst)
  have hR1 := polyQueryFree_seq hZ (polyQueryFree_prim .snd)
  have hX := polyQueryFree_seq hR1 (polyQueryFree_prim .fst)
  have hR2 := polyQueryFree_seq hR1 (polyQueryFree_prim .snd)
  have hMU := polyQueryFree_seq hR2 (polyQueryFree_prim .fst)
  have hTU := polyQueryFree_seq hR2 (polyQueryFree_prim .snd)
  have hHdr := polyQueryFree_seq
    (polyQueryFree_pair
      (polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_seq hEU (polyQueryFree_prim .isUnaryOp))
        (polyQueryFree_seq hMU (polyQueryFree_prim .isUnaryOp))) (polyQueryFree_prim .andHead))
      (polyQueryFree_seq hTU (polyQueryFree_prim .isUnaryOp)))
    (polyQueryFree_prim .andHead)
  have hReb := polyQueryFree_pair hEU (polyQueryFree_pair hX (polyQueryFree_pair hMU hTU))
  have hFmt := polyQueryFree_seq
    (polyQueryFree_pair hHdr (polyQueryFree_seq (polyQueryFree_pair hZ hReb) (polyQueryFree_prim .eqPair)))
    (polyQueryFree_prim .andHead)
  have hSuf := polyQueryFree_seq
    (polyQueryFree_seq (polyQueryFree_pair hMU hW) (polyQueryFree_prim .dropUnary))
    (polyQueryFree_prim .isAllFalse)
  have hCond := polyQueryFree_seq (polyQueryFree_pair hFmt hSuf) (polyQueryFree_prim .andHead)
  have hSimArg := polyQueryFree_pair hEU
    (polyQueryFree_pair (polyQueryFree_pair hX
        (polyQueryFree_seq (polyQueryFree_pair hMU hW) (polyQueryFree_prim .takeUnary)))
      (polyQueryFree_seq hTU (polyQueryFree_prim .unaryToBin)))
  rcases hCond with ⟨Tc, _, hTcp, _, _, hTc⟩
  rcases hSimArg with ⟨Ts, _, hTsp, _, _, hTs⟩
  obtain ⟨cC, dC, _, hcC⟩ := polyBound_exists_mono hTcp
  obtain ⟨cS, dS, _, hcS⟩ := polyBound_exists_mono hTsp
  let inpLen : Nat → Nat := fun n => 3 * n + 3
  have hinpP : PolyBound inpLen := polyBound_add (polyBound_mul (polyBound_const 3) polyBound_id) (polyBound_const 3)
  let T : Nat → Nat := fun n =>
    2 * polyVal cC dC (inpLen n) + 2 * polyVal cS dS (inpLen n) + 2 * inpLen n + 20
  have hTp : PolyBound T :=
    polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_const 2) (polyBound_comp (polyBound_polyVal cC dC) hinpP))
      (polyBound_mul (polyBound_const 2) (polyBound_comp (polyBound_polyVal cS dS) hinpP)))
      (polyBound_mul (polyBound_const 2) hinpP)) (polyBound_const 20)
  have hEval : ∀ z w, w.length = polyVal 1 1 z.length →
      (runProg A (T z.length) verif (pairWord z w)).out.isSome = true ∧
      (runProg A (T z.length) verif (pairWord z w)).accepts =
        match unpairWord z with
        | some (eu, r1) =>
            match unpairWord r1 with
            | some (x, r2) =>
                match unpairWord r2 with
                | some (mu, tu) =>
                    if isUnary eu && isUnary mu && isUnary tu then
                      (w.drop mu.length).all (fun b => !b) &&
                        (runProg A tu.length (decodeProg eu.length)
                          (pairWord x (w.take mu.length))).accepts
                    else false
                | none => false
            | none => false
        | none => false := by
    intro z w hw
    have hil : (pairWord z w).length = inpLen z.length := by
      simp only [pairWord_length, hw, polyVal, pow_one, Nat.one_mul, inpLen]; omega
    obtain ⟨sc, hsc, hec⟩ := hTc A (pairWord z w)
    have hleC : Tc (pairWord z w).length ≤ polyVal cC dC (inpLen z.length) := by
      rw [← hil]; exact hcC _
    have hsc_le : sc ≤ polyVal cC dC (inpLen z.length) := le_trans hsc hleC
    have hec' := runProg_fuel_mono A hleC condOk (pairWord z w) (by rw [hec]; rfl)
    rw [hec] at hec'
    cases h1 : unpairWord z with
    | none =>
        have hne : (z == pairWord (fstWord z) (pairWord (fstWord (sndWord z))
            (pairWord (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))) = false := by
          apply beq_false_of_ne; intro heq; rw [heq, unpairWord_pairWord] at h1; cases h1
        have hc0 := runProg_prim A (.constWord [false]) (pairWord z w) (inpLen z.length + 3)
          (by simp [primCost, evalPrim, hil])
        have hite := runProg_ite (pt := .seq simArg .sim) (pe := constProg [false])
          hec' (by simpa [evalPrim, headBit, hne, constProg] using hc0)
          (fuel := T z.length) (by simp only [T]; omega)
        simp [verif, hite, ExecResult.accepts, headBit]
    | some p1 =>
        rcases p1 with ⟨eu, r1⟩
        have hz1 := eq_pairWord_of_unpairWord h1
        cases h2 : unpairWord r1 with
        | none =>
            have hne : (z == pairWord (fstWord z) (pairWord (fstWord (sndWord z))
                (pairWord (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))) = false := by
              apply beq_false_of_ne; intro heq; rw [hz1] at heq
              have h2' := (pairWord_inj heq).2; rw [h2', unpairWord_pairWord] at h2; cases h2
            have hc0 := runProg_prim A (.constWord [false]) (pairWord z w) (inpLen z.length + 3)
              (by simp [primCost, evalPrim, hil])
            have hite := runProg_ite (pt := .seq simArg .sim) (pe := constProg [false])
              hec' (by simpa [evalPrim, headBit, hne, constProg] using hc0)
              (fuel := T z.length) (by simp only [T]; omega)
            simp [verif, hite, ExecResult.accepts, headBit, h2]
        | some p2 =>
            rcases p2 with ⟨x, r2⟩
            have hr1 := eq_pairWord_of_unpairWord h2
            cases h3 : unpairWord r2 with
            | none =>
                have hne : (z == pairWord (fstWord z) (pairWord (fstWord (sndWord z))
                    (pairWord (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))) = false := by
                  apply beq_false_of_ne; intro heq; rw [hz1, hr1] at heq
                  have h3' := (pairWord_inj (pairWord_inj heq).2).2
                  rw [h3', unpairWord_pairWord] at h3; cases h3
                have hc0 := runProg_prim A (.constWord [false]) (pairWord z w) (inpLen z.length + 3)
                  (by simp [primCost, evalPrim, hil])
                have hite := runProg_ite (pt := .seq simArg .sim) (pe := constProg [false])
                  hec' (by simpa [evalPrim, headBit, hne, constProg] using hc0)
                  (fuel := T z.length) (by simp only [T]; omega)
                simp [verif, hite, ExecResult.accepts, headBit, h2, h3]
            | some p3 =>
                rcases p3 with ⟨mu, tu⟩
                have hr2 := eq_pairWord_of_unpairWord h3
                have hz_eq : z = pairWord eu (pairWord x (pairWord mu tu)) := by rw [hz1, hr1, hr2]
                have htu_le : tu.length ≤ z.length := by rw [hz_eq]; simp only [pairWord_length]; omega
                by_cases hcond : ((isUnary eu && isUnary mu && isUnary tu) &&
                    (w.drop mu.length).all (fun b => !b)) = true
                · obtain ⟨ss, hss, hes⟩ := hTs A (pairWord z w)
                  have hleS : Ts (pairWord z w).length ≤ polyVal cS dS (inpLen z.length) := by
                    rw [← hil]; exact hcS _
                  have hss_le : ss ≤ polyVal cS dS (inpLen z.length) := le_trans hss hleS
                  have hes' := runProg_fuel_mono A hleS simArg (pairWord z w) (by rw [hes]; rfl)
                  rw [hes] at hes'
                  let sarg := pairWord eu (pairWord (pairWord x (w.take mu.length)) (natToBits tu.length))
                  have hsarg_eq : runProg A (polyVal cS dS (inpLen z.length)) simArg (pairWord z w) =
                      ⟨some sarg, ss, [], ()⟩ := by simpa [evalPrim, hz_eq, sarg] using hes'
                  let rs := runProg A tu.length (decodeProg eu.length) (pairWord x (w.take mu.length))
                  have hsim : runProg A (tu.length + 1) .sim sarg =
                      ⟨some (rs.out.getD [false]), rs.steps + 1, rs.queries, ()⟩ := by
                    simp [runProg, runProgGen, sarg, rs]
                  have htu2 : tu.length + 1 ≤ inpLen z.length := by simp only [inpLen]; omega
                  have hseq := runProg_seq hsarg_eq hsim
                    (fuel := 2 * polyVal cS dS (inpLen z.length) + inpLen z.length + 4) (by omega)
                  have hec_t : runProg A (polyVal cC dC (inpLen z.length)) condOk (pairWord z w) =
                      ⟨some [true], sc, [], ()⟩ := by
                    rw [hec']; congr 2; simp [evalPrim, headBit, hz_eq, hcond]
                  have hite := runProg_ite (pt := .seq simArg .sim) (pe := constProg [false])
                    hec_t (by simpa [headBit] using hseq)
                    (fuel := T z.length) (by dsimp only [T]; omega)
                  have hcond_parts := Bool.and_eq_true_iff.mp hcond
                  have hacc : headBit (rs.out.getD [false]) = rs.accepts := by
                    cases hro : rs.out <;> simp [ExecResult.accepts, headBit, hro]
                  have hv : runProg A (T z.length) verif (pairWord z w) =
                      ⟨some (rs.out.getD [false]), sc + (ss + (rs.steps + 1) + 1) + 1, rs.queries, ()⟩ := by
                    simpa [verif] using hite
                  rw [hv]; simp [ExecResult.accepts, h2, h3, hcond_parts.1, hcond_parts.2, hacc]; rfl
                · have hcf : ((isUnary eu && isUnary mu && isUnary tu) &&
                      (w.drop mu.length).all (fun b => !b)) = false := Bool.eq_false_iff.mpr hcond
                  have hc0 := runProg_prim A (.constWord [false]) (pairWord z w) (inpLen z.length + 3)
                    (by simp [primCost, evalPrim, hil])
                  have hec_f : runProg A (polyVal cC dC (inpLen z.length)) condOk (pairWord z w) =
                      ⟨some [false], sc, [], ()⟩ := by
                    rw [hec']; congr 2; simp [evalPrim, headBit, hz_eq, hcf]
                  have hite := runProg_ite (pt := .seq simArg .sim) (pe := constProg [false])
                    hec_f (by simpa [headBit, constProg] using hc0)
                    (fuel := T z.length) (by dsimp only [T]; omega)
                  have hv : runProg A (T z.length) verif (pairWord z w) =
                      ⟨some [false], sc + primCost (.constWord [false]) (pairWord z w) + 1, [], ()⟩ := by
                    simpa [verif, constProg, evalPrim] using hite
                  rw [hv]
                  simp only [Option.isSome_some, ExecResult.accepts, headBit, true_and, h2, h3]
                  cases hiu : (isUnary eu && isUnary mu && isUnary tu) with
                  | false => simp
                  | true =>
                      simp only [hiu, Bool.true_and] at hcf
                      simp [hcf]
  refine ⟨verif, 1, 1, T, hTp, fun z w hw => (hEval z w hw).1, fun z => ?_⟩
  unfold univParityLang parityEval acceptWitnessCount
  have hfilt : ((allWords (polyVal 1 1 z.length)).filter
      (fun w => (runProg A (T z.length) verif (pairWord z w)).accepts)) =
      ((allWords (polyVal 1 1 z.length)).filter
        (fun w => match unpairWord z with
        | some (eu, r1) =>
            match unpairWord r1 with
            | some (x, r2) =>
                match unpairWord r2 with
                | some (mu, tu) =>
                    if isUnary eu && isUnary mu && isUnary tu then
                      (w.drop mu.length).all (fun b => !b) &&
                        (runProg A tu.length (decodeProg eu.length)
                          (pairWord x (w.take mu.length))).accepts
                    else false
                | none => false
            | none => false
        | none => false)) := by
    apply List.filter_congr; intro w hw; exact (hEval z w ((mem_allWords _ w).mp hw)).2
  rw [hfilt]
  cases h1 : unpairWord z with
  | none => simp
  | some p1 =>
      rcases p1 with ⟨eu, r1⟩
      have hz1 := eq_pairWord_of_unpairWord h1
      cases h2 : unpairWord r1 with
      | none => simp [h2]
      | some p2 =>
          rcases p2 with ⟨x, r2⟩
          have hr1 := eq_pairWord_of_unpairWord h2
          cases h3 : unpairWord r2 with
          | none => simp [h2, h3]
          | some p3 =>
              rcases p3 with ⟨mu, tu⟩
              have hr2 := eq_pairWord_of_unpairWord h3
              by_cases hiu : (isUnary eu && isUnary mu && isUnary tu) = true
              · have hmu_le : mu.length ≤ polyVal 1 1 z.length := by
                  rw [hz1, hr1, hr2]; simp only [pairWord_length, polyVal, pow_one, Nat.one_mul]; omega
                simp only [h2, h3, hiu, ↓reduceIte]
                have hlen := count_prefix_pad_false hmu_le
                  (fun u => (runProg A tu.length (decodeProg eu.length) (pairWord x u)).accepts)
                rw [hlen]
              · have hiuf : (isUnary eu && isUnary mu && isUnary tu) = false :=
                  Bool.eq_false_iff.mpr hiu
                simp [h2, h3, hiuf]

/-- If `P^A = ⊕P^A`, then `PromiseUSAT^A` is solved in `P^A`. -/
theorem inP_eq_inParityP_imp_promiseUSAT_inP (A : Oracle)
    (h : ∀ L, InP A L ↔ InParityP A L) :
    ∃ D : Lang, InP A D ∧ SolvesPromiseUSAT A D :=
  ⟨univParityLang A, (h _).mpr (univParityLang_inParityP A), univParityLang_solves_promiseUSAT A⟩


/-! ### Exponential Witness-Counting Engine (`NP^A, ⊕P^A, BPP^A ⊆ EXP^A`), `RP^A ⊆ BPP^A`, and `P^A ⊊ EXP^A` -/

/-- `headBit (natToBits n) = ((n % 2) == 1)` for every natural number `n`. -/
theorem headBit_natToBits (n : Nat) : headBit (natToBits n) = ((n % 2) == 1) := by
  cases n with
  | zero => simp [natToBits, headBit]
  | succ k => simp [natToBits, headBit]

/-- `headBit (unary n) = decide (0 < n)`. -/
theorem headBit_unary (n : Nat) : headBit (unary n) = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ k => simp [unary, List.replicate_succ, headBit]

/-- Counts `k` consecutive fixed-width words starting at `bitsToNat w0`, matching the filtered
count over `allWords m` when starting from `List.replicate m false` with `2 ^ m` steps. -/
theorem count_finToWord_eq_allWords (m : Nat) (P : Word → Bool) :
    ((List.range (2 ^ m)).filter (fun i => P (natToFixedWord m i))).length =
      ((allWords m).filter P).length := by
  have hnodup_r : ((List.range (2 ^ m)).map (natToFixedWord m)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj hij
    have hi' : i < 2 ^ m := List.mem_range.mp hi
    have hj' : j < 2 ^ m := List.mem_range.mp hj
    have h := congrArg bitsToNat hij
    simp only [bitsToNat_natToFixedWord, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
    exact h
  have hperm : ((List.range (2 ^ m)).map (natToFixedWord m)).Perm (allWords m) := by
    refine (List.perm_ext_iff_of_nodup hnodup_r (allWords_nodup m)).mpr (fun w => ?_)
    simp only [List.mem_map, List.mem_range, mem_allWords]
    constructor
    · rintro ⟨i, _, rfl⟩; exact natToFixedWord_length m i
    · intro hw
      exact ⟨bitsToNat w, hw ▸ bitsToNat_lt_pow_two w, hw ▸ natToFixedWord_bitsToNat⟩
  have hpf := hperm.filter P
  rw [← hpf.length_eq, List.filter_map, List.length_map]
  rfl

/-- Loop body for exponential enumeration over `m`-bit witnesses: given state
`pairWord x (pairWord w (pairWord acc tot))`, evaluates `p` on `pairWord x w`, prepends `true`
to `acc` iff `p` accepts, always prepends `true` to `tot`, increments `w` via `incFixed`, and
returns `pairWord [carry] (pairWord x (pairWord w' (pairWord acc' tot')))`. -/
def enumStepProg (p : OracleProg) : OracleProg :=
  let getX : OracleProg := .prim .fst
  let getRest : OracleProg := .prim .snd
  let getW : OracleProg := .seq getRest (.prim .fst)
  let getAccTot : OracleProg := .seq getRest (.prim .snd)
  let getAcc : OracleProg := .seq getAccTot (.prim .fst)
  let getTot : OracleProg := .seq getAccTot (.prim .snd)
  let evalP : OracleProg := .seq (.pair getX getW) p
  let newAcc : OracleProg := .ite evalP (.seq getAcc (.prim (.cons true))) getAcc
  let newTot : OracleProg := .seq getTot (.prim (.cons true))
  let incW : OracleProg := .seq getW (.prim .incFixed)
  let carry : OracleProg := .seq incW (.prim .fst)
  let nextW : OracleProg := .seq incW (.prim .snd)
  .pair carry (.pair getX (.pair nextW (.pair newAcc newTot)))

/-- Full enumeration program over `polyVal cw dw |x|`-bit witnesses: initializes `w = 0^m`,
`acc = []`, `tot = []`, and runs `.loop (enumStepProg p)`, returning
`pairWord (unary acceptCount) (unary (2 ^ m))`. -/
def enumCountBothProg (p : OracleProg) (cw dw : Nat) : OracleProg :=
  let initW : OracleProg := .seq (polyUnaryProg cw dw) (.prim .zerosOfLen)
  let initState : OracleProg := .pair (.prim .id) (.pair initW (constProg (pairWord [] [])))
  .seq (.seq initState (.loop (enumStepProg p))) (.seq (.prim .snd) (.prim .snd))

/-- Exponential-time correctness of `enumCountBothProg p cw dw`: whenever `p` halts within
`T |x|` steps on all `polyVal cw dw |x|`-bit witnesses, `enumCountBothProg p cw dw` halts in
`ExpBound` steps and outputs `pairWord (unary acceptCount) (unary (2 ^ m))`. -/
theorem runProg_enumCountBothProg (A : Oracle) (p : OracleProg) (cw dw : Nat) (T : Nat → Nat)
    (hTp : PolyBound T)
    (htot : ∀ x w, w.length = polyVal cw dw x.length →
      (runProg A (T x.length) p (pairWord x w)).out.isSome = true) :
    ∃ TE : Nat → Nat, ExpBound TE ∧ ∀ x : Word,
      ∃ s qs, runProg A (TE x.length) (enumCountBothProg p cw dw) x =
        ⟨some (pairWord (unary (acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)))
          (unary (2 ^ polyVal cw dw x.length))), s, qs, ()⟩ := by
  -- Bound a single iteration of `enumStepProg p` on any state `pairWord x (pairWord w (pairWord (unary a) (unary b)))`
  -- with `w.length = m`, `a ≤ 2 ^ m`, `b ≤ 2 ^ m`.
  let getX : OracleProg := .prim .fst
  let getRest : OracleProg := .prim .snd
  let getW : OracleProg := .seq getRest (.prim .fst)
  let getAccTot : OracleProg := .seq getRest (.prim .snd)
  let getAcc : OracleProg := .seq getAccTot (.prim .fst)
  let getTot : OracleProg := .seq getAccTot (.prim .snd)
  have hX := polyQueryFree_prim .fst
  have hRest := polyQueryFree_prim .snd
  have hW := polyQueryFree_seq hRest (polyQueryFree_prim .fst)
  have hAT := polyQueryFree_seq hRest (polyQueryFree_prim .snd)
  have hAcc := polyQueryFree_seq hAT (polyQueryFree_prim .fst)
  have hTot := polyQueryFree_seq hAT (polyQueryFree_prim .snd)
  have hXW := polyQueryFree_pair hX hW
  have hAcc1 := polyQueryFree_seq hAcc (polyQueryFree_prim (.cons true))
  have hTot1 := polyQueryFree_seq hTot (polyQueryFree_prim (.cons true))
  have hInc := polyQueryFree_seq hW (polyQueryFree_prim .incFixed)
  have hCarry := polyQueryFree_seq hInc (polyQueryFree_prim .fst)
  have hNextW := polyQueryFree_seq hInc (polyQueryFree_prim .snd)
  have hInitW := polyQueryFree_seq (polyQueryFree_polyUnaryProg cw dw) (polyQueryFree_prim .zerosOfLen)
  have hInit := polyQueryFree_pair (polyQueryFree_prim .id)
    (polyQueryFree_pair hInitW (polyQueryFree_prim (.constWord (pairWord [] []))))
  have hProj := polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd)
  -- Extract polynomial step bounds for all query-free pieces of one iteration.
  rcases hXW with ⟨Txw, _, hTxwp, _, _, hTxw⟩
  rcases hAcc with ⟨Tacc, _, hTaccp, _, _, hTacc⟩
  rcases hAcc1 with ⟨Tacc1, _, hTacc1p, _, _, hTacc1⟩
  rcases hTot1 with ⟨Ttot1, _, hTtot1p, _, _, hTtot1⟩
  rcases hCarry with ⟨Tcar, _, hTcarp, _, _, hTcar⟩
  rcases hNextW with ⟨Tnw, _, hTnwp, _, _, hTnw⟩
  rcases hX with ⟨Tx, _, hTxp, _, _, hTx⟩
  rcases hInit with ⟨Tinit, _, hInitp, _, _, hTinit⟩
  rcases hProj with ⟨Tproj, _, hProjp, _, _, hTproj⟩
  -- Monotone polynomial dominator `Q` for all sub-step budgets:
  let Qraw : Nat → Nat := fun s =>
    Txw s + Tacc s + Tacc1 s + Ttot1 s + Tcar s + Tnw s + Tx s + Tinit s + Tproj s + T s + 20
  have hQp : PolyBound Qraw := by
    repeat apply polyBound_add
    all_goals first
      | exact hTxwp | exact hTaccp | exact hTacc1p | exact hTtot1p
      | exact hTcarp | exact hTnwp | exact hTxp | exact hInitp | exact hProjp
      | exact hTp | exact polyBound_const 20
  obtain ⟨cQ, dQ, hcQ_pos, hcQ⟩ := polyBound_exists_mono hQp
  let S : Nat → Nat := fun n => 4 * n + 4 * polyVal cw dw n + 4 * 2 ^ polyVal cw dw n + 20
  let stepB : Nat → Nat := fun n => 20 * polyVal cQ dQ (S n) + 20
  have hStepExp : ExpBound (fun n =>
      (2 ^ polyVal cw dw n + 2) * (stepB n + 1) + polyVal cQ dQ n + polyVal cQ dQ (S n) + 50) := by
    let pS : Nat → Nat := fun n => n + polyVal cw dw n + 10
    have hpSp : PolyBound pS :=
      polyBound_add (polyBound_add polyBound_id (polyBound_polyVal cw dw)) (polyBound_const 10)
    have hS_le : ∀ n, S n + 1 ≤ 2 ^ pS n := by
      intro n
      have h1 : 4 * n ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 (le_two_pow n)
      have h2 : 4 * polyVal cw dw n ≤ 4 * 2 ^ polyVal cw dw n := Nat.mul_le_mul_left 4 (le_two_pow _)
      have h3 : 2 ^ n ≤ 2 ^ (n + polyVal cw dw n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h4 : 2 ^ polyVal cw dw n ≤ 2 ^ (n + polyVal cw dw n) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
      have h5 : 1 ≤ 2 ^ (n + polyVal cw dw n) := Nat.one_le_pow _ _ (by omega)
      have h6 : 2 ^ pS n = 2 ^ (n + polyVal cw dw n) * 1024 := by
        simp only [pS, Nat.pow_add]
      simp only [S]; omega
    let pExp : Nat → Nat := fun n => cQ + (dQ + 2) * pS n + polyVal cw dw n + 20
    have hpExp : PolyBound pExp :=
      polyBound_add (polyBound_add (polyBound_add (polyBound_const cQ)
        (polyBound_mul (polyBound_const (dQ + 2)) hpSp)) (polyBound_polyVal cw dw)) (polyBound_const 20)
    refine ⟨pExp, hpExp, fun n => ?_⟩
    have hcQ_le : cQ ≤ 2 ^ cQ := le_two_pow cQ
    have hqS : polyVal cQ dQ (S n) ≤ 2 ^ (cQ + dQ * pS n) := by
      unfold polyVal
      calc cQ * (S n + 1) ^ dQ ≤ 2 ^ cQ * (2 ^ pS n) ^ dQ :=
            Nat.mul_le_mul hcQ_le (Nat.pow_le_pow_left (hS_le n) dQ)
        _ = 2 ^ (cQ + dQ * pS n) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm]
    have hqn : polyVal cQ dQ n ≤ polyVal cQ dQ (S n) :=
      polyVal_mono cQ dQ (by simp only [S]; omega)
    have hstep_le : stepB n + 1 ≤ 2 ^ (cQ + dQ * pS n + 6) := by
      simp only [stepB]
      have h1 : 1 ≤ 2 ^ (cQ + dQ * pS n) := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (cQ + dQ * pS n + 6) = 2 ^ (cQ + dQ * pS n) * 64 := by rw [Nat.pow_add]
      omega
    have hmul : (2 ^ polyVal cw dw n + 2) * (stepB n + 1) ≤
        2 ^ (polyVal cw dw n + 2) * 2 ^ (cQ + dQ * pS n + 6) := by
      have h1 : 1 ≤ 2 ^ polyVal cw dw n := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (polyVal cw dw n + 2) = 2 ^ polyVal cw dw n * 4 := by rw [Nat.pow_add]
      exact Nat.mul_le_mul (by omega) hstep_le
    have hcomb : 2 ^ (polyVal cw dw n + 2) * 2 ^ (cQ + dQ * pS n + 6) =
        2 ^ (cQ + dQ * pS n + polyVal cw dw n + 8) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmono1 : 2 ^ (cQ + dQ * pS n + polyVal cw dw n + 8) ≤ 2 ^ (cQ + (dQ + 2) * pS n + polyVal cw dw n + 8) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hmono2 : 2 ^ (cQ + dQ * pS n) ≤ 2 ^ (cQ + (dQ + 2) * pS n + polyVal cw dw n + 8) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h1 : 1 ≤ 2 ^ (cQ + (dQ + 2) * pS n + polyVal cw dw n + 8) := Nat.one_le_pow _ _ (by omega)
    have hbig : 2 ^ pExp n = 2 ^ (cQ + (dQ + 2) * pS n + polyVal cw dw n + 8) * 4096 := by
      have hpe : pExp n = (cQ + (dQ + 2) * pS n + polyVal cw dw n + 8) + 12 := rfl
      rw [hpe, Nat.pow_add]
    dsimp only
    omega
  let TE : Nat → Nat := fun n =>
    (2 ^ polyVal cw dw n + 2) * (stepB n + 1) + polyVal cQ dQ n + polyVal cQ dQ (S n) + 50
  refine ⟨TE, hStepExp, fun x => ?_⟩
  let m := polyVal cw dw x.length
  -- One step of `enumStepProg p` on state `st(i, a, b)`:
  have hOneStep : ∀ (w : Word) (a b : Nat), w.length = m → a ≤ 2 ^ m → b ≤ 2 ^ m →
      let st := pairWord x (pairWord w (pairWord (unary a) (unary b)))
      let accBit := (runProg A (T x.length) p (pairWord x w)).accepts
      let a' := if accBit then a + 1 else a
      let (c, w') := incFixedWord w
      ∃ s qs, s ≤ stepB x.length ∧
        runProg A (stepB x.length) (enumStepProg p) st =
          ⟨some (pairWord [c] (pairWord x (pairWord w' (pairWord (unary a') (unary (b + 1)))))),
            s, qs, ()⟩ := by
    intro w a b hw ha hb
    let st := pairWord x (pairWord w (pairWord (unary a) (unary b)))
    have hst_len : st.length ≤ S x.length := by
      simp only [st, pairWord_length, unary_length, hw, S]
      dsimp only [m] at ha hb ⊢
      omega
    have hQle : ∀ k, k ≤ Qraw st.length → k ≤ polyVal cQ dQ (S x.length) := fun k hk =>
      le_trans hk (le_trans (hcQ st.length) (polyVal_mono cQ dQ hst_len))
    have hQleX : T x.length ≤ polyVal cQ dQ (S x.length) :=
      le_trans (by simp only [Qraw]; omega)
        (le_trans (hcQ x.length) (polyVal_mono cQ dQ (by simp only [S]; omega)))
    -- Run each query-free helper at fuel `F := polyVal cQ dQ (S x.length)`:
    let F := polyVal cQ dQ (S x.length)
    have liftQ : ∀ {q : OracleProg} {y : Word} {Tq : Nat → Nat},
        (∃ s ≤ Tq st.length, runProg A (Tq st.length) q st = ⟨some y, s, [], ()⟩) →
        (∀ s, Tq s ≤ Qraw s) →
        ∃ s ≤ F, runProg A F q st = ⟨some y, s, [], ()⟩ := by
      intro q y Tq ⟨s, hs, hr⟩ hTq
      have hle : Tq st.length ≤ F := hQle _ (hTq st.length)
      refine ⟨s, le_trans hs hle, ?_⟩
      rw [runProg_fuel_mono A hle q st (by rw [hr]; rfl), hr]
    obtain ⟨sxw, hsxw, hrxw⟩ := liftQ (Tq := Txw) (hTxw A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨sacc, hsacc, hracc⟩ := liftQ (Tq := Tacc) (hTacc A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨sacc1, hsacc1, hracc1⟩ := liftQ (Tq := Tacc1) (hTacc1 A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨stot1, hstot1, hrtot1⟩ := liftQ (Tq := Ttot1) (hTtot1 A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨scar, hscar, hrcar⟩ := liftQ (Tq := Tcar) (hTcar A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨snw, hsnw, hrnw⟩ := liftQ (Tq := Tnw) (hTnw A st) (fun s => by simp only [Qraw]; omega)
    obtain ⟨sx, hsx, hrx⟩ := liftQ (Tq := Tx) (hTx A st) (fun s => by simp only [Qraw]; omega)
    have hrxw' : runProg A F (.pair getX getW) st = ⟨some (pairWord x w), sxw, [], ()⟩ := by
      simpa [evalPrim, st] using hrxw
    have hptot := htot x w hw
    cases hp : runProg A (T x.length) p (pairWord x w) with
    | mk outp sp qsp up =>
        cases outp with
        | none => simp [hp] at hptot
        | some yp =>
            have hp' : runProg A F p (pairWord x w) = ⟨some yp, sp, qsp, ()⟩ := by
              rw [runProg_fuel_mono A hQleX p (pairWord x w) (by simp [hp]), hp]
            have hsp_le : sp ≤ F := le_trans (by
              have hb1 := (runProgGen_bounded (fun _ q => some (A q, ())) () (T x.length) p (pairWord x w)).1
              rw [show runProgGen (fun _ q => some (A q, ())) () (T x.length) p (pairWord x w) =
                runProg A (T x.length) p (pairWord x w) from rfl, hp] at hb1; exact hb1) hQleX
            have hevalP := runProg_seq hrxw' hp' (fuel := 2 * F + 2) (by omega)
            have hnewAcc : ∃ s ≤ 4 * F + 5, ∃ qna,
                runProg A (4 * F + 5)
                  (.ite (.seq (.pair getX getW) p) (.seq getAcc (.prim (.cons true))) getAcc) st =
                  ⟨some (unary (if headBit yp then a + 1 else a)), s, qna, ()⟩ := by
              by_cases hy : headBit yp = true
              · have hi := runProg_ite (pt := .seq getAcc (.prim (.cons true))) (pe := getAcc)
                  hevalP (by simpa [hy] using hracc1) (fuel := 4 * F + 5) (by omega)
                refine ⟨sxw + sp + 1 + sacc1 + 1, by omega, ([] ++ qsp) ++ [], ?_⟩
                simpa [evalPrim, st, hy, unary, List.replicate_succ] using hi
              · have hyf : headBit yp = false := Bool.eq_false_iff.mpr hy
                have hi := runProg_ite (pt := .seq getAcc (.prim (.cons true))) (pe := getAcc)
                  hevalP (by simpa [hyf] using hracc) (fuel := 4 * F + 5) (by omega)
                refine ⟨sxw + sp + 1 + sacc + 1, by omega, ([] ++ qsp) ++ [], ?_⟩
                simpa [evalPrim, st, hyf] using hi
            obtain ⟨sna, hsna, qna, hrna⟩ := hnewAcc
            have hrtot1' : runProg A F (.seq getTot (.prim (.cons true))) st =
                ⟨some (unary (b + 1)), stot1, [], ()⟩ := by
              simpa [evalPrim, st, unary, List.replicate_succ] using hrtot1
            have hpAT := runProg_pair hrna hrtot1' (fuel := 6 * F + 7) (by omega)
            have hrnw' : runProg A F (.seq (.seq getW (.prim .incFixed)) (.prim .snd)) st =
                ⟨some (incFixedWord w).2, snw, [], ()⟩ := by
              simpa [evalPrim, st] using hrnw
            have hpW := runProg_pair hrnw' hpAT (fuel := 8 * F + 10) (by omega)
            have hrx' : runProg A F getX st = ⟨some x, sx, [], ()⟩ := by
              simpa [evalPrim, st] using hrx
            have hpX := runProg_pair hrx' hpW (fuel := 10 * F + 13) (by omega)
            have hrcar' : runProg A F (.seq (.seq getW (.prim .incFixed)) (.prim .fst)) st =
                ⟨some [(incFixedWord w).1], scar, [], ()⟩ := by
              simpa [evalPrim, st] using hrcar
            have hpAll := runProg_pair hrcar' hpX (fuel := stepB x.length) (by simp only [stepB, F]; omega)
            have hres : runProg A (stepB x.length) (enumStepProg p) st =
                ⟨some (pairWord [(incFixedWord w).1] (pairWord x (pairWord (incFixedWord w).2
                  (pairWord (unary (if ({ out := some yp, steps := sp, queries := qsp, state := up } :
                    ExecResult Unit).accepts then a + 1 else a))
                    (unary (b + 1)))))),
                  scar + (sx + (snw + (sna + stot1 + 1) + 1) + 1) + 1,
                  [] ++ ([] ++ ([] ++ (qna ++ []))), ()⟩ := hpAll
            refine ⟨_, _, ?_, hres⟩
            have hb1 := (runProgGen_bounded (fun _ q => some (A q, ())) () (stepB x.length)
              (enumStepProg p) st).1
            rw [show runProgGen (fun _ q => some (A q, ())) () (stepB x.length) (enumStepProg p) st =
              runProg A (stepB x.length) (enumStepProg p) st from rfl, hres] at hb1
            exact hb1
  -- Now induct on remaining iterations `rem` (`0 < rem`, starting at `i = 2 ^ m - rem`):
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ 2 ^ m → ∀ (a b : Nat),
      a + rem ≤ 2 ^ m → b + rem ≤ 2 ^ m →
      let i := 2 ^ m - rem
      let w := natToFixedWord m i
      let st := pairWord x (pairWord w (pairWord (unary a) (unary b)))
      let addCnt := ((List.range rem).filter (fun k =>
        (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + k)))).accepts)).length
      ∃ s qs, s ≤ rem * (stepB x.length + 1) ∧
        runProg A (rem * (stepB x.length + 1)) (.loop (enumStepProg p)) st =
          ⟨some (pairWord x (pairWord (natToFixedWord m 0)
            (pairWord (unary (a + addCnt)) (unary (b + rem))))), s, qs, ()⟩ := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
        intro _ hrle a b ha hb
        let i := 2 ^ m - (r + 1)
        let w := natToFixedWord m i
        have hw : w.length = m := natToFixedWord_length m i
        have hbi : bitsToNat w = i := by
          simp only [w, bitsToNat_natToFixedWord, Nat.mod_eq_of_lt (show i < 2 ^ m by omega)]
        obtain ⟨s1, qs1, hs1, hstep1⟩ := hOneStep w a b hw (by omega) (by omega)
        have hinc := incFixedWord_spec w
        rw [hw, hbi] at hinc
        cases r with
        | zero =>
            -- Last iteration: `i = 2 ^ m - 1`, so `carry = true` and `w' = natToFixedWord m 0`!
            have hcar : (incFixedWord w).1 = true := by
              by_cases hc : (incFixedWord w).1 = true
              · exact hc
              · have hcf : (incFixedWord w).1 = false := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hinc
                have hlt := bitsToNat_lt_pow_two (incFixedWord w).2
                rw [incFixedWord_length, hw] at hlt; omega
            have hw' : (incFixedWord w).2 = natToFixedWord m 0 := by
              simp only [hcar, ↓reduceIte] at hinc
              have h0 : bitsToNat (incFixedWord w).2 = 0 := by omega
              have hlen : (incFixedWord w).2.length = m := by rw [incFixedWord_length, hw]
              rw [← hlen, ← h0]; exact natToFixedWord_bitsToNat.symm
            have hf : 1 * (stepB x.length + 1) = stepB x.length + 1 := Nat.one_mul _
            have hcnt1 : ((List.range 1).filter (fun k =>
                (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + k)))).accepts)).length =
                if (runProg A (T x.length) p (pairWord x w)).accepts then 1 else 0 := by
              cases h : (runProg A (T x.length) p (pairWord x w)).accepts <;> simp [w, h]
            refine ⟨s1 + 1, qs1, by omega, ?_⟩
            rw [hf, runProg, runProgGen]
            have hstep1' : runProgGen (fun _ q => some (A q, ())) () (stepB x.length) (enumStepProg p)
                (pairWord x (pairWord w (pairWord (unary a) (unary b)))) = _ := hstep1
            rw [hstep1']; simp only [fstWord_pairWord, headBit, hcar, ↓reduceIte, sndWord_pairWord, hw']
            rw [hcnt1]; split <;> simp
        | succ r' =>
            -- Non-last iteration: `i + 1 < 2 ^ m`, so `carry = false` and `w' = natToFixedWord m (i + 1)`!
            have hcar : (incFixedWord w).1 = false := by
              by_cases hc : (incFixedWord w).1 = true
              · simp only [hc, ↓reduceIte] at hinc; omega
              · exact Bool.eq_false_iff.mpr hc
            have hw' : (incFixedWord w).2 = natToFixedWord m (i + 1) := by
              simp only [hcar, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hinc
              have hlen : (incFixedWord w).2.length = m := by rw [incFixedWord_length, hw]
              rw [← hlen, ← hinc]; exact natToFixedWord_bitsToNat.symm
            let accBit := (runProg A (T x.length) p (pairWord x w)).accepts
            let a' := if accBit then a + 1 else a
            have ha' : a' + (r' + 1) ≤ 2 ^ m := by dsimp [a']; split <;> omega
            have hrec := ih (by omega) (by omega) a' (b + 1) ha' (by omega)
            obtain ⟨s2, qs2, hs2, hstep2⟩ := hrec
            have hi_eq : 2 ^ m - (r' + 1) = i + 1 := by omega
            rw [hi_eq] at hstep2
            have hfuel : (r' + 2) * (stepB x.length + 1) = ((r' + 1) * (stepB x.length + 1) + stepB x.length) + 1 := by
              ring
            have hcnt_split : ((List.range (r' + 2)).filter (fun k =>
                (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + k)))).accepts)).length =
                (if accBit then 1 else 0) + ((List.range (r' + 1)).filter (fun k =>
                (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + 1 + k)))).accepts)).length := by
              rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
              have hfun : (fun k => (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + (k + 1))))).accepts) =
                  (fun k => (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + 1 + k)))).accepts) := by
                funext k; rw [show i + (k + 1) = i + 1 + k by omega]
              have hzero : i + 0 = i := Nat.add_zero i
              rw [hzero]
              dsimp only [accBit, w]
              by_cases hc : (runProg A (T x.length) p (pairWord x (natToFixedWord m i))).accepts = true
              · simp [hc, List.length_map, Function.comp_def, hfun]; omega
              · simp [hc, List.length_map, Function.comp_def, hfun]
            have ha_eq : a' + ((List.range (r' + 1)).filter (fun k =>
                (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + 1 + k)))).accepts)).length =
                a + ((List.range (r' + 2)).filter (fun k =>
                (runProg A (T x.length) p (pairWord x (natToFixedWord m (i + k)))).accepts)).length := by
              rw [hcnt_split]; dsimp only [a']; split <;> omega
            have hb_eq : b + 1 + (r' + 1) = b + (r' + 2) := by omega
            have hstep_sum : s1 + s2 + 1 ≤ (r' + 2) * (stepB x.length + 1) := by nlinarith
            refine ⟨s1 + s2 + 1, qs1 ++ qs2, hstep_sum, ?_⟩
            rw [hfuel, runProg, runProgGen]
            have hstep1_mono := runProg_fuel_mono A
              (show stepB x.length ≤ (r' + 1) * (stepB x.length + 1) + stepB x.length by omega)
              (enumStepProg p) _ (by rw [hstep1]; rfl)
            rw [hstep1] at hstep1_mono
            change runProgGen (fun _ q => some (A q, ())) ()
              ((r' + 1) * (stepB x.length + 1) + stepB x.length) (enumStepProg p) _ = _ at hstep1_mono
            rw [hstep1_mono]
            simp only [fstWord_pairWord, headBit, hcar, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, hw']
            have hrem_ge : (r' + 1) * (stepB x.length + 1) ≤
                (r' + 1) * (stepB x.length + 1) + stepB x.length - s1 := by omega
            have hstep2_mono := runProg_fuel_mono A hrem_ge (.loop (enumStepProg p)) _ (by rw [hstep2]; rfl)
            rw [hstep2] at hstep2_mono
            change runProgGen (fun _ q => some (A q, ())) ()
              ((r' + 1) * (stepB x.length + 1) + stepB x.length - s1) (.loop (enumStepProg p)) _ = _ at hstep2_mono
            rw [hstep2_mono]
            simp only [ha_eq, hb_eq]; rfl
  -- Assemble `initState`, `hLoop (2 ^ m)`, and projection!
  have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  obtain ⟨sl, qsl, hsl, hloop_res⟩ := hLoop (2 ^ m) h2pos le_rfl 0 0 (by omega) (by omega)
  have hzero_sub : 2 ^ m - 2 ^ m = 0 := Nat.sub_self _
  have hnat0 : natToFixedWord m 0 = List.replicate m false := by
    induction m with
    | zero => rfl
    | succ k ih => simp [natToFixedWord, List.replicate_succ, ih]
  rw [hzero_sub, hnat0] at hloop_res
  have hcnt_eq : ((List.range (2 ^ m)).filter (fun k =>
      (runProg A (T x.length) p (pairWord x (natToFixedWord m (0 + k)))).accepts)).length =
      acceptWitnessCount A p x m (T x.length) := by
    simpa [Nat.zero_add, acceptWitnessCount] using
      count_finToWord_eq_allWords m (fun w => (runProg A (T x.length) p (pairWord x w)).accepts)
  rw [hcnt_eq, Nat.zero_add, Nat.zero_add] at hloop_res
  -- Init run
  obtain ⟨si, hsi, hri⟩ := hTinit A x
  have hle_i : Tinit x.length ≤ polyVal cQ dQ x.length :=
    le_trans (by simp only [Qraw]; omega) (hcQ x.length)
  have hri' : runProg A (polyVal cQ dQ x.length)
      (.pair (.prim .id) (.pair (.seq (polyUnaryProg cw dw) (.prim .zerosOfLen)) (constProg (pairWord [] [])))) x =
      ⟨some (pairWord x (pairWord (List.replicate m false) (pairWord (unary 0) (unary 0)))), si, [], ()⟩ := by
    have hm := runProg_fuel_mono A hle_i _ x (by rw [hri]; rfl)
    rw [hri] at hm; simpa [evalPrim, unary, constProg, m] using hm
  -- Final projection run
  let finalSt := pairWord x (pairWord (List.replicate m false)
    (pairWord (unary (acceptWitnessCount A p x m (T x.length))) (unary (2 ^ m))))
  have hfinal_len : finalSt.length ≤ S x.length := by
    have hcnt_le := acceptWitnessCount_le_two_pow A p x m (T x.length)
    simp only [finalSt, pairWord_length, List.length_replicate, unary_length, S]
    dsimp only [m] at hcnt_le ⊢
    omega
  obtain ⟨sp, hsp, hrp⟩ := hTproj A finalSt
  have hle_p : Tproj finalSt.length ≤ polyVal cQ dQ (S x.length) :=
    le_trans (by simp only [Qraw]; omega) (le_trans (hcQ finalSt.length) (polyVal_mono cQ dQ hfinal_len))
  have hrp' : runProg A (polyVal cQ dQ (S x.length)) (.seq (.prim .snd) (.prim .snd)) finalSt =
      ⟨some (pairWord (unary (acceptWitnessCount A p x m (T x.length))) (unary (2 ^ m))), sp, [], ()⟩ := by
    have hm := runProg_fuel_mono A hle_p _ finalSt (by rw [hrp]; rfl)
    rw [hrp] at hm; simpa [evalPrim, finalSt] using hm
  have hseq1 := runProg_seq hri' hloop_res
    (fuel := polyVal cQ dQ x.length + 2 ^ m * (stepB x.length + 1) + 2) (by omega)
  have hseq2 := runProg_seq hseq1 hrp' (fuel := TE x.length) (by
    have h1 : 2 ^ m * (stepB x.length + 1) ≤ (2 ^ m + 2) * (stepB x.length + 1) := by nlinarith
    simp only [TE]
    dsimp only [m] at h1 hsl ⊢
    omega)
  exact ⟨_, _, by simpa [enumCountBothProg, m] using hseq2⟩

/-- `NP^A ⊆ EXP^A`. -/
theorem inNP_sub_inEXP (A : Oracle) {L : Lang} (hL : InNP A L) : InEXP A L := by
  rcases hL with ⟨p, cw, dw, T, hTp, htot, hiff⟩
  obtain ⟨TE, hTEp, hTE⟩ := runProg_enumCountBothProg A p cw dw T hTp htot
  let dec : OracleProg := .seq (enumCountBothProg p cw dw) (.prim .fst)
  have hTE' : ExpBound (fun n => 2 * TE n + 4 * 2 ^ polyVal cw dw n + 20) := by
    rcases hTEp with ⟨pE, hpEp, hleE⟩
    refine ⟨fun n => pE n + polyVal cw dw n + 10,
      polyBound_add (polyBound_add hpEp (polyBound_polyVal cw dw)) (polyBound_const 10), fun n => ?_⟩
    have h1 := hleE n
    have h2 : 2 ^ pE n ≤ 2 ^ (pE n + polyVal cw dw n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h3 : 2 ^ polyVal cw dw n ≤ 2 ^ (pE n + polyVal cw dw n) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h4 : 1 ≤ 2 ^ (pE n + polyVal cw dw n) := Nat.one_le_pow _ _ (by omega)
    have h5 : 2 ^ (pE n + polyVal cw dw n + 10) = 2 ^ (pE n + polyVal cw dw n) * 1024 := by
      rw [Nat.pow_add]
    dsimp only
    omega
  refine ⟨dec, fun n => 2 * TE n + 4 * 2 ^ polyVal cw dw n + 20, hTE', fun x => ?_⟩
  obtain ⟨s, qs, hr⟩ := hTE x
  have hs_le : s ≤ TE x.length := by
    have hb := (runProgGen_bounded (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cw dw) x).1
    rw [show runProgGen (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cw dw) x =
      runProg A (TE x.length) (enumCountBothProg p cw dw) x from rfl, hr] at hb; exact hb
  have hcnt_le := acceptWitnessCount_le_two_pow A p x (polyVal cw dw x.length) (T x.length)
  have hfst := runProg_prim A .fst
    (pairWord (unary (acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)))
      (unary (2 ^ polyVal cw dw x.length)))
    (4 * 2 ^ polyVal cw dw x.length + 10)
    (by simp [primCost, evalPrim, pairWord_length, unary_length]; omega)
  have hseq := runProg_seq hr hfst (fuel := 2 * TE x.length + 4 * 2 ^ polyVal cw dw x.length + 20) (by omega)
  refine ⟨_, _, _, by simpa [dec] using hseq, ?_⟩
  simp only [evalPrim, fstWord_pairWord, headBit_unary]
  apply Bool.eq_iff_iff.mpr; simp [hiff x]

/-- `⊕P^A ⊆ EXP^A`. -/
theorem inParityP_sub_inEXP (A : Oracle) {L : Lang} (hL : InParityP A L) : InEXP A L := by
  rcases hL with ⟨p, cw, dw, T, hTp, htot, hpar⟩
  obtain ⟨TE, hTEp, hTE⟩ := runProg_enumCountBothProg A p cw dw T hTp htot
  let dec : OracleProg := .seq (.seq (enumCountBothProg p cw dw) (.prim .fst)) (.prim .unaryToBin)
  have hTE' : ExpBound (fun n => 2 * TE n + 8 * 2 ^ polyVal cw dw n + 40) := by
    rcases hTEp with ⟨pE, hpEp, hleE⟩
    refine ⟨fun n => pE n + polyVal cw dw n + 10,
      polyBound_add (polyBound_add hpEp (polyBound_polyVal cw dw)) (polyBound_const 10), fun n => ?_⟩
    have h1 := hleE n
    have h2 : 2 ^ pE n ≤ 2 ^ (pE n + polyVal cw dw n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h3 : 2 ^ polyVal cw dw n ≤ 2 ^ (pE n + polyVal cw dw n) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h4 : 1 ≤ 2 ^ (pE n + polyVal cw dw n) := Nat.one_le_pow _ _ (by omega)
    have h5 : 2 ^ (pE n + polyVal cw dw n + 10) = 2 ^ (pE n + polyVal cw dw n) * 1024 := by
      rw [Nat.pow_add]
    dsimp only
    omega
  refine ⟨dec, fun n => 2 * TE n + 8 * 2 ^ polyVal cw dw n + 40, hTE', fun x => ?_⟩
  obtain ⟨s, qs, hr⟩ := hTE x
  have hs_le : s ≤ TE x.length := by
    have hb := (runProgGen_bounded (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cw dw) x).1
    rw [show runProgGen (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cw dw) x =
      runProg A (TE x.length) (enumCountBothProg p cw dw) x from rfl, hr] at hb; exact hb
  have hcnt_le := acceptWitnessCount_le_two_pow A p x (polyVal cw dw x.length) (T x.length)
  have hfst := runProg_prim A .fst
    (pairWord (unary (acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)))
      (unary (2 ^ polyVal cw dw x.length)))
    (4 * 2 ^ polyVal cw dw x.length + 10)
    (by simp [primCost, evalPrim, pairWord_length, unary_length]; omega)
  have hseq1 := runProg_seq hr hfst (fuel := 2 * TE x.length + 4 * 2 ^ polyVal cw dw x.length + 15) (by omega)
  have hbin := runProg_prim A .unaryToBin (unary (acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)))
    (2 * 2 ^ polyVal cw dw x.length + 10)
    (by simp only [primCost, evalPrim, unary_length]
        have := natToBits_length_le (acceptWitnessCount A p x (polyVal cw dw x.length) (T x.length)); omega)
  have hseq2 := runProg_seq (by simpa [evalPrim] using hseq1) hbin
    (fuel := 2 * TE x.length + 8 * 2 ^ polyVal cw dw x.length + 40)
    (by simp only [primCost, evalPrim, pairWord_length, fstWord_pairWord, unary_length]; omega)
  refine ⟨_, _, _, by simpa [dec] using hseq2, ?_⟩
  simp only [evalPrim, unary_length, headBit_natToBits, hpar x, parityEval]

/-- `BPP^A ⊆ EXP^A`. -/
theorem inBPP_sub_inEXP (A : Oracle) {L : Lang} (hL : InBPP A L) : InEXP A L := by
  rcases hL with ⟨p, cr, dr, T, hTp, htot, hno, hyes⟩
  obtain ⟨TE, hTEp, hTE⟩ := runProg_enumCountBothProg A p cr dr T hTp htot
  let dec : OracleProg := .seq (enumCountBothProg p cr dr) (.prim .geTwoThirds)
  have hTE' : ExpBound (fun n => 2 * TE n + 4 * 2 ^ polyVal cr dr n + 20) := by
    rcases hTEp with ⟨pE, hpEp, hleE⟩
    refine ⟨fun n => pE n + polyVal cr dr n + 10,
      polyBound_add (polyBound_add hpEp (polyBound_polyVal cr dr)) (polyBound_const 10), fun n => ?_⟩
    have h1 := hleE n
    have h2 : 2 ^ pE n ≤ 2 ^ (pE n + polyVal cr dr n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h3 : 2 ^ polyVal cr dr n ≤ 2 ^ (pE n + polyVal cr dr n) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h4 : 1 ≤ 2 ^ (pE n + polyVal cr dr n) := Nat.one_le_pow _ _ (by omega)
    have h5 : 2 ^ (pE n + polyVal cr dr n + 10) = 2 ^ (pE n + polyVal cr dr n) * 1024 := by
      rw [Nat.pow_add]
    dsimp only
    omega
  refine ⟨dec, fun n => 2 * TE n + 4 * 2 ^ polyVal cr dr n + 20, hTE', fun x => ?_⟩
  obtain ⟨s, qs, hr⟩ := hTE x
  have hs_le : s ≤ TE x.length := by
    have hb := (runProgGen_bounded (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cr dr) x).1
    rw [show runProgGen (fun _ q => some (A q, ())) () (TE x.length) (enumCountBothProg p cr dr) x =
      runProg A (TE x.length) (enumCountBothProg p cr dr) x from rfl, hr] at hb; exact hb
  have hcnt_le := acceptWitnessCount_le_two_pow A p x (polyVal cr dr x.length) (T x.length)
  have hcmp := runProg_prim A .geTwoThirds
    (pairWord (unary (acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length)))
      (unary (2 ^ polyVal cr dr x.length)))
    (4 * 2 ^ polyVal cr dr x.length + 10)
    (by simp [primCost, evalPrim, pairWord_length, unary_length]; omega)
  have hseq := runProg_seq hr hcmp (fuel := 2 * TE x.length + 4 * 2 ^ polyVal cr dr x.length + 20) (by omega)
  refine ⟨_, _, _, by simpa [dec] using hseq, ?_⟩
  simp only [evalPrim, fstWord_pairWord, sndWord_pairWord, unary_length, headBit]
  have hpos : 0 < 2 ^ polyVal cr dr x.length := Nat.pow_pos (by omega)
  cases hLx : L x with
  | true => simp [hyes x hLx]
  | false =>
      have h0 := hno x hLx
      simp only [decide_eq_false_iff_not]; omega

/-- Counting helper for splitting a `(m + m)`-bit random tape into two independent `m`-bit halves. -/
theorem count_two_halves (m : Nat) (P : Word → Bool) :
    ((allWords (m + m)).filter (fun w => P (w.take m) || P (w.drop m))).length =
      ((allWords m).filter P).length * 2 ^ m +
        (2 ^ m - ((allWords m).filter P).length) * ((allWords m).filter P).length := by
  have hgen : ∀ a b : Nat, ∀ Q : Word → Word → Bool,
      ((allWords (a + b)).filter (fun w => Q (w.take a) (w.drop a))).length =
        ((allWords a).map (fun u => ((allWords b).filter (fun v => Q u v)).length)).sum := by
    intro a
    induction a with
    | zero =>
        intro b Q
        simp [allWords]
    | succ a iha =>
        intro b Q
        have hadd : a + 1 + b = (a + b) + 1 := by omega
        rw [hadd]
        simp only [allWords, List.filter_append, List.length_append, List.filter_map,
          List.length_map, List.map_append, List.sum_append, List.map_map, Function.comp_def]
        exact congrArg₂ (· + ·) (iha b (fun u v => Q (false :: u) v))
          (iha b (fun u v => Q (true :: u) v))
  rw [hgen m m (fun u v => P u || P v)]
  -- Each `u` with `P u = true` contributes `2 ^ m`; each `u` with `P u = false` contributes `c`.
  let c := ((allWords m).filter P).length
  have hsum : ∀ (l : List Word),
      (l.map (fun u => ((allWords m).filter (fun v => P u || P v)).length)).sum =
        (l.filter P).length * 2 ^ m + (l.length - (l.filter P).length) * c := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
        cases hPu : P u with
        | true =>
            have hall : ((allWords m).filter (fun v => true || P v)).length = 2 ^ m := by
              simp [allWords_length]
            have hle : (us.filter P).length ≤ us.length := List.length_filter_le _ _
            simp only [List.map_cons, List.sum_cons, hPu, hall, List.filter_cons_of_pos,
              List.length_cons, ih]
            have hsub : us.length + 1 - ((us.filter P).length + 1) = us.length - (us.filter P).length := by omega
            rw [hsub]; ring
        | false =>
            have hall : ((allWords m).filter (fun v => false || P v)).length = c := by simp [c]
            have hle : (us.filter P).length ≤ us.length := List.length_filter_le _ _
            simp only [List.map_cons, List.sum_cons, hPu, hall, List.filter_cons_of_neg,
              Bool.false_eq_true, not_false_eq_true, List.length_cons, ih]
            have hsub : us.length + 1 - (us.filter P).length = (us.length - (us.filter P).length) + 1 := by omega
            rw [hsub]; ring
  simpa [allWords_length, c] using hsum (allWords m)

/-- `RP^A ⊆ BPP^A` via 2-trial independent amplification (`1 - (1/2)^2 = 3/4 ≥ 2/3`). -/
theorem inRP_sub_inBPP (A : Oracle) {L : Lang} (hL : InRP A L) : InBPP A L := by
  rcases hL with ⟨p, cr, dr, T, hTp, htot, hno, hyes⟩
  obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hTp
  let getX : OracleProg := .prim .fst
  let getR : OracleProg := .prim .snd
  let getM : OracleProg := .seq getX (polyUnaryProg cr dr)
  let r1 : OracleProg := .seq (.pair getM getR) (.prim .takeUnary)
  let r2 : OracleProg := .seq (.pair getM getR) (.prim .dropUnary)
  let arg1 : OracleProg := .pair getX r1
  let arg2 : OracleProg := .pair getX r2
  let amp : OracleProg := .ite (.seq arg1 p) (constProg [true]) (.seq arg2 p)
  have hArg1 : PolyQueryFree arg1
      (fun u => pairWord (fstWord u) ((sndWord u).take (polyVal cr dr (fstWord u).length))) := by
    simpa [arg1, r1, getX, getR, getM, evalPrim, unary_length] using
      polyQueryFree_pair (polyQueryFree_prim .fst)
        (polyQueryFree_seq (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cr dr))
          (polyQueryFree_prim .snd)) (polyQueryFree_prim .takeUnary))
  have hArg2 : PolyQueryFree arg2
      (fun u => pairWord (fstWord u) ((sndWord u).drop (polyVal cr dr (fstWord u).length))) := by
    simpa [arg2, r2, getX, getR, getM, evalPrim, unary_length] using
      polyQueryFree_pair (polyQueryFree_prim .fst)
        (polyQueryFree_seq (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cr dr))
          (polyQueryFree_prim .snd)) (polyQueryFree_prim .dropUnary))
  rcases hArg1 with ⟨T1, _, hT1p, _, _, hT1⟩
  rcases hArg2 with ⟨T2, _, hT2p, _, _, hT2⟩
  obtain ⟨c1, d1, _, hc1⟩ := polyBound_exists_mono hT1p
  obtain ⟨c2, d2, _, hc2⟩ := polyBound_exists_mono hT2p
  let inpLen : Nat → Nat := fun n => 2 * n + polyVal (2 * cr) dr n + 2
  have hinpP : PolyBound inpLen :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id)
      (polyBound_polyVal (2 * cr) dr)) (polyBound_const 2)
  let T' : Nat → Nat := fun n =>
    4 * polyVal c1 d1 (inpLen n) + 4 * polyVal c2 d2 (inpLen n) + 4 * polyVal cT dT n + inpLen n + 50
  have hT'p : PolyBound T' :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_const 4) (polyBound_comp (polyBound_polyVal c1 d1) hinpP))
      (polyBound_mul (polyBound_const 4) (polyBound_comp (polyBound_polyVal c2 d2) hinpP)))
      (polyBound_mul (polyBound_const 4) (polyBound_polyVal cT dT))) hinpP) (polyBound_const 50)
  have hrun : ∀ x ρ, ρ.length = polyVal (2 * cr) dr x.length →
      (runProg A (T' x.length) amp (pairWord x ρ)).out.isSome = true ∧
      (runProg A (T' x.length) amp (pairWord x ρ)).accepts =
        ((runProg A (T x.length) p (pairWord x (ρ.take (polyVal cr dr x.length)))).accepts ||
          (runProg A (T x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length)))).accepts) := by
    intro x ρ hρ
    have h2m : polyVal (2 * cr) dr x.length = polyVal cr dr x.length + polyVal cr dr x.length := by
      unfold polyVal; ring
    have hil : (pairWord x ρ).length = inpLen x.length := by simp [inpLen, hρ]
    obtain ⟨s1, hs1, hr1⟩ := hT1 A (pairWord x ρ)
    obtain ⟨s2, hs2, hr2⟩ := hT2 A (pairWord x ρ)
    have hle1 : T1 (pairWord x ρ).length ≤ polyVal c1 d1 (inpLen x.length) := by rw [← hil]; exact hc1 _
    have hle2 : T2 (pairWord x ρ).length ≤ polyVal c2 d2 (inpLen x.length) := by rw [← hil]; exact hc2 _
    have hs1_le : s1 ≤ polyVal c1 d1 (inpLen x.length) := le_trans hs1 hle1
    have hs2_le : s2 ≤ polyVal c2 d2 (inpLen x.length) := le_trans hs2 hle2
    have hr1' : runProg A (polyVal c1 d1 (inpLen x.length)) arg1 (pairWord x ρ) =
        ⟨some (pairWord x (ρ.take (polyVal cr dr x.length))), s1, [], ()⟩ := by
      have hm := runProg_fuel_mono A hle1 arg1 (pairWord x ρ) (by rw [hr1]; rfl)
      rw [hm, hr1]; simp
    have hr2' : runProg A (polyVal c2 d2 (inpLen x.length)) arg2 (pairWord x ρ) =
        ⟨some (pairWord x (ρ.drop (polyVal cr dr x.length))), s2, [], ()⟩ := by
      have hm := runProg_fuel_mono A hle2 arg2 (pairWord x ρ) (by rw [hr2]; rfl)
      rw [hm, hr2]; simp
    have ht1_len : (ρ.take (polyVal cr dr x.length)).length = polyVal cr dr x.length :=
      List.length_take_of_le (by omega)
    have ht2_len : (ρ.drop (polyVal cr dr x.length)).length = polyVal cr dr x.length := by
      simp [List.length_drop, hρ, h2m]
    have hok1 := htot x _ ht1_len
    have hok2 := htot x _ ht2_len
    cases hp1 : runProg A (T x.length) p (pairWord x (ρ.take (polyVal cr dr x.length))) with
    | mk o1 sp1 qp1 u1 =>
        cases o1 with
        | none => simp [hp1] at hok1
        | some y1 =>
            cases hp2 : runProg A (T x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length))) with
            | mk o2 sp2 qp2 u2 =>
                cases o2 with
                | none => simp [hp2] at hok2
                | some y2 =>
                    have hsp1 : sp1 ≤ polyVal cT dT x.length := le_trans (by
                      have hb := (runProgGen_bounded (fun _ q => some (A q, ())) () (T x.length) p
                        (pairWord x (ρ.take (polyVal cr dr x.length)))).1
                      rw [show runProgGen (fun _ q => some (A q, ())) () (T x.length) p
                        (pairWord x (ρ.take (polyVal cr dr x.length))) =
                        runProg A (T x.length) p (pairWord x (ρ.take (polyVal cr dr x.length))) from rfl, hp1] at hb
                      exact hb) (hcT x.length)
                    have hsp2 : sp2 ≤ polyVal cT dT x.length := le_trans (by
                      have hb := (runProgGen_bounded (fun _ q => some (A q, ())) () (T x.length) p
                        (pairWord x (ρ.drop (polyVal cr dr x.length)))).1
                      rw [show runProgGen (fun _ q => some (A q, ())) () (T x.length) p
                        (pairWord x (ρ.drop (polyVal cr dr x.length))) =
                        runProg A (T x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length))) from rfl, hp2] at hb
                      exact hb) (hcT x.length)
                    have hp1' : runProg A (polyVal cT dT x.length) p
                        (pairWord x (ρ.take (polyVal cr dr x.length))) = ⟨some y1, sp1, qp1, ()⟩ := by
                      rw [runProg_fuel_mono A (hcT x.length) p (pairWord x (ρ.take (polyVal cr dr x.length)))
                        (by simp [hp1]), hp1]
                    have hp2' : runProg A (polyVal cT dT x.length) p
                        (pairWord x (ρ.drop (polyVal cr dr x.length))) = ⟨some y2, sp2, qp2, ()⟩ := by
                      rw [runProg_fuel_mono A (hcT x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length)))
                        (by simp [hp2]), hp2]
                    have hseq1 := runProg_seq hr1' hp1'
                      (fuel := 2 * polyVal c1 d1 (inpLen x.length) + polyVal cT dT x.length + 2) (by omega)
                    have hseq2 := runProg_seq hr2' hp2'
                      (fuel := 2 * polyVal c2 d2 (inpLen x.length) + polyVal cT dT x.length + 2) (by omega)
                    by_cases hy1 : headBit y1 = true
                    · have hc1t := runProg_prim A (.constWord [true]) (pairWord x ρ) (inpLen x.length + 3)
                        (by simp [primCost, evalPrim, hil])
                      have hite := runProg_ite (pt := constProg [true]) (pe := .seq arg2 p)
                        hseq1 (by simpa [hy1, constProg] using hc1t) (fuel := T' x.length)
                        (by dsimp only [T']; omega)
                      simp only [amp, hite, ExecResult.accepts, evalPrim, Option.isSome_some, true_and]
                      rw [hy1]; rfl
                    · have hy1f : headBit y1 = false := Bool.eq_false_iff.mpr hy1
                      have hite := runProg_ite (pt := constProg [true]) (pe := .seq arg2 p)
                        hseq1 (by simpa [hy1f] using hseq2) (fuel := T' x.length)
                        (by dsimp only [T']; omega)
                      simp only [amp, hite, ExecResult.accepts, Option.isSome_some, true_and]
                      rw [hy1f]; rfl
  refine ⟨amp, 2 * cr, dr, T', hT'p, fun x ρ hρ => (hrun x ρ hρ).1, fun x hLx => ?_, fun x hLx => ?_⟩
  · have h2m : polyVal (2 * cr) dr x.length = polyVal cr dr x.length + polyVal cr dr x.length := by
      unfold polyVal; ring
    have hcnt : acceptWitnessCount A amp x (polyVal (2 * cr) dr x.length) (T' x.length) =
        acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) * 2 ^ polyVal cr dr x.length +
          (2 ^ polyVal cr dr x.length - acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length)) *
            acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) := by
      unfold acceptWitnessCount
      have hfilt : ((allWords (polyVal (2 * cr) dr x.length)).filter
          (fun ρ => (runProg A (T' x.length) amp (pairWord x ρ)).accepts)) =
          ((allWords (polyVal (2 * cr) dr x.length)).filter
            (fun ρ => (runProg A (T x.length) p (pairWord x (ρ.take (polyVal cr dr x.length)))).accepts ||
              (runProg A (T x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length)))).accepts)) := by
        apply List.filter_congr; intro ρ hρ; exact (hrun x ρ ((mem_allWords _ ρ).mp hρ)).2
      rw [hfilt, h2m]
      exact count_two_halves (polyVal cr dr x.length) (fun u => (runProg A (T x.length) p (pairWord x u)).accepts)
    rw [hcnt, hno x hLx]; simp
  · have h2m : polyVal (2 * cr) dr x.length = polyVal cr dr x.length + polyVal cr dr x.length := by
      unfold polyVal; ring
    have hcnt : acceptWitnessCount A amp x (polyVal (2 * cr) dr x.length) (T' x.length) =
        acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) * 2 ^ polyVal cr dr x.length +
          (2 ^ polyVal cr dr x.length - acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length)) *
            acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length) := by
      unfold acceptWitnessCount
      have hfilt : ((allWords (polyVal (2 * cr) dr x.length)).filter
          (fun ρ => (runProg A (T' x.length) amp (pairWord x ρ)).accepts)) =
          ((allWords (polyVal (2 * cr) dr x.length)).filter
            (fun ρ => (runProg A (T x.length) p (pairWord x (ρ.take (polyVal cr dr x.length)))).accepts ||
              (runProg A (T x.length) p (pairWord x (ρ.drop (polyVal cr dr x.length)))).accepts)) := by
        apply List.filter_congr; intro ρ hρ; exact (hrun x ρ ((mem_allWords _ ρ).mp hρ)).2
      rw [hfilt, h2m]
      exact count_two_halves (polyVal cr dr x.length) (fun u => (runProg A (T x.length) p (pairWord x u)).accepts)
    rw [hcnt, h2m, Nat.pow_add]
    have h1 := hyes x hLx
    have hle := acceptWitnessCount_le_two_pow A p x (polyVal cr dr x.length) (T x.length)
    set c := acceptWitnessCount A p x (polyVal cr dr x.length) (T x.length)
    set N := 2 ^ polyVal cr dr x.length
    have hsub : (N - c) * c + c * c = N * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    nlinarith

/-- Diagonalizing language separating `EXP^A` from `P^A`: on `pairWord (unary e) (unary k)`,
simulates `decodeProg e` on that input for `2 ^ k` steps and flips the answer bit. -/
def diagP (A : Oracle) (x : Word) : Bool :=
  match unpairWord x with
  | some (eu, ku) =>
      if isUnary eu && isUnary ku then
        !(runProg A (2 ^ ku.length) (decodeProg eu.length) x).accepts
      else false
  | none => false

/-- Relativized deterministic time hierarchy: `diagP A ∈ EXP^A \ P^A` for every oracle `A`. -/
theorem relativized_time_hierarchy_P_ne_EXP (A : Oracle) :
    InEXP A (diagP A) ∧ ¬ InP A (diagP A) := by
  constructor
  · let getEU : OracleProg := .prim .fst
    let getKU : OracleProg := .prim .snd
    let hdrOk : OracleProg :=
      .seq (.pair (.seq (.pair (.seq getEU (.prim .isUnaryOp)) (.seq getKU (.prim .isUnaryOp)))
          (.prim .andHead))
        (.seq (.pair (.prim .id) (.pair getEU getKU)) (.prim .eqPair))) (.prim .andHead)
    let simArg : OracleProg :=
      .pair getEU (.pair (.prim .id) (.seq getKU (.prim .powTwoBin)))
    let prog : OracleProg :=
      .ite hdrOk (.ite (.seq simArg .sim) (constProg [false]) (constProg [true])) (constProg [false])
    have hHdr := polyQueryFree_seq
      (polyQueryFree_pair
        (polyQueryFree_seq (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .isUnaryOp))
          (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .isUnaryOp)))
          (polyQueryFree_prim .andHead))
        (polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_prim .id)
          (polyQueryFree_pair (polyQueryFree_prim .fst) (polyQueryFree_prim .snd)))
          (polyQueryFree_prim .eqPair))) (polyQueryFree_prim .andHead)
    have hArg := polyQueryFree_pair (polyQueryFree_prim .fst)
      (polyQueryFree_pair (polyQueryFree_prim .id)
        (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .powTwoBin)))
    rcases hHdr with ⟨Th, _, hThp, _, _, hTh⟩
    rcases hArg with ⟨Ta, _, hTap, _, _, hTa⟩
    let TE : Nat → Nat := fun n => 2 * Th n + 2 * Ta n + 2 * 2 ^ n + 2 * n + 30
    have hTEp : ExpBound TE := by
      obtain ⟨c, d, _, hc⟩ := polyBound_exists_mono
        (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hThp)
          (polyBound_mul (polyBound_const 2) hTap))
          (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) (polyBound_const 30)))
      refine ⟨fun n => polyVal c d n + n + 4,
        polyBound_add (polyBound_add (polyBound_polyVal c d) polyBound_id) (polyBound_const 4),
        fun n => ?_⟩
      have h1 := hc n
      have h2 : polyVal c d n ≤ 2 ^ polyVal c d n := le_two_pow _
      have h3 : 2 ^ polyVal c d n ≤ 2 ^ (polyVal c d n + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h4 : 2 ^ n ≤ 2 ^ (polyVal c d n + n) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
      have h5 : 2 ^ (polyVal c d n + n + 4) = 2 ^ (polyVal c d n + n) * 16 := by rw [Nat.pow_add]
      simp only [TE]; omega
    refine ⟨prog, TE, hTEp, fun x => ?_⟩
    obtain ⟨sh, hsh, hrh⟩ := hTh A x
    cases hx : unpairWord x with
    | none =>
        have hne : (x == pairWord (fstWord x) (sndWord x)) = false := by
          apply beq_false_of_ne; intro heq; rw [heq, unpairWord_pairWord] at hx; cases hx
        have hc0 := runProg_prim A (.constWord [false]) x (x.length + 3) (by simp [primCost, evalPrim])
        have hrh' : runProg A (Th x.length) hdrOk x = ⟨some [false], sh, [], ()⟩ := by
          rw [hrh]; congr 2; simp [evalPrim, headBit, hne]
        have hite := runProg_ite (pt := .ite (.seq simArg .sim) (constProg [false]) (constProg [true]))
          (pe := constProg [false]) hrh' (by simpa [headBit, constProg] using hc0)
          (fuel := TE x.length) (by simp only [TE]; omega)
        exact ⟨_, _, _, by simpa [prog] using hite, by simp [diagP, hx, evalPrim, headBit]⟩
    | some p1 =>
        rcases p1 with ⟨eu, ku⟩
        have hxeq := eq_pairWord_of_unpairWord hx
        have hku_le : ku.length ≤ x.length := by rw [hxeq, pairWord_length]; omega
        by_cases hiu : (isUnary eu && isUnary ku) = true
        · have hrh' : runProg A (Th x.length) hdrOk x = ⟨some [true], sh, [], ()⟩ := by
            rw [hrh]; congr 2; simp [evalPrim, headBit, hxeq, hiu]
          obtain ⟨sa, hsa, hra⟩ := hTa A x
          let sarg := pairWord eu (pairWord x (powTwoBits ku.length))
          have hra' : runProg A (Ta x.length) simArg x = ⟨some sarg, sa, [], ()⟩ := by
            rw [hra]; congr 2; simp [evalPrim, hxeq, sarg]
          let rs := runProg A (2 ^ ku.length) (decodeProg eu.length) x
          have hsim : runProg A (2 ^ ku.length + 1) .sim sarg =
              ⟨some (rs.out.getD [false]), rs.steps + 1, rs.queries, ()⟩ := by
            simp [runProg, runProgGen, sarg, rs]
          have h2pos : 1 ≤ 2 ^ ku.length := Nat.one_le_pow _ _ (by omega)
          have h2le : 2 ^ ku.length ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hku_le
          have hseq := runProg_seq hra' hsim (fuel := 2 * Ta x.length + 2 ^ x.length + 4) (by
            have hle_m : max (Ta x.length) (sa + (2 ^ ku.length + 1)) ≤ 2 * Ta x.length + 2 ^ x.length + 2 :=
              Nat.max_le.mpr ⟨by omega, by omega⟩
            omega)
          have hacc : headBit (rs.out.getD [false]) = rs.accepts := by
            cases hro : rs.out <;> simp [ExecResult.accepts, headBit, hro]
          have hsb : rs.steps ≤ 2 ^ ku.length :=
            (runProgGen_bounded (fun _ q => some (A q, ())) () (2 ^ ku.length) _ _).1
          by_cases ha : rs.accepts = true
          · have hc0 := runProg_prim A (.constWord [false]) x (x.length + 3) (by simp [primCost, evalPrim])
            have hi2 := runProg_ite (pt := constProg [false]) (pe := constProg [true])
              hseq (by simpa [hacc, ha, constProg] using hc0)
              (fuel := 2 * Ta x.length + 2 * 2 ^ x.length + x.length + 12) (by omega)
            have hi1 := runProg_ite (pt := .ite (.seq simArg .sim) (constProg [false]) (constProg [true]))
              (pe := constProg [false]) hrh' (by simpa [headBit] using hi2)
              (fuel := TE x.length) (by simp only [TE]; omega)
            exact ⟨_, _, _, by simpa [prog] using hi1, by simp [diagP, hx, hiu, evalPrim, headBit, rs, ha]⟩
          · have haf : rs.accepts = false := Bool.eq_false_iff.mpr ha
            have hc1 := runProg_prim A (.constWord [true]) x (x.length + 3) (by simp [primCost, evalPrim])
            have hi2 := runProg_ite (pt := constProg [false]) (pe := constProg [true])
              hseq (by simpa [hacc, haf, constProg] using hc1)
              (fuel := 2 * Ta x.length + 2 * 2 ^ x.length + x.length + 12) (by omega)
            have hi1 := runProg_ite (pt := .ite (.seq simArg .sim) (constProg [false]) (constProg [true]))
              (pe := constProg [false]) hrh' (by simpa [headBit] using hi2)
              (fuel := TE x.length) (by simp only [TE]; omega)
            exact ⟨_, _, _, by simpa [prog] using hi1, by simp [diagP, hx, hiu, evalPrim, headBit, rs, haf]⟩
        · have hiuf : (isUnary eu && isUnary ku) = false := Bool.eq_false_iff.mpr hiu
          have hc0 := runProg_prim A (.constWord [false]) x (x.length + 3) (by simp [primCost, evalPrim])
          have hrh' : runProg A (Th x.length) hdrOk x = ⟨some [false], sh, [], ()⟩ := by
            rw [hrh]; congr 2; simp [evalPrim, headBit, hxeq, hiuf]
          have hite := runProg_ite (pt := .ite (.seq simArg .sim) (constProg [false]) (constProg [true]))
            (pe := constProg [false]) hrh' (by simpa [headBit, constProg] using hc0)
            (fuel := TE x.length) (by simp only [TE]; omega)
          exact ⟨_, _, _, by simpa [prog] using hite, by simp [diagP, hx, hiuf, evalPrim, headBit]⟩
  · rintro ⟨p, T, hTp, hdec⟩
    rcases hTp with ⟨c, d, hcd⟩
    let e := encodeProg p
    obtain ⟨k, hk⟩ := exists_two_pow_gt_poly c (2 * e + 3) d
    let x := pairWord (unary e) (unary k)
    have hxlen : x.length + 1 = 2 * e + 3 + k := by simp [x, pairWord_length]; omega
    have htle : T x.length ≤ 2 ^ k := by
      have h1 := hcd x.length; rw [hxlen] at h1; omega
    obtain ⟨y, s, qs, hrun, hy⟩ := hdec x
    have hmono : runProg A (2 ^ k) p x = ⟨some y, s, qs, ()⟩ := by
      rw [runProg_fuel_mono A htle p x (by simp [hrun]), hrun]
    have hdiag : diagP A x = !headBit y := by
      simp [diagP, x, e, hmono, ExecResult.accepts]
    rw [hy] at hdiag
    cases h : diagP A x <;> simp [h] at hdiag

/-! ## Section 4: Decision Trees and `GF(2)` Multilinear Polynomials -/

/-- Oracle decision tree with leaves in `α`. -/
inductive DecTree (α : Type) : Type
  | leaf (v : α)
  | branch (q : Word) (lo hi : DecTree α)

/-- Evaluates a decision tree against oracle `A`. -/
def DecTree.eval {α : Type} (A : Oracle) : DecTree α → α
  | .leaf v => v
  | .branch q lo hi => if A q then hi.eval A else lo.eval A

/-- Depth (maximum root-to-leaf query count) of a decision tree. -/
def DecTree.depth {α : Type} : DecTree α → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Every queried word in the tree has length strictly less than `B`. -/
def DecTree.queriesLt {α : Type} (B : Nat) : DecTree α → Prop
  | .leaf _ => True
  | .branch q lo hi => q.length < B ∧ lo.queriesLt B ∧ hi.queriesLt B

/-- Maps a function over the leaves of a decision tree. -/
def DecTree.map {α β : Type} (f : α → β) : DecTree α → DecTree β
  | .leaf v => .leaf (f v)
  | .branch q lo hi => .branch q (lo.map f) (hi.map f)

/-- Monadic bind (grafting) on decision trees. -/
def DecTree.bind {α β : Type} : DecTree α → (α → DecTree β) → DecTree β
  | .leaf v, k => k v
  | .branch q lo hi, k => .branch q (lo.bind k) (hi.bind k)

/-- `DecTree.eval` commutes with `DecTree.map`. -/
@[simp] theorem DecTree.eval_map {α β : Type} (A : Oracle) (f : α → β) (t : DecTree α) :
    (t.map f).eval A = f (t.eval A) := by
  induction t with
  | leaf v => rfl
  | branch q lo hi ihl ihh => simp [DecTree.map, DecTree.eval]; split <;> [exact ihh; exact ihl]

/-- `DecTree.eval` commutes with `DecTree.bind`. -/
@[simp] theorem DecTree.eval_bind {α β : Type} (A : Oracle) (t : DecTree α) (k : α → DecTree β) :
    (t.bind k).eval A = (k (t.eval A)).eval A := by
  induction t with
  | leaf v => rfl
  | branch q lo hi ihl ihh => simp [DecTree.bind, DecTree.eval]; split <;> [exact ihh; exact ihl]

/-- `DecTree.map` preserves depth. -/
@[simp] theorem DecTree.depth_map {α β : Type} (f : α → β) (t : DecTree α) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihh => simp [DecTree.map, DecTree.depth, ihl, ihh]

/-- `DecTree.map` preserves `queriesLt`. -/
theorem DecTree.queriesLt_map {α β : Type} {B : Nat} (f : α → β) {t : DecTree α}
    (h : t.queriesLt B) : (t.map f).queriesLt B := by
  induction t with
  | leaf _ => trivial
  | branch q lo hi ihl ihh => exact ⟨h.1, ihl h.2.1, ihh h.2.2⟩

/-- Step-accounting invariant on an `ExecResult Unit` decision tree: every leaf `r` at path depth
`d` satisfies `d ≤ r.steps ≤ fuel`, and every internal query has length `< fuel`. -/
def DecTree.validFor (fuel : Nat) (d : Nat) : DecTree (ExecResult Unit) → Prop
  | .leaf r => d ≤ r.steps ∧ r.steps ≤ fuel
  | .branch q lo hi => q.length < fuel ∧ lo.validFor fuel (d + 1) ∧ hi.validFor fuel (d + 1)

/-- Monotonicity of `DecTree.validFor` in the fuel bound. -/
theorem DecTree.validFor_mono {f₁ f₂ d : Nat} (hle : f₁ ≤ f₂) {t : DecTree (ExecResult Unit)}
    (h : t.validFor f₁ d) : t.validFor f₂ d := by
  induction t generalizing d with
  | leaf r => exact ⟨h.1, le_trans h.2 hle⟩
  | branch q lo hi ihl ihh => exact ⟨lt_of_lt_of_le h.1 hle, ihl h.2.1, ihh h.2.2⟩

/-- `DecTree.validFor fuel d` implies `d + t.depth ≤ fuel` and `t.queriesLt fuel`. -/
theorem DecTree.validFor_bounds {fuel d : Nat} {t : DecTree (ExecResult Unit)}
    (h : t.validFor fuel d) : d + t.depth ≤ fuel ∧ t.queriesLt fuel := by
  induction t generalizing d with
  | leaf r =>
      rcases h with ⟨h1, h2⟩
      exact ⟨by simp [DecTree.depth]; omega, trivial⟩
  | branch q lo hi ihl ihh =>
      have hl := ihl h.2.1; have hr := ihh h.2.2
      exact ⟨by simp [DecTree.depth]; omega, ⟨h.1, hl.2, hr.2⟩⟩

/-- Grafting lemma for `DecTree.validFor`. -/
theorem DecTree.validFor_bind {f₁ f₂ d : Nat} (hle : f₁ ≤ f₂) {t : DecTree (ExecResult Unit)}
    (ht : t.validFor f₁ d) {k : ExecResult Unit → DecTree (ExecResult Unit)}
    (hk : ∀ r, r.steps ≤ f₁ → ∀ d', d' ≤ r.steps → (k r).validFor f₂ d') :
    (t.bind k).validFor f₂ d := by
  induction t generalizing d with
  | leaf r => exact hk r ht.2 d ht.1
  | branch q lo hi ihl ihh =>
      exact ⟨lt_of_lt_of_le ht.1 hle, ihl ht.2.1, ihh ht.2.2⟩

/-- Lifting `validFor` across leaf-step shift `r ↦ f r` adding `base + 1` to `steps`. -/
theorem DecTree.validFor_map_shift {f₁ f₂ d base : Nat} (hsum : base + f₁ + 1 ≤ f₂)
    {t : DecTree (ExecResult Unit)} (ht : t.validFor f₁ 0)
    (hdb : d ≤ base) (f : ExecResult Unit → ExecResult Unit)
    (hf : ∀ r, (f r).steps = base + r.steps + 1) :
    (t.map f).validFor f₂ d := by
  have hgen : ∀ (t : DecTree (ExecResult Unit)) (k : Nat), t.validFor f₁ k →
      (t.map f).validFor f₂ (d + k) := by
    intro t
    induction t with
    | leaf r =>
        intro k hk
        rcases hk with ⟨hk1, hk2⟩
        simp only [DecTree.map, DecTree.validFor, hf r]
        exact ⟨by omega, by omega⟩
    | branch q lo hi ihl ihh =>
        intro k hk
        rcases hk with ⟨hq, hlo, hhi⟩
        refine ⟨by omega, ?_, ?_⟩
        · simpa [Nat.add_assoc] using ihl (k + 1) hlo
        · simpa [Nat.add_assoc] using ihh (k + 1) hhi
  simpa using hgen t 0 ht

/-- Every `fuel`-step run of an `OracleProg` compiles to a decision tree `T` satisfying
`T.validFor fuel 0` (hence depth `≤ fuel` and every query `< fuel`). -/
theorem runProg_to_decTree_valid (fuel : Nat) (p : OracleProg) (x : Word) :
    ∃ T : DecTree (ExecResult Unit), T.validFor fuel 0 ∧ ∀ A : Oracle, T.eval A = runProg A fuel p x := by
  induction fuel using Nat.strong_induction_on generalizing p x with
  | h fuel ih =>
      cases fuel with
      | zero => exact ⟨.leaf ⟨none, 0, [], ()⟩, ⟨le_rfl, le_rfl⟩,
          fun _ => by simp [DecTree.eval, runProg, runProgGen]⟩
      | succ f' =>
          cases p with
          | prim op =>
              by_cases hc : primCost op x ≤ f'
              · exact ⟨.leaf ⟨some (evalPrim op x), primCost op x, [], ()⟩,
                  ⟨Nat.zero_le _, by dsimp only; omega⟩, fun _ => by simp [DecTree.eval, runProg, runProgGen, hc]⟩
              · exact ⟨.leaf ⟨none, 0, [], ()⟩, ⟨le_rfl, Nat.zero_le _⟩,
                  fun _ => by simp [DecTree.eval, runProg, runProgGen, hc]⟩
          | query =>
              by_cases hc : x.length + 1 ≤ f'
              · refine ⟨.branch x (.leaf ⟨some [false], x.length + 1, [x], ()⟩)
                    (.leaf ⟨some [true], x.length + 1, [x], ()⟩),
                  ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩,
                    ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, fun A => ?_⟩
                cases hA : A x <;> simp [DecTree.eval, runProg, runProgGen, hc, hA]
              · exact ⟨.leaf ⟨none, 0, [], ()⟩, ⟨le_rfl, Nat.zero_le _⟩,
                  fun _ => by simp [DecTree.eval, runProg, runProgGen, hc]⟩
          | seq p₁ p₂ =>
              obtain ⟨T₁, hv₁, he₁⟩ := ih f' (by omega) p₁ x
              let k : ExecResult Unit → DecTree (ExecResult Unit) := fun r₁ =>
                match r₁.out with
                | none => .leaf r₁
                | some y =>
                    let h₂ := Classical.choose (ih (f' - r₁.steps) (by omega) p₂ y)
                    h₂.map (fun r₂ => ⟨r₂.out, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, ()⟩)
              refine ⟨T₁.bind k, DecTree.validFor_bind (by omega) hv₁ (fun r₁ hr₁ d' hd' => ?_), fun A => ?_⟩
              · dsimp only [k]
                cases ho : r₁.out with
                | none => exact ⟨hd', by omega⟩
                | some y =>
                    have hv₂ := (Classical.choose_spec (ih (f' - r₁.steps) (by omega) p₂ y)).1
                    exact DecTree.validFor_map_shift (by omega) hv₂ hd' _ (fun _ => rfl)
              · rw [DecTree.eval_bind, he₁ A]
                dsimp only [k]
                conv_rhs => rw [runProg, runProgGen]
                cases ho : (runProg A f' p₁ x).out with
                | none =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out = none := ho
                    simp [ho', DecTree.eval, runProg]
                | some y =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out = some y := ho
                    have he₂ := (Classical.choose_spec
                      (ih (f' - (runProg A f' p₁ x).steps) (by omega) p₂ y)).2 A
                    simp only [ho', DecTree.eval_map]; rw [he₂]; rfl
          | pair p₁ p₂ =>
              obtain ⟨T₁, hv₁, he₁⟩ := ih f' (by omega) p₁ x
              let k : ExecResult Unit → DecTree (ExecResult Unit) := fun r₁ =>
                match r₁.out with
                | none => .leaf r₁
                | some y₁ =>
                    let h₂ := Classical.choose (ih (f' - r₁.steps) (by omega) p₂ x)
                    h₂.map (fun r₂ => ⟨r₂.out.map (pairWord y₁), r₁.steps + r₂.steps + 1,
                      r₁.queries ++ r₂.queries, ()⟩)
              refine ⟨T₁.bind k, DecTree.validFor_bind (by omega) hv₁ (fun r₁ hr₁ d' hd' => ?_), fun A => ?_⟩
              · dsimp only [k]
                cases ho : r₁.out with
                | none => exact ⟨hd', by omega⟩
                | some y₁ =>
                    have hv₂ := (Classical.choose_spec (ih (f' - r₁.steps) (by omega) p₂ x)).1
                    exact DecTree.validFor_map_shift (by omega) hv₂ hd' _ (fun _ => rfl)
              · rw [DecTree.eval_bind, he₁ A]
                dsimp only [k]
                conv_rhs => rw [runProg, runProgGen]
                cases ho : (runProg A f' p₁ x).out with
                | none =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out = none := ho
                    simp [ho', DecTree.eval, runProg]
                | some y₁ =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out = some y₁ := ho
                    have he₂ := (Classical.choose_spec
                      (ih (f' - (runProg A f' p₁ x).steps) (by omega) p₂ x)).2 A
                    simp only [ho', DecTree.eval_map]; rw [he₂]; rfl
          | ite pc pt pe =>
              obtain ⟨Tc, hvc, hec⟩ := ih f' (by omega) pc x
              let k : ExecResult Unit → DecTree (ExecResult Unit) := fun rc =>
                match rc.out with
                | none => .leaf rc
                | some yc =>
                    let hb := Classical.choose (ih (f' - rc.steps) (by omega) (if headBit yc then pt else pe) x)
                    hb.map (fun rb => ⟨rb.out, rc.steps + rb.steps + 1, rc.queries ++ rb.queries, ()⟩)
              refine ⟨Tc.bind k, DecTree.validFor_bind (by omega) hvc (fun rc hrc d' hd' => ?_), fun A => ?_⟩
              · dsimp only [k]
                cases ho : rc.out with
                | none => exact ⟨hd', by omega⟩
                | some yc =>
                    have hvb := (Classical.choose_spec
                      (ih (f' - rc.steps) (by omega) (if headBit yc then pt else pe) x)).1
                    exact DecTree.validFor_map_shift (by omega) hvb hd' _ (fun _ => rfl)
              · rw [DecTree.eval_bind, hec A]
                dsimp only [k]
                conv_rhs => rw [runProg, runProgGen]
                cases ho : (runProg A f' pc x).out with
                | none =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' pc x).out = none := ho
                    simp [ho', DecTree.eval, runProg]
                | some yc =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' pc x).out = some yc := ho
                    have heb := (Classical.choose_spec
                      (ih (f' - (runProg A f' pc x).steps) (by omega)
                        (if headBit yc then pt else pe) x)).2 A
                    simp only [ho', DecTree.eval_map]; rw [heb]; rfl
          | loop body =>
              obtain ⟨T₁, hv₁, he₁⟩ := ih f' (by omega) body x
              let k : ExecResult Unit → DecTree (ExecResult Unit) := fun r₁ =>
                match r₁.out with
                | none => .leaf r₁
                | some y₁ =>
                    if headBit (fstWord y₁) then .leaf ⟨some (sndWord y₁), r₁.steps + 1, r₁.queries, ()⟩
                    else
                      let h₂ := Classical.choose (ih (f' - r₁.steps) (by omega) (.loop body) (sndWord y₁))
                      h₂.map (fun r₂ => ⟨r₂.out, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, ()⟩)
              refine ⟨T₁.bind k, DecTree.validFor_bind (by omega) hv₁ (fun r₁ hr₁ d' hd' => ?_), fun A => ?_⟩
              · dsimp only [k]
                cases ho : r₁.out with
                | none => exact ⟨hd', by omega⟩
                | some y₁ =>
                    by_cases hf : headBit (fstWord y₁) = true
                    · simp only [hf, ↓reduceIte, DecTree.validFor]
                      exact ⟨by omega, by omega⟩
                    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
                      have hv₂ := (Classical.choose_spec (ih (f' - r₁.steps) (by omega) (.loop body) (sndWord y₁))).1
                      exact DecTree.validFor_map_shift (f₂ := f' + 1) (base := r₁.steps) (by omega) hv₂ hd'
                        (fun r₂ => ⟨r₂.out, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, ()⟩) (fun _ => rfl)
              · rw [DecTree.eval_bind, he₁ A]
                dsimp only [k]
                conv_rhs => rw [runProg, runProgGen]
                cases ho : (runProg A f' body x).out with
                | none =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' body x).out = none := ho
                    simp [ho', DecTree.eval, runProg]
                | some y₁ =>
                    have ho' : (runProgGen (fun _ q => some (A q, ())) () f' body x).out = some y₁ := ho
                    by_cases hf : headBit (fstWord y₁) = true
                    · simp only [ho', hf, ↓reduceIte, DecTree.eval, runProg]
                    · have hff : headBit (fstWord y₁) = false := Bool.eq_false_iff.mpr hf
                      have he₂ := (Classical.choose_spec
                        (ih (f' - (runProg A f' body x).steps) (by omega) (.loop body) (sndWord y₁))).2 A
                      simp only [ho', hff, Bool.false_eq_true, ↓reduceIte, DecTree.eval_map]; rw [he₂]; rfl
          | sim =>
              by_cases hbl : bitsToNat (sndWord (sndWord x)) ≤ f'
              · obtain ⟨Ts, hvs, hes⟩ := ih (bitsToNat (sndWord (sndWord x))) (by omega)
                  (decodeProg (fstWord x).length) (fstWord (sndWord x))
                let f : ExecResult Unit → ExecResult Unit := fun rs =>
                  ⟨some (rs.out.getD [false]), rs.steps + 1, rs.queries, ()⟩
                refine ⟨Ts.map f, DecTree.validFor_map_shift (base := 0) (by omega) hvs le_rfl f
                    (fun _ => by simp [f]), fun A => ?_⟩
                simp [DecTree.eval_map, hes A, f, runProg, runProgGen, hbl]
              · exact ⟨.leaf ⟨none, 0, [], ()⟩, ⟨le_rfl, Nat.zero_le _⟩,
                  fun _ => by simp [DecTree.eval, runProg, runProgGen, hbl]⟩
          | replay =>
              by_cases hbl : bitsToNat (fstWord (sndWord (sndWord x))) ≤ f'
              · let rr := runProgGen tapeResp (sndWord (sndWord (sndWord x)))
                  (bitsToNat (fstWord (sndWord (sndWord x))))
                  (decodeProg (fstWord x).length) (fstWord (sndWord x))
                have hrr : rr.steps ≤ bitsToNat (fstWord (sndWord (sndWord x))) :=
                  (runProgGen_bounded tapeResp (sndWord (sndWord (sndWord x)))
                    (bitsToNat (fstWord (sndWord (sndWord x))))
                    (decodeProg (fstWord x).length) (fstWord (sndWord x))).1
                exact ⟨.leaf ⟨some (pairWord [rr.out.isSome]
                    (pairWord [rr.accepts] (pairWord (packWords rr.queries) rr.state))),
                    rr.steps + 1, [], ()⟩, ⟨Nat.zero_le _, by dsimp only; omega⟩,
                  fun _ => by simp [DecTree.eval, runProg, runProgGen, hbl, rr]⟩
              · exact ⟨.leaf ⟨none, 0, [], ()⟩, ⟨le_rfl, Nat.zero_le _⟩,
                  fun _ => by simp [DecTree.eval, runProg, runProgGen, hbl]⟩

/-- Decision-tree compilation of Boolean acceptance `(runProg A fuel p x).accepts`: depth at most
`fuel` and every queried string has length strictly less than `fuel`. -/
theorem runProg_to_decTree (fuel : Nat) (p : OracleProg) (x : Word) :
    ∃ T : DecTree Bool, T.depth ≤ fuel ∧ T.queriesLt fuel ∧
      ∀ A : Oracle, T.eval A = (runProg A fuel p x).accepts := by
  obtain ⟨T, hv, he⟩ := runProg_to_decTree_valid fuel p x
  obtain ⟨hd, hq⟩ := DecTree.validFor_bounds hv
  exact ⟨T.map ExecResult.accepts, by simpa using hd, DecTree.queriesLt_map _ hq,
    fun A => by simp [he A]⟩

/-! ### `GF(2)` Multilinear Polynomials and Low-Degree Representation of `⊕P^A` -/

/-- A multilinear `GF(2)` polynomial over `M` Boolean variables, represented as a formal XOR sum
of monomials `m : Finset (Fin M)`. -/
abbrev GF2Poly (M : Nat) := List (Finset (Fin M))

/-- Evaluates a single monomial `∏_{j ∈ m} x_j` on `x : Fin M → Bool`. -/
def evalMono {M : Nat} (m : Finset (Fin M)) (x : Fin M → Bool) : Bool :=
  decide (∀ j ∈ m, x j = true)

/-- Evaluates a multilinear `GF(2)` polynomial on `x : Fin M → Bool` as the XOR of its monomials. -/
def evalPoly {M : Nat} (p : GF2Poly M) (x : Fin M → Bool) : Bool :=
  p.foldl (fun acc m => Bool.xor acc (evalMono m x)) false

/-- Total degree of a `GF2Poly M`: maximum cardinality among its monomials (`0` if empty). -/
def degPoly {M : Nat} (p : GF2Poly M) : Nat :=
  p.foldl (fun acc m => max acc m.card) 0

/-- Constant-zero `GF(2)` polynomial. -/
def polyZero {M : Nat} : GF2Poly M := []

/-- Constant-one `GF(2)` polynomial (`1 = ∏_{j ∈ ∅} x_j`). -/
def polyOne {M : Nat} : GF2Poly M := [∅]

/-- Constant Boolean `GF(2)` polynomial. -/
def polyConst {M : Nat} (b : Bool) : GF2Poly M := if b then [∅] else []

/-- Single-variable `GF(2)` polynomial `x_j`. -/
def polyVar {M : Nat} (j : Fin M) : GF2Poly M := [{j}]

/-- XOR addition of `GF(2)` polynomials. -/
def polyAdd {M : Nat} (p q : GF2Poly M) : GF2Poly M := p ++ q

/-- Boolean multilinear multiplication (`x_j^2 = x_j`, so `m₁ · m₂ = m₁ ∪ m₂`). -/
def polyMul {M : Nat} (p q : GF2Poly M) : GF2Poly M :=
  p.flatMap (fun m₁ => q.map (fun m₂ => m₁ ∪ m₂))

/-- Helper for `foldl xor` shifting the initial accumulator. -/
theorem foldl_xor_init {α : Type} (f : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc a => Bool.xor acc (f a)) b =
      Bool.xor b (l.foldl (fun acc a => Bool.xor acc (f a)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, ih (Bool.xor false (f a))]
      cases b <;> cases f a <;> cases l.foldl (fun acc a => Bool.xor acc (f a)) false <;> rfl

/-- Helper for `foldl max` shifting the initial accumulator. -/
theorem foldl_max_init {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => max acc (f x)) a = max a (l.foldl (fun acc x => max acc (f x)) 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, ih (max 0 (f x))]; omega

/-- `evalPoly` of `polyConst b` is `b`. -/
@[simp] theorem evalPoly_polyConst {M : Nat} (b : Bool) (x : Fin M → Bool) :
    evalPoly (polyConst b) x = b := by
  cases b <;> simp [evalPoly, polyConst, evalMono]

/-- `degPoly` of `polyConst b` is `0`. -/
@[simp] theorem degPoly_polyConst (M : Nat) (b : Bool) : degPoly (polyConst (M := M) b) = 0 := by
  cases b <;> simp [degPoly, polyConst]

/-- `evalPoly` of `polyVar j` is `x j`. -/
@[simp] theorem evalPoly_polyVar {M : Nat} (j : Fin M) (x : Fin M → Bool) :
    evalPoly (polyVar j) x = x j := by
  simp [evalPoly, polyVar, evalMono]

/-- `degPoly` of `polyVar j` is `1`. -/
@[simp] theorem degPoly_polyVar {M : Nat} (j : Fin M) : degPoly (polyVar j) = 1 := by
  simp [degPoly, polyVar]

/-- `evalPoly` is additive (`xor`) under `polyAdd`. -/
@[simp] theorem evalPoly_polyAdd {M : Nat} (p q : GF2Poly M) (x : Fin M → Bool) :
    evalPoly (polyAdd p q) x = Bool.xor (evalPoly p x) (evalPoly q x) := by
  rw [evalPoly, polyAdd, List.foldl_append, foldl_xor_init]; rfl

/-- `degPoly` under `polyAdd` is the maximum of the two degrees. -/
@[simp] theorem degPoly_polyAdd {M : Nat} (p q : GF2Poly M) :
    degPoly (polyAdd p q) = max (degPoly p) (degPoly q) := by
  rw [degPoly, polyAdd, List.foldl_append, foldl_max_init]; rfl

/-- Monomial evaluation turns union into conjunction (`x_j^2 = x_j`). -/
@[simp] theorem evalMono_union {M : Nat} (m₁ m₂ : Finset (Fin M)) (x : Fin M → Bool) :
    evalMono (m₁ ∪ m₂) x = (evalMono m₁ x && evalMono m₂ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalMono, decide_eq_true_eq, Bool.and_eq_true, Finset.mem_union]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩,
    fun ⟨h1, h2⟩ j hj => hj.elim (h1 j) (h2 j)⟩

/-- `evalPoly` is multiplicative (`&&`) under `polyMul`. -/
@[simp] theorem evalPoly_polyMul {M : Nat} (p q : GF2Poly M) (x : Fin M → Bool) :
    evalPoly (polyMul p q) x = (evalPoly p x && evalPoly q x) := by
  have hsingle : ∀ (m₁ : Finset (Fin M)) (q : GF2Poly M),
      evalPoly (q.map (fun m₂ => m₁ ∪ m₂)) x = (evalMono m₁ x && evalPoly q x) := by
    intro m₁ q
    induction q with
    | nil => simp [evalPoly]
    | cons m₂ qs ih =>
        rw [List.map_cons, evalPoly, List.foldl_cons, Bool.false_xor, foldl_xor_init, evalMono_union]
        rw [show (qs.map (fun m₂ => m₁ ∪ m₂)).foldl (fun acc m => Bool.xor acc (evalMono m x)) false =
          evalPoly (qs.map (fun m₂ => m₁ ∪ m₂)) x from rfl, ih]
        conv_rhs => rw [evalPoly, List.foldl_cons, Bool.false_xor, foldl_xor_init]
        dsimp only [evalPoly]
        cases evalMono m₁ x <;> cases evalMono m₂ x <;>
          cases qs.foldl (fun acc m => Bool.xor acc (evalMono m x)) false <;> rfl
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons m₁ ps ih =>
      simp only [polyMul, List.flatMap_cons]
      have hadd := evalPoly_polyAdd (q.map (fun m₂ => m₁ ∪ m₂))
        (ps.flatMap (fun m => q.map (fun m₂ => m ∪ m₂))) x
      rw [show polyAdd (q.map (fun m₂ => m₁ ∪ m₂)) (ps.flatMap (fun m => q.map (fun m₂ => m ∪ m₂))) =
        q.map (fun m₂ => m₁ ∪ m₂) ++ ps.flatMap (fun m => q.map (fun m₂ => m ∪ m₂)) from rfl] at hadd
      rw [hadd, hsingle]
      rw [show ps.flatMap (fun m => q.map (fun m₂ => m ∪ m₂)) = polyMul ps q from rfl, ih]
      conv_rhs => rw [evalPoly, List.foldl_cons, Bool.false_xor, foldl_xor_init]
      dsimp only [evalPoly]
      cases evalMono m₁ x <;> cases q.foldl (fun acc m => Bool.xor acc (evalMono m x)) false <;>
        cases ps.foldl (fun acc m => Bool.xor acc (evalMono m x)) false <;> rfl

/-- Every monomial `m ∈ p` has `m.card ≤ degPoly p`. -/
theorem card_le_degPoly {M : Nat} {p : GF2Poly M} {m : Finset (Fin M)} (hm : m ∈ p) :
    m.card ≤ degPoly p := by
  induction p with
  | nil => simp at hm
  | cons hd tl ih =>
      rw [degPoly, List.foldl_cons, Nat.zero_max, foldl_max_init]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)

/-- Conversely, if every monomial `m ∈ p` has `m.card ≤ d`, then `degPoly p ≤ d`. -/
theorem degPoly_le_of_forall {M : Nat} {p : GF2Poly M} {d : Nat}
    (h : ∀ m ∈ p, m.card ≤ d) : degPoly p ≤ d := by
  induction p with
  | nil => simp [degPoly]
  | cons hd tl ih =>
      rw [degPoly, List.foldl_cons, Nat.zero_max, foldl_max_init]
      exact max_le (h hd (by simp)) (ih fun m hm => h m (by simp [hm]))

/-- Degree subadditivity of `polyMul`: `degPoly (polyMul p q) ≤ degPoly p + degPoly q`. -/
theorem degPoly_polyMul_le {M : Nat} (p q : GF2Poly M) :
    degPoly (polyMul p q) ≤ degPoly p + degPoly q := by
  apply degPoly_le_of_forall
  intro m hm
  simp only [polyMul, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  calc (m₁ ∪ m₂).card ≤ m₁.card + m₂.card := Finset.card_union_le m₁ m₂
    _ ≤ degPoly p + degPoly q := Nat.add_le_add (card_le_degPoly hm₁) (card_le_degPoly hm₂)

/-- Decision tree to `GF(2)` polynomial compilation: if every queried word `q` with `q.length < B`
is represented by a `GF2Poly M` of degree `≤ D`, then every `DecTree Bool` of depth `≤ d`
querying only words of length `< B` is represented by a `GF2Poly M` of degree `≤ d * D`. -/
theorem decTree_to_gf2Poly {M B D : Nat} (oracleOf : (Fin M → Bool) → Oracle)
    (hquery : ∀ q : Word, q.length < B →
      ∃ P : GF2Poly M, degPoly P ≤ D ∧ ∀ x : Fin M → Bool, evalPoly P x = oracleOf x q)
    (T : DecTree Bool) (hQ : T.queriesLt B) :
    ∃ P : GF2Poly M, degPoly P ≤ T.depth * D ∧
      ∀ x : Fin M → Bool, evalPoly P x = T.eval (oracleOf x) := by
  induction T with
  | leaf b =>
      exact ⟨polyConst b, by rw [degPoly_polyConst]; exact Nat.zero_le _,
        fun x => by simp [DecTree.eval]⟩
  | branch q lo hi ihl ihh =>
      obtain ⟨Pq, hPq_deg, hPq_eval⟩ := hquery q hQ.1
      obtain ⟨Plo, hPlo_deg, hPlo_eval⟩ := ihl hQ.2.1
      obtain ⟨Phi, hPhi_deg, hPhi_eval⟩ := ihh hQ.2.2
      let P := polyAdd Plo (polyMul Pq (polyAdd Phi Plo))
      refine ⟨P, ?_, fun x => ?_⟩
      · have hdeg : degPoly P ≤ max (degPoly Plo) (degPoly Pq + max (degPoly Phi) (degPoly Plo)) := by
          simp only [P, degPoly_polyAdd]
          exact max_le_max_left _ (le_trans (degPoly_polyMul_le _ _) (by simp [degPoly_polyAdd]))
        have h1 : lo.depth * D ≤ max lo.depth hi.depth * D := Nat.mul_le_mul_right D (le_max_left _ _)
        have h2 : hi.depth * D ≤ max lo.depth hi.depth * D := Nat.mul_le_mul_right D (le_max_right _ _)
        simp only [DecTree.depth, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [P, evalPoly_polyAdd, evalPoly_polyMul, hPq_eval x, hPlo_eval x, hPhi_eval x, DecTree.eval]
        cases oracleOf x q <;> cases lo.eval (oracleOf x) <;> cases hi.eval (oracleOf x) <;> rfl

/-- Summing a list of `GF2Poly M` via XOR preserves any uniform degree bound `d`. -/
theorem polySum_spec {M d : Nat} (ps : List (GF2Poly M)) (hdeg : ∀ P ∈ ps, degPoly P ≤ d) :
    let S := ps.foldl polyAdd polyZero
    degPoly S ≤ d ∧ ∀ x : Fin M → Bool,
      evalPoly S x = (((ps.filter (fun P => evalPoly P x)).length % 2) == 1) := by
  have hgen : ∀ (acc : GF2Poly M), degPoly acc ≤ d →
      degPoly (ps.foldl polyAdd acc) ≤ d ∧ ∀ x : Fin M → Bool,
        evalPoly (ps.foldl polyAdd acc) x =
          Bool.xor (evalPoly acc x) (((ps.filter (fun P => evalPoly P x)).length % 2) == 1) := by
    induction ps with
    | nil =>
        intro acc hacc
        exact ⟨hacc, fun x => by simp⟩
    | cons P rest ih =>
        intro acc hacc
        have hacc' : degPoly (polyAdd acc P) ≤ d := by
          rw [degPoly_polyAdd]; exact max_le hacc (hdeg P (by simp))
        obtain ⟨hd', hev'⟩ := ih (fun Q hQ => hdeg Q (by simp [hQ])) (polyAdd acc P) hacc'
        refine ⟨hd', fun x => ?_⟩
        rw [List.foldl_cons, hev' x, evalPoly_polyAdd]
        cases hPx : evalPoly P x with
        | false =>
            simp only [List.filter_cons, hPx, Bool.false_eq_true, ↓reduceIte]
            cases evalPoly acc x <;> cases ((rest.filter (fun Q => evalPoly Q x)).length % 2 == 1) <;> rfl
        | true =>
            simp only [List.filter_cons, hPx, ↓reduceIte, List.length_cons]
            have hmod0 : (rest.filter (fun Q => evalPoly Q x)).length % 2 = 0 ∨
                (rest.filter (fun Q => evalPoly Q x)).length % 2 = 1 :=
              Nat.mod_two_eq_zero_or_one _
            rcases hmod0 with h0 | h1
            · have h1' : ((rest.filter (fun Q => evalPoly Q x)).length + 1) % 2 = 1 := by omega
              simp only [h0, h1']; cases evalPoly acc x <;> rfl
            · have h0' : ((rest.filter (fun Q => evalPoly Q x)).length + 1) % 2 = 0 := by omega
              simp only [h0', h1]; cases evalPoly acc x <;> rfl
  obtain ⟨hd, hev⟩ := hgen polyZero (by simp [polyZero, degPoly])
  exact ⟨hd, fun x => by simpa [polyZero, evalPoly] using hev x⟩

/-- **Low-Degree `GF(2)` Representation of `⊕P^A` (`parityEval_to_gf2Poly`).**
If every oracle query of length `< t` is a `GF2Poly M` of degree `≤ D`, then `parityEval` of any
`t`-step `OracleProg` across all `2^m` witnesses is represented by a `GF2Poly M` of degree
at most `t * D`. -/
theorem parityEval_to_gf2Poly {M D : Nat} (oracleOf : (Fin M → Bool) → Oracle)
    (p : OracleProg) (inp : Word) (m t : Nat)
    (hquery : ∀ q : Word, q.length < t →
      ∃ P : GF2Poly M, degPoly P ≤ D ∧ ∀ x : Fin M → Bool, evalPoly P x = oracleOf x q) :
    ∃ P : GF2Poly M, degPoly P ≤ t * D ∧
      ∀ x : Fin M → Bool, evalPoly P x = parityEval (oracleOf x) p inp m t := by
  have hbranch : ∀ w : Word,
      ∃ P : GF2Poly M, degPoly P ≤ t * D ∧
        ∀ x : Fin M → Bool, evalPoly P x = (runProg (oracleOf x) t p (pairWord inp w)).accepts := by
    intro w
    obtain ⟨T, hTd, hTq, hTe⟩ := runProg_to_decTree t p (pairWord inp w)
    obtain ⟨P, hPd, hPe⟩ := decTree_to_gf2Poly oracleOf hquery T hTq
    exact ⟨P, le_trans hPd (Nat.mul_le_mul_right D hTd), fun x => by rw [hPe x, hTe (oracleOf x)]⟩
  let polyOf : Word → GF2Poly M := fun w => Classical.choose (hbranch w)
  let ps : List (GF2Poly M) := (allWords m).map polyOf
  have hdeg : ∀ P ∈ ps, degPoly P ≤ t * D := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨w, _, rfl⟩
    exact (Classical.choose_spec (hbranch w)).1
  obtain ⟨hd, hev⟩ := polySum_spec ps hdeg
  refine ⟨ps.foldl polyAdd polyZero, hd, fun x => ?_⟩
  rw [hev x]
  unfold parityEval acceptWitnessCount
  have hlen : (ps.filter (fun P => evalPoly P x)).length =
      ((allWords m).filter (fun w => (runProg (oracleOf x) t p (pairWord inp w)).accepts)).length := by
    simp only [ps, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro w _
    exact (Classical.choose_spec (hbranch w)).2 x
  rw [hlen]

end PNP.BBF98
