/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clocked Word-Program Model, Immunity, `a.e.` Complexity, and `i.o.` Speedup Core

This module establishes the concrete computational model and complexity-theoretic
infrastructure for Leonard Berman (1976), *"On the structure of complete sets:
Almost everywhere complexity and infinitely often speedup"*, *17th Annual IEEE
Symposium on Foundations of Computer Science (FOCS '76)*, pp. 76–80
(`doi:10.1109/sfcs.1976.22`).

## Main Components

1. **Binary Words, Pairing, Bitvectors, Bijective Dyadic Order, and Growth Bounds (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `complLang`, `boolToWord`, and
     self-delimiting `pairWord` / `unpairWord`.
   - Extendable bitvector primitives `getBitFn` / `setBitFn` with exact lookup laws.
   - Bijective length-lexicographic enumeration `wordToNat` / `natToWord` / `nextWordFn`
     satisfying `wordToNat (nextWordFn w) = wordToNat w + 1` and
     `wordToNat u ≤ wordToNat v → u.length ≤ v.length`.
   - Exact characterization of `Set.Finite` and `Set.Infinite` on `Word` via length bounds,
     and polynomial-vs.-exponential domination `exists_poly_le_two_pow`.
2. **Concrete Clocked Deterministic Word-Program Model (`Section 2`):**
   - `WordProg`: concrete deterministic word-machine AST with local bindings, bit/word
     operations, bounded iteration (`loop`), closed subroutine calls (`call`), and
     fuel-charged universal simulation (`sim`), together with prefix-free Gödel coding
     `encodeProg` / `decodeProg` (`decodeProg_encodeProg`).
   - Well-founded step-bounded evaluator `evalWP` / `evalLoop` / `evalWordProg` with
     strict remaining-fuel decrease (`evalWP_rem_lt`), exact additive fuel shift
     (`evalWP_fuel_add`), fuel monotonicity, determinism, and output-length bounds.
3. **Complexity Classes and Reducibilities (`Section 3`):**
   - Concrete `RunsIn`, `ComputesIn`, `DecidesIn`, `InDTIME`, `PolyFn`, `InP`, `InNP`,
     `InE` (`DTIME(2^{O(n)})`), and `InEXP` (`DTIME(2^{poly(n)})`), with closure laws
     and concrete `P` languages (`allFalseLang` `0^*`, `emptyLang`, `univLang`, `lenGeLang`).
   - Exact polynomial-time reducibilities `PolyManyOneRed` (`≤_m^p`), `PolyOneOneRed`
     (`≤_{1-1}^p`), `IsInjLengthIncRed` (`≤_{1-1,li}^p`), and `PolyTwoTTRed` (`≤_{2-tt}^p`),
     plus completeness predicates for `E` and `EXP`.
4. **Immunity, Almost-Everywhere Complexity, Infinitely-Often Speedup, and Tag Machine (`Section 4`):**
   - `DecidesTotal`, `IsDTIMEHardAE`, `HasIOSpeedup`, `IsPolyHardAE`, `HasPolyIOSpeedup`,
     `IsDTIMEImmune`, `IsPImmune`, and `IsPBiImmune`.
   - Exact equivalence `isPBiImmune_iff_isPolyHardAE_of_decidable` linking `P`-bi-immunity
     to almost-everywhere polynomial hardness (`a.e.` complexity vs. `i.o.` speedup).
   - Reusable clocked `WordProg` building blocks (`exp2Prog`, `ber76TagSet`,
     `ber76TagSet_inE`) for Berman's self-referential diagonalization.
-/

set_option autoImplicit false

namespace PNP.Ber76

/-! ## Section 1: Binary Words, Pairing, Bitvectors, Dyadic Enumeration, and Growth Bounds -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary strings. -/
abbrev Lang := Word → Bool

/-- Complement of a binary language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Canonical encoding of a Boolean decision output as a binary word (`true ↦ [true]`, `false ↦ []`). -/
def boolToWord (b : Bool) : Word := if b then [true] else []

/-- Decodes a binary word to a Boolean (`true` iff non-empty). -/
def wordToBool (w : Word) : Bool := !w.isEmpty

/-- `wordToBool` is a left inverse to `boolToWord`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by
  cases b <;> rfl

/-- Returns `[true]` iff `w` starts with `true`, else `[]`. -/
def headIsTrueFn : Word → Word
  | true :: _ => [true]
  | _ => []

/-- `boolToWord b` has length at most `1`. -/
theorem boolToWord_length_le (b : Bool) : (boolToWord b).length ≤ 1 := by
  cases b <;> simp [boolToWord]

/-- `boolToWord` is injective. -/
theorem boolToWord_injective : Function.Injective boolToWord := by
  intro a b h
  have := congrArg wordToBool h
  simpa using this

/-- Double complement of a language is the identity. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Self-delimiting unary prefix: `n` `true` bits terminated by a single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parses a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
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
      simp [parseUnary] at h
      rcases h with ⟨rfl, rfl⟩
      simp [unary]
    | true =>
      simp only [parseUnary, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨m, r⟩, hm, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Any word parsed by `parseUnary` strictly decreases in length for the remainder. -/
theorem parseUnary_rest_lt {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : rest.length < xs.length := by
  have hs := parseUnary_sound h
  rw [hs, List.length_append, unary_length]
  omega

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- Inverse decoder for `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  (parseUnary w).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  simp [unpairWord, pairWord, List.append_assoc]

/-- Any word decoded by `unpairWord` equals `pairWord x y`. -/
theorem unpairWord_sound {w x y : Word} (h : unpairWord w = some (x, y)) :
    w = pairWord x y := by
  unfold unpairWord at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨n, rest⟩, hp, hif⟩
  split at hif
  · next hle =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    have htake : (rest.take n).length = n := by simp [List.length_take, Nat.min_eq_left hle]
    have hs := parseUnary_sound hp
    rw [hs, pairWord, htake, List.append_assoc, List.take_append_drop]
  · cases hif

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hu := congrArg unpairWord h
  simpa using hu

/-- First component of `unpairWord`, defaulting to `[]`. -/
def fstWord (w : Word) : Word := (unpairWord w).map Prod.fst |>.getD []

/-- Second component of `unpairWord`, defaulting to `[]`. -/
def sndWord (w : Word) : Word := (unpairWord w).map Prod.snd |>.getD []

/-- `fstWord` extracts `x` from `pairWord x y`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord` extracts `y` from `pairWord x y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `fstWord w` never exceeds the length of `w`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases h : unpairWord w with
  | none => simp
  | some p =>
    have hs := unpairWord_sound h
    rw [hs, pairWord_length]
    simp; omega

/-- `sndWord w` never exceeds the length of `w`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases h : unpairWord w with
  | none => simp
  | some p =>
    have hs := unpairWord_sound h
    rw [hs, pairWord_length]
    simp; omega

/-- Bit lookup in a word, defaulting to `false` past the end. -/
def getBitFn (v : Word) (i : Nat) : Bool := v[i]?.getD false

/-- Sets bit `i` of `v` to `true`, zero-extending with `false` bits if `v.length ≤ i`. -/
def setBitFn : Word → Nat → Word
  | [], 0 => [true]
  | [], i + 1 => false :: setBitFn [] i
  | _ :: bs, 0 => true :: bs
  | b :: bs, i + 1 => b :: setBitFn bs i

/-- Exact length of `setBitFn v i` is `max v.length (i + 1)`. -/
theorem setBitFn_length (v : Word) (i : Nat) :
    (setBitFn v i).length = max v.length (i + 1) := by
  induction v generalizing i with
  | nil =>
    induction i with
    | zero => rfl
    | succ i ih => simp [setBitFn, ih]
  | cons b bs ih =>
    cases i with
    | zero => simp [setBitFn]
    | succ i => simp [setBitFn, ih]

/-- Reading bit `j` after `setBitFn v i` yields `(i == j) || getBitFn v j`. -/
theorem getBitFn_setBitFn (v : Word) (i j : Nat) :
    getBitFn (setBitFn v i) j = ((i == j) || getBitFn v j) := by
  induction v generalizing i j with
  | nil =>
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp [setBitFn, getBitFn]
    | succ i ih =>
      cases j with
      | zero => simp [setBitFn, getBitFn]
      | succ j =>
        simpa [setBitFn, getBitFn, Nat.succ_eq_add_one] using ih j
  | cons b bs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [setBitFn, getBitFn]
      | succ j => simp [setBitFn, getBitFn]
    | succ i =>
      cases j with
      | zero => simp [setBitFn, getBitFn]
      | succ j =>
        simpa [setBitFn, getBitFn, Nat.succ_eq_add_one] using ih i j

/-- Least-significant-bit-first unsigned value of a binary word. -/
def bitsVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- `bitsVal w` is strictly below `2 ^ w.length`. -/
theorem bitsVal_lt_pow (w : Word) : bitsVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Bijective length-lexicographic rank of a binary word (`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, ...). -/
def wordToNat (w : Word) : Nat := (2 ^ w.length - 1) + bitsVal w

/-- Exact successor in canonical bijective length-lexicographic order on `Word`. -/
def nextWordFn : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: nextWordFn bs

/-- `nextWordFn` increments `wordToNat` by exactly `1`. -/
theorem wordToNat_nextWordFn (w : Word) : wordToNat (nextWordFn w) = wordToNat w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp [nextWordFn, wordToNat, bitsVal]
      omega
    | true =>
      have hpow1 : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
      have hpow2 : 1 ≤ 2 ^ (nextWordFn bs).length := Nat.one_le_two_pow
      have h1 : wordToNat (false :: nextWordFn bs) = 2 * wordToNat (nextWordFn bs) + 1 := by
        simp only [wordToNat, bitsVal, List.length_cons, pow_succ, Bool.false_eq_true, ↓reduceIte]
        omega
      have h2 : wordToNat (true :: bs) = 2 * wordToNat bs + 2 := by
        simp only [wordToNat, bitsVal, List.length_cons, pow_succ, ↓reduceIte]
        omega
      rw [nextWordFn, h1, ih, h2]
      omega

/-- `nextWordFn` increases word length by at most `1`. -/
theorem nextWordFn_length_le (w : Word) : (nextWordFn w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [nextWordFn]
  | cons b bs ih =>
    cases b with
    | false => simp [nextWordFn]
    | true => simp [nextWordFn]; omega

/-- `nextWordFn` never decreases word length. -/
theorem length_le_nextWordFn (w : Word) : w.length ≤ (nextWordFn w).length := by
  induction w with
  | nil => simp [nextWordFn]
  | cons b bs ih =>
    cases b with
    | false => simp [nextWordFn]
    | true => simp [nextWordFn]; omega

/-- `wordToNat w + 1` is strictly below `2 ^ (w.length + 1)`. -/
theorem wordToNat_add_one_lt_pow (w : Word) : wordToNat w + 1 < 2 ^ (w.length + 1) := by
  have hb := bitsVal_lt_pow w
  have hp : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  simp only [wordToNat, pow_succ]
  omega

/-- `wordToNat` is strictly below `2 ^ (w.length + 1)`. -/
theorem wordToNat_lt_pow (w : Word) : wordToNat w < 2 ^ (w.length + 1) :=
  Nat.lt_of_succ_lt (wordToNat_add_one_lt_pow w)

/-- Monotonicity of word length with respect to `wordToNat`. -/
theorem length_le_of_wordToNat_le {u v : Word} (h : wordToNat u ≤ wordToNat v) :
    u.length ≤ v.length := by
  by_contra hlt
  have hvu : v.length + 1 ≤ u.length := by omega
  have hv := wordToNat_add_one_lt_pow v
  have hpow : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) hvu
  have hv2 : wordToNat v + 1 < 2 ^ u.length := Nat.lt_of_lt_of_le hv hpow
  have hpu : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
  have hu : 2 ^ u.length - 1 ≤ wordToNat u := Nat.le_add_right _ _
  omega

/-- Injectivity of `wordToNat` on `Word`. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro u v h
  have hlen : u.length = v.length :=
    Nat.le_antisymm (length_le_of_wordToNat_le (Nat.le_of_eq h))
      (length_le_of_wordToNat_le (Nat.le_of_eq h.symm))
  have hbits : bitsVal u = bitsVal v := by
    unfold wordToNat at h; rw [hlen] at h; omega
  clear h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [bitsVal] at hbits
      have hab : a = b := by
        cases a <;> cases b <;> simp at hbits ⊢ <;> omega
      subst hab
      have hbs : bitsVal as = bitsVal bs := by
        cases a <;> simp at hbits <;> omega
      exact congrArg (List.cons a) (ih hlen hbs)

/-- Canonical `n`-th binary word in bijective length-lexicographic order. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => nextWordFn (natToWord n)

/-- `wordToNat` is a left inverse to `natToWord`. -/
@[simp] theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natToWord, wordToNat_nextWordFn, ih]

/-- `natToWord` is a left inverse to `wordToNat`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w :=
  wordToNat_injective (wordToNat_natToWord (wordToNat w))

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := by
  intro a b h
  have := congrArg wordToNat h
  simpa using this

/-- Every initial segment `{k : Nat | k < n}` is finite. -/
theorem set_finite_lt (n : Nat) : {k : Nat | k < n}.Finite := by
  induction n with
  | zero =>
    have : {k : Nat | k < 0} = ∅ := by ext k; simp
    rw [this]; exact Set.finite_empty
  | succ n ih =>
    apply (ih.insert n).subset
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl heq

/-- Every set of words of length `≤ B` is finite. -/
theorem set_finite_of_length_bounded {S : Set Word} (B : Nat)
    (hB : ∀ x ∈ S, x.length ≤ B) : S.Finite := by
  have hsub : S ⊆ natToWord '' {k : Nat | k < 2 ^ (B + 1)} := by
    intro x hx
    refine ⟨wordToNat x, ?_, natToWord_wordToNat x⟩
    have hlt := wordToNat_lt_pow x
    have hpow : 2 ^ (x.length + 1) ≤ 2 ^ (B + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hB x hx) 1)
    exact Nat.lt_of_lt_of_le hlt hpow
  exact ((set_finite_lt (2 ^ (B + 1))).image natToWord).subset hsub

/-- A set of binary words is finite iff its word lengths are bounded. -/
theorem set_finite_iff_length_bounded (S : Set Word) :
    S.Finite ↔ ∃ B : Nat, ∀ x ∈ S, x.length ≤ B := by
  constructor
  · intro hfin
    refine @Set.Finite.induction_on Word (fun s _ => ∃ B : Nat, ∀ x ∈ s, x.length ≤ B)
      S hfin ⟨0, fun _ h => False.elim h⟩ ?_
    intro a s _ _ ⟨B, hB⟩
    refine ⟨max a.length B, fun x hx => ?_⟩
    rcases hx with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hB x hxs) (Nat.le_max_right _ _)
  · rintro ⟨B, hB⟩
    exact set_finite_of_length_bounded B hB

/-- A set of binary words is infinite iff it contains words of arbitrarily large length. -/
theorem set_infinite_iff_unbounded (S : Set Word) :
    S.Infinite ↔ ∀ N : Nat, ∃ x ∈ S, N ≤ x.length := by
  rw [Set.Infinite, set_finite_iff_length_bounded]
  push Not
  constructor
  · intro h N
    rcases h N with ⟨x, hx, hlt⟩
    exact ⟨x, hx, Nat.le_of_lt hlt⟩
  · intro h B
    rcases h (B + 1) with ⟨x, hx, hle⟩
    exact ⟨x, hx, by omega⟩

/-- Elementary bound `m + 1 ≤ 2 ^ m`. -/
theorem add_one_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

/-- Linear-vs.-fractional-exponential domination: for any `a` and `b > 0`,
`a * (n + 1) ≤ 2 ^ (n / b)` for all sufficiently large `n`. -/
theorem exists_lin_le_two_pow_div (a b : Nat) (hb : 0 < b) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, a * (n + 1) ≤ 2 ^ (n / b) := by
  refine ⟨4 * a * b * b + 2 * b, fun n hn => ?_⟩
  set q := n / (2 * b)
  have h2b : 0 < 2 * b := by omega
  have hq_ge : 2 * a * b ≤ q + 1 := by
    have hmul : (2 * a * b) * (2 * b) ≤ n := by
      have : 4 * a * b * b = (2 * a * b) * (2 * b) := by ring
      omega
    have hle := (Nat.le_div_iff_mul_le h2b).mpr hmul
    omega
  have hn_le : n + 1 ≤ 2 * b * (q + 1) := by
    have hdiv : n < q * (2 * b) + 2 * b := Nat.lt_div_mul_add (a := n) h2b
    have hring : q * (2 * b) + 2 * b = 2 * b * (q + 1) := by ring
    omega
  have h2q_le : 2 * q ≤ n / b := by
    have hmul : (2 * q) * b ≤ n := by
      have h1 : q * (2 * b) ≤ n := Nat.div_mul_le_self n (2 * b)
      have h2 : (2 * q) * b = q * (2 * b) := by ring
      omega
    exact (Nat.le_div_iff_mul_le hb).mpr hmul
  have hsq : (q + 1) * (q + 1) ≤ 2 ^ (2 * q) := by
    calc (q + 1) * (q + 1) ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul (add_one_le_two_pow q) (add_one_le_two_pow q)
      _ = 2 ^ (q + q) := (pow_add 2 q q).symm
      _ = 2 ^ (2 * q) := by rw [two_mul]
  calc a * (n + 1) ≤ a * (2 * b * (q + 1)) := Nat.mul_le_mul_left a hn_le
    _ = (2 * a * b) * (q + 1) := by ring
    _ ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) hq_ge
    _ ≤ 2 ^ (2 * q) := hsq
    _ ≤ 2 ^ (n / b) := Nat.pow_le_pow_right (by omega) h2q_le

/-- Polynomial-vs.-exponential domination: for all `c d`, `c * (n + 1) ^ d ≤ 2 ^ n` eventually. -/
theorem exists_poly_le_two_pow (c d : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, c * (n + 1) ^ d ≤ 2 ^ n := by
  rcases exists_lin_le_two_pow_div (c + 1) (d + 1) (Nat.succ_pos d) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have hpow1 : ((c + 1) * (n + 1)) ^ (d + 1) ≤ (2 ^ (n / (d + 1))) ^ (d + 1) :=
    Nat.pow_le_pow_left h1 (d + 1)
  have hpow2 : (2 ^ (n / (d + 1))) ^ (d + 1) ≤ 2 ^ n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self n (d + 1))
  have hbase : c * (n + 1) ^ d ≤ ((c + 1) * (n + 1)) ^ (d + 1) := by
    rw [mul_pow, pow_succ (c + 1) d, pow_succ (n + 1) d]
    have hc1 : 1 ≤ (c + 1) ^ d := Nat.one_le_pow d (c + 1) (Nat.succ_pos c)
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    calc c * (n + 1) ^ d ≤ (1 * (c + 1)) * ((n + 1) ^ d * 1) := by
          simp [Nat.mul_le_mul_right ((n + 1) ^ d) (Nat.le_succ c)]
      _ ≤ ((c + 1) ^ d * (c + 1)) * ((n + 1) ^ d * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul_left _ hn1)
  exact Nat.le_trans hbase (Nat.le_trans hpow1 hpow2)

/-- Every polynomial `c * (n + 1) ^ d` is bounded by `2 ^ (k * (n + 1))` for all `n` for some `k`. -/
theorem exists_poly_le_expLin (c d : Nat) :
    ∃ k : Nat, ∀ n : Nat, c * (n + 1) ^ d ≤ 2 ^ (k * (n + 1)) := by
  refine ⟨c + d + 1, fun n => ?_⟩
  have hc : c ≤ 2 ^ c := Nat.le_trans (Nat.le_succ c) (add_one_le_two_pow c)
  have hnd : (n + 1) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (n + 1)) ^ d :=
          Nat.pow_le_pow_left (Nat.le_trans (Nat.le_succ _) (add_one_le_two_pow (n + 1))) d
      _ = 2 ^ ((n + 1) * d) := (pow_mul 2 (n + 1) d).symm
      _ = 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm]
  calc c * (n + 1) ^ d ≤ 2 ^ c * 2 ^ (d * (n + 1)) := Nat.mul_le_mul hc hnd
    _ = 2 ^ (c + d * (n + 1)) := (pow_add 2 c _).symm
    _ ≤ 2 ^ ((c + d + 1) * (n + 1)) := by
      apply Nat.pow_le_pow_right (by omega)
      have h1 : c ≤ c * (n + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos n)
      nlinarith

/-! ## Section 2: Concrete Clocked Deterministic Word-Program Model (`WordProg`) -/

/-- Concrete deterministic word-program syntax with local bindings, bit/word primitives,
bounded iteration, closed 1-argument calls, and fuel-charged universal simulation. -/
inductive WordProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | consBit (b : Bool) (e : WordProg)
  | tail (e : WordProg)
  | headIsTrue (e : WordProg)
  | isNil (e : WordProg)
  | eqWord (e₁ e₂ : WordProg)
  | ltLen (e₁ e₂ : WordProg)
  | append (e₁ e₂ : WordProg)
  | pair (e₁ e₂ : WordProg)
  | fst (e : WordProg)
  | snd (e : WordProg)
  | isPair (e : WordProg)
  | lenZeros (e : WordProg)
  | nextWord (e : WordProg)
  | getBit (eVec eIdx : WordProg)
  | setBit (eVec eIdx : WordProg)
  | letIn (e₁ e₂ : WordProg)
  | ite (c t f : WordProg)
  | loop (eCount eInit eBody : WordProg)
  | sim (eProg eInput eBudget : WordProg)
  | call (callee arg : WordProg)
  deriving DecidableEq, Repr

/-- Prefix-free self-delimiting Gödel encoding of a `WordProg` as a binary word. -/
def encodeProg : WordProg → Word
  | .var i => unary 0 ++ unary i
  | .const w => unary 1 ++ unary w.length ++ w
  | .consBit b e => unary 2 ++ [b] ++ encodeProg e
  | .tail e => unary 3 ++ encodeProg e
  | .headIsTrue e => unary 4 ++ encodeProg e
  | .isNil e => unary 5 ++ encodeProg e
  | .eqWord e₁ e₂ => unary 6 ++ encodeProg e₁ ++ encodeProg e₂
  | .ltLen e₁ e₂ => unary 7 ++ encodeProg e₁ ++ encodeProg e₂
  | .append e₁ e₂ => unary 8 ++ encodeProg e₁ ++ encodeProg e₂
  | .pair e₁ e₂ => unary 9 ++ encodeProg e₁ ++ encodeProg e₂
  | .fst e => unary 10 ++ encodeProg e
  | .snd e => unary 11 ++ encodeProg e
  | .isPair e => unary 12 ++ encodeProg e
  | .lenZeros e => unary 13 ++ encodeProg e
  | .nextWord e => unary 14 ++ encodeProg e
  | .getBit e₁ e₂ => unary 15 ++ encodeProg e₁ ++ encodeProg e₂
  | .setBit e₁ e₂ => unary 16 ++ encodeProg e₁ ++ encodeProg e₂
  | .letIn e₁ e₂ => unary 17 ++ encodeProg e₁ ++ encodeProg e₂
  | .ite e₁ e₂ e₃ => unary 18 ++ encodeProg e₁ ++ encodeProg e₂ ++ encodeProg e₃
  | .loop e₁ e₂ e₃ => unary 19 ++ encodeProg e₁ ++ encodeProg e₂ ++ encodeProg e₃
  | .sim e₁ e₂ e₃ => unary 20 ++ encodeProg e₁ ++ encodeProg e₂ ++ encodeProg e₃
  | .call e₁ e₂ => unary 21 ++ encodeProg e₁ ++ encodeProg e₂

/-- Fuel-bounded prefix decoder for `encodeProg`. -/
def decodeProgAux : Nat → Word → Option (WordProg × Word)
  | 0, _ => none
  | fuel + 1, w =>
    match parseUnary w with
    | none => none
    | some (tag, r) =>
      match tag with
      | 0 => (parseUnary r).map fun p => (.var p.1, p.2)
      | 1 =>
        (parseUnary r).bind fun p =>
          if p.1 ≤ p.2.length then some (.const (p.2.take p.1), p.2.drop p.1) else none
      | 2 =>
        match r with
        | [] => none
        | b :: r' => (decodeProgAux fuel r').map fun p => (.consBit b p.1, p.2)
      | 3 => (decodeProgAux fuel r).map fun p => (.tail p.1, p.2)
      | 4 => (decodeProgAux fuel r).map fun p => (.headIsTrue p.1, p.2)
      | 5 => (decodeProgAux fuel r).map fun p => (.isNil p.1, p.2)
      | 6 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.eqWord p₁.1 p₂.1, p₂.2)
      | 7 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.ltLen p₁.1 p₂.1, p₂.2)
      | 8 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.append p₁.1 p₂.1, p₂.2)
      | 9 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.pair p₁.1 p₂.1, p₂.2)
      | 10 => (decodeProgAux fuel r).map fun p => (.fst p.1, p.2)
      | 11 => (decodeProgAux fuel r).map fun p => (.snd p.1, p.2)
      | 12 => (decodeProgAux fuel r).map fun p => (.isPair p.1, p.2)
      | 13 => (decodeProgAux fuel r).map fun p => (.lenZeros p.1, p.2)
      | 14 => (decodeProgAux fuel r).map fun p => (.nextWord p.1, p.2)
      | 15 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.getBit p₁.1 p₂.1, p₂.2)
      | 16 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.setBit p₁.1 p₂.1, p₂.2)
      | 17 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.letIn p₁.1 p₂.1, p₂.2)
      | 18 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).bind fun p₂ =>
            (decodeProgAux fuel p₂.2).map fun p₃ => (.ite p₁.1 p₂.1 p₃.1, p₃.2)
      | 19 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).bind fun p₂ =>
            (decodeProgAux fuel p₂.2).map fun p₃ => (.loop p₁.1 p₂.1 p₃.1, p₃.2)
      | 20 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).bind fun p₂ =>
            (decodeProgAux fuel p₂.2).map fun p₃ => (.sim p₁.1 p₂.1 p₃.1, p₃.2)
      | 21 =>
        (decodeProgAux fuel r).bind fun p₁ =>
          (decodeProgAux fuel p₁.2).map fun p₂ => (.call p₁.1 p₂.1, p₂.2)
      | _ => none

/-- Exact Gödel decoder for `WordProg`. -/
def decodeProg (w : Word) : Option WordProg :=
  match decodeProgAux w.length w with
  | some (p, []) => some p
  | _ => none

/-- Prefix correctness of `decodeProgAux` whenever `fuel ≥ (encodeProg p).length`. -/
theorem decodeProgAux_encodeProg (p : WordProg) :
    ∀ (rest : Word) (fuel : Nat), (encodeProg p).length ≤ fuel →
      decodeProgAux fuel (encodeProg p ++ rest) = some (p, rest) := by
  induction p with
  | var i =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel => simp [encodeProg, decodeProgAux, List.append_assoc]
  | const w =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel =>
      simp [encodeProg, decodeProgAux, List.append_assoc]
  | consBit b e ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel =>
      have he : (encodeProg e).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      simp [encodeProg, decodeProgAux, List.append_assoc, ih rest fuel he]
  | tail e ih | headIsTrue e ih | isNil e ih | fst e ih | snd e ih | isPair e ih
  | lenZeros e ih | nextWord e ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel =>
      have he : (encodeProg e).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      simp [encodeProg, decodeProgAux, List.append_assoc, ih rest fuel he]
  | eqWord e₁ e₂ ih₁ ih₂ | ltLen e₁ e₂ ih₁ ih₂ | append e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | getBit e₁ e₂ ih₁ ih₂ | setBit e₁ e₂ ih₁ ih₂ | letIn e₁ e₂ ih₁ ih₂ | call e₁ e₂ ih₁ ih₂ =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel =>
      have h1 : (encodeProg e₁).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      have h2 : (encodeProg e₂).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      simp [encodeProg, decodeProgAux, List.append_assoc, ih₁ (encodeProg e₂ ++ rest) fuel h1,
        ih₂ rest fuel h2]
  | ite e₁ e₂ e₃ ih₁ ih₂ ih₃ | loop e₁ e₂ e₃ ih₁ ih₂ ih₃ | sim e₁ e₂ e₃ ih₁ ih₂ ih₃ =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeProg] at hfuel
    | succ fuel =>
      have h1 : (encodeProg e₁).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      have h2 : (encodeProg e₂).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      have h3 : (encodeProg e₃).length ≤ fuel := by simp [encodeProg] at hfuel; omega
      simp [encodeProg, decodeProgAux, List.append_assoc,
        ih₁ (encodeProg e₂ ++ (encodeProg e₃ ++ rest)) fuel h1,
        ih₂ (encodeProg e₃ ++ rest) fuel h2, ih₃ rest fuel h3]

/-- `decodeProg` is a left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : WordProg) :
    decodeProg (encodeProg p) = some p := by
  have h := decodeProgAux_encodeProg p [] (encodeProg p).length (Nat.le_refl _)
  rw [List.append_nil] at h
  simp [decodeProg, h]

/-- `encodeProg` is injective. -/
theorem encodeProg_injective : Function.Injective encodeProg := by
  intro p₁ p₂ h
  have := congrArg decodeProg h
  simpa using this

mutual
/-- Concrete fuel-charged evaluator for `WordProg`, returning `some (value, remainingFuel)`. -/
def evalWP (fuel : Nat) (env : List Word) (p : WordProg) : Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match p with
    | .var i => some (env[i]?.getD [], fuel)
    | .const w =>
      if w.length ≤ fuel then some (w, fuel - w.length) else none
    | .consBit b e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) => some (b :: v, r)
    | .tail e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) => some (v.tail, r)
    | .headIsTrue e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) => some (headIsTrueFn v, r)
    | .isNil e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) => some (boolToWord v.isEmpty, r)
    | .eqWord e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := v₁.length + v₂.length
            if cost ≤ r₂ then some (boolToWord (v₁ == v₂), r₂ - cost) else none
        else none
    | .ltLen e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := v₁.length + v₂.length
            if cost ≤ r₂ then some (boolToWord (decide (v₁.length < v₂.length)), r₂ - cost) else none
        else none
    | .append e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := v₁.length + v₂.length
            if cost ≤ r₂ then some (v₁ ++ v₂, r₂ - cost) else none
        else none
    | .pair e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := 2 * v₁.length + v₂.length + 1
            if cost ≤ r₂ then some (pairWord v₁ v₂, r₂ - cost) else none
        else none
    | .fst e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) =>
        if v.length ≤ r then some (fstWord v, r - v.length) else none
    | .snd e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) =>
        if v.length ≤ r then some (sndWord v, r - v.length) else none
    | .isPair e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) =>
        if v.length ≤ r then some (boolToWord (unpairWord v).isSome, r - v.length) else none
    | .lenZeros e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) =>
        if v.length ≤ r then some (List.replicate v.length false, r - v.length) else none
    | .nextWord e =>
      match evalWP fuel env e with
      | none => none
      | some (v, r) =>
        if v.length ≤ r then some (nextWordFn v, r - v.length) else none
    | .getBit e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := v₁.length + v₂.length
            if cost ≤ r₂ then some (boolToWord (getBitFn v₁ v₂.length), r₂ - cost) else none
        else none
    | .setBit e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env e₂ with
          | none => none
          | some (v₂, r₂) =>
            let cost := v₁.length + v₂.length + 1
            if cost ≤ r₂ then some (setBitFn v₁ v₂.length, r₂ - cost) else none
        else none
    | .letIn e₁ e₂ =>
      match evalWP fuel env e₁ with
      | none => none
      | some (v₁, r₁) =>
        if _ : r₁ ≤ fuel then evalWP r₁ (v₁ :: env) e₂ else none
    | .ite c t f =>
      match evalWP fuel env c with
      | none => none
      | some (vc, rc) =>
        if _ : rc ≤ fuel then
          if vc.isEmpty then evalWP rc env f else evalWP rc env t
        else none
    | .loop eCnt eInit eBody =>
      match evalWP fuel env eCnt with
      | none => none
      | some (vCnt, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env eInit with
          | none => none
          | some (vInit, r₂) =>
            if _ : r₂ ≤ fuel then evalLoop r₂ vCnt.length env eBody vInit [] else none
        else none
    | .sim eProg eIn eBud =>
      match evalWP fuel env eProg with
      | none => none
      | some (vCode, r₁) =>
        if _ : r₁ ≤ fuel then
          match evalWP r₁ env eIn with
          | none => none
          | some (vIn, r₂) =>
            if _ : r₂ ≤ fuel then
              match evalWP r₂ env eBud with
              | none => none
              | some (vBud, r₃) =>
                if _ : r₃ ≤ fuel then
                  let cost := vCode.length + vIn.length + vBud.length + 1
                  if _ : cost ≤ r₃ then
                    match decodeProg vCode with
                    | none => some ([], r₃ - cost)
                    | some q =>
                      match evalWP vBud.length [vIn] q with
                      | none => some ([], r₃ - cost)
                      | some (out, _) => some (true :: out, r₃ - cost)
                  else none
                else none
            else none
        else none
    | .call callee arg =>
      match evalWP fuel env arg with
      | none => none
      | some (vArg, r₁) =>
        if _ : r₁ ≤ fuel then evalWP r₁ [vArg] callee else none
termination_by (fuel, 0)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Bounded loop helper for `evalWP`: executes `body` `n` times with `acc` at `var 0` and
iteration counter `0^i` at `var 1`. -/
def evalLoop (fuel : Nat) (n : Nat) (env : List Word) (body : WordProg)
    (acc cnt : Word) : Option (Word × Nat) :=
  match n with
  | 0 => some (acc, fuel)
  | n + 1 =>
    match evalWP fuel (acc :: cnt :: env) body with
    | none => none
    | some (acc', rem) =>
      if _ : rem < fuel then evalLoop rem n env body acc' (false :: cnt) else none
termination_by (fuel, 1)
decreasing_by
  all_goals omega
end

/-- Top-level clocked word-program evaluation on input `x` with step budget `fuel`. -/
def evalWordProg (p : WordProg) (x : Word) (fuel : Nat) : Option Word :=
  (evalWP fuel [x] p).map Prod.fst

/-- Mutual fuel-decrease and additive-shift invariants for `evalWP` and `evalLoop`. -/
theorem evalWP_and_loop_invariants (fuel : Nat) :
    (∀ env p v r, evalWP fuel env p = some (v, r) →
      r < fuel ∧ ∀ Δ, evalWP (fuel + Δ) env p = some (v, r + Δ)) ∧
    (∀ n env body acc cnt v r, evalLoop fuel n env body acc cnt = some (v, r) →
      r ≤ fuel ∧ ∀ Δ, evalLoop (fuel + Δ) n env body acc cnt = some (v, r + Δ)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hwp : ∀ env p v r, evalWP fuel env p = some (v, r) →
        r < fuel ∧ ∀ Δ, evalWP (fuel + Δ) env p = some (v, r + Δ) := by
      intro env p v r hev
      cases fuel with
      | zero => simp [evalWP] at hev
      | succ f =>
        have ih_wp : ∀ f' < f + 1, ∀ env' p' v' r', evalWP f' env' p' = some (v', r') →
            r' < f' ∧ ∀ Δ, evalWP (f' + Δ) env' p' = some (v', r' + Δ) :=
          fun f' hf' => (ih f' hf').1
        have ih_lp : ∀ f' < f + 1, ∀ n' env' body' acc' cnt' v' r',
            evalLoop f' n' env' body' acc' cnt' = some (v', r') →
            r' ≤ f' ∧ ∀ Δ, evalLoop (f' + Δ) n' env' body' acc' cnt' = some (v', r' + Δ) :=
          fun f' hf' => (ih f' hf').2
        cases p with
        | var i =>
          simp only [evalWP, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact ⟨Nat.lt_succ_self f, fun Δ => by rw [Nat.succ_add]; simp [evalWP]⟩
        | const w =>
          simp only [evalWP] at hev
          split at hev
          · next hle =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            refine ⟨by omega, fun Δ => ?_⟩
            rw [Nat.succ_add]; simp only [evalWP]
            have hle' : w.length ≤ f + Δ := by omega
            simp [hle', Nat.sub_add_comm hle]
          · cases hev
        | consBit b e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            exact ⟨by omega, fun Δ => by rw [Nat.succ_add]; simp [evalWP, hs1 Δ]⟩
        | tail e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            exact ⟨by omega, fun Δ => by rw [Nat.succ_add]; simp [evalWP, hs1 Δ]⟩
        | headIsTrue e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            exact ⟨by omega, fun Δ => by rw [Nat.succ_add]; simp [evalWP, hs1 Δ]⟩
        | isNil e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            exact ⟨by omega, fun Δ => by rw [Nat.succ_add]; simp [evalWP, hs1 Δ]⟩
        | eqWord e₁ e₂ | ltLen e₁ e₂ | append e₁ e₂ | pair e₁ e₂ | getBit e₁ e₂ | setBit e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e₁ v1 r1 h1
            have hr1_le : r1 ≤ f := Nat.le_of_lt hr1
            simp only [hr1_le, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env e₂ with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨v2, r2⟩
              simp only [h2] at hev
              obtain ⟨hr2, hs2⟩ := ih_wp r1 (by omega) env e₂ v2 r2 h2
              split at hev
              · next hcost =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                refine ⟨by omega, fun Δ => ?_⟩
                rw [Nat.succ_add]
                simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte, hs2 Δ]
                have hcost' := Nat.le_trans hcost (Nat.le_add_right r2 Δ)
                simp [hcost', Nat.sub_add_comm hcost]
              · cases hev
        | fst e | snd e | isPair e | lenZeros e | nextWord e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              refine ⟨by omega, fun Δ => ?_⟩
              rw [Nat.succ_add]
              simp only [evalWP, hs1 Δ]
              have hcost' : v1.length ≤ r1 + Δ := by omega
              simp [hcost', Nat.sub_add_comm hcost]
            · cases hev
        | letIn e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env e₁ v1 r1 h1
            have hr1_le : r1 ≤ f := Nat.le_of_lt hr1
            simp only [hr1_le, ↓reduceDIte] at hev
            obtain ⟨hr2, hs2⟩ := ih_wp r1 (by omega) (v1 :: env) e₂ v r hev
            refine ⟨by omega, fun Δ => ?_⟩
            rw [Nat.succ_add]
            simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte, hs2 Δ]
        | ite c t fprog =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env c with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vc, rc⟩
            simp only [h1] at hev
            obtain ⟨hrc, hsc⟩ := ih_wp f (Nat.lt_succ_self f) env c vc rc h1
            have hrc_le : rc ≤ f := Nat.le_of_lt hrc
            simp only [hrc_le, ↓reduceDIte] at hev
            cases hempty : vc.isEmpty with
            | true =>
              simp only [hempty, ↓reduceIte] at hev
              obtain ⟨hr2, hs2⟩ := ih_wp rc (by omega) env fprog v r hev
              refine ⟨by omega, fun Δ => ?_⟩
              rw [Nat.succ_add]
              simp only [evalWP, hsc Δ, show rc + Δ ≤ f + Δ by omega, ↓reduceDIte,
                hempty, ↓reduceIte, hs2 Δ]
            | false =>
              simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hev
              obtain ⟨hr2, hs2⟩ := ih_wp rc (by omega) env t v r hev
              refine ⟨by omega, fun Δ => ?_⟩
              rw [Nat.succ_add]
              simp only [evalWP, hsc Δ, show rc + Δ ≤ f + Δ by omega, ↓reduceDIte,
                hempty, Bool.false_eq_true, ↓reduceIte, hs2 Δ]
        | loop eCnt eInit eBody =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env eCnt with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vCnt, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env eCnt vCnt r1 h1
            have hr1_le : r1 ≤ f := Nat.le_of_lt hr1
            simp only [hr1_le, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env eInit with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨vInit, r2⟩
              simp only [h2] at hev
              obtain ⟨hr2, hs2⟩ := ih_wp r1 (by omega) env eInit vInit r2 h2
              have hr2_le : r2 ≤ f := by omega
              simp only [hr2_le, ↓reduceDIte] at hev
              obtain ⟨hr3, hs3⟩ := ih_lp r2 (by omega) vCnt.length env eBody vInit [] v r hev
              refine ⟨by omega, fun Δ => ?_⟩
              rw [Nat.succ_add]
              simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte,
                hs2 Δ, show r2 + Δ ≤ f + Δ by omega, hs3 Δ]
        | sim eProg eIn eBud =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env eProg with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vCode, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env eProg vCode r1 h1
            have hr1_le : r1 ≤ f := Nat.le_of_lt hr1
            simp only [hr1_le, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env eIn with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨vIn, r2⟩
              simp only [h2] at hev
              obtain ⟨hr2, hs2⟩ := ih_wp r1 (by omega) env eIn vIn r2 h2
              have hr2_le : r2 ≤ f := by omega
              simp only [hr2_le, ↓reduceDIte] at hev
              cases h3 : evalWP r2 env eBud with
              | none => simp [h3] at hev
              | some p3 =>
                rcases p3 with ⟨vBud, r3⟩
                simp only [h3] at hev
                obtain ⟨hr3, hs3⟩ := ih_wp r2 (by omega) env eBud vBud r3 h3
                have hr3_le : r3 ≤ f := by omega
                simp only [hr3_le, ↓reduceDIte] at hev
                split at hev
                · next hcost =>
                  have hsub : ∀ Δ, vCode.length + vIn.length + vBud.length + 1 ≤ r3 + Δ :=
                    fun Δ => by omega
                  have hcomm : ∀ Δ, r3 + Δ - (vCode.length + vIn.length + vBud.length + 1) =
                      r3 - (vCode.length + vIn.length + vBud.length + 1) + Δ :=
                    fun Δ => Nat.sub_add_comm hcost
                  cases hdec : decodeProg vCode with
                  | none =>
                    simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl⟩
                    refine ⟨by omega, fun Δ => ?_⟩
                    rw [Nat.succ_add]
                    simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte,
                      hs2 Δ, show r2 + Δ ≤ f + Δ by omega,
                      hs3 Δ, show r3 + Δ ≤ f + Δ by omega, hsub Δ, hdec, hcomm Δ]
                  | some q =>
                    simp only [hdec] at hev
                    cases hsim : evalWP vBud.length [vIn] q with
                    | none =>
                      simp only [hsim, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩
                      refine ⟨by omega, fun Δ => ?_⟩
                      rw [Nat.succ_add]
                      simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte,
                        hs2 Δ, show r2 + Δ ≤ f + Δ by omega,
                        hs3 Δ, show r3 + Δ ≤ f + Δ by omega, hsub Δ, hdec, hsim, hcomm Δ]
                    | some pout =>
                      rcases pout with ⟨out, rout⟩
                      simp only [hsim, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩
                      refine ⟨by omega, fun Δ => ?_⟩
                      rw [Nat.succ_add]
                      simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte,
                        hs2 Δ, show r2 + Δ ≤ f + Δ by omega,
                        hs3 Δ, show r3 + Δ ≤ f + Δ by omega, hsub Δ, hdec, hsim, hcomm Δ]
                · cases hev
        | call callee arg =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env arg with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vArg, r1⟩
            simp only [h1] at hev
            obtain ⟨hr1, hs1⟩ := ih_wp f (Nat.lt_succ_self f) env arg vArg r1 h1
            have hr1_le : r1 ≤ f := Nat.le_of_lt hr1
            simp only [hr1_le, ↓reduceDIte] at hev
            obtain ⟨hr2, hs2⟩ := ih_wp r1 (by omega) [vArg] callee v r hev
            refine ⟨by omega, fun Δ => ?_⟩
            rw [Nat.succ_add]
            simp only [evalWP, hs1 Δ, show r1 + Δ ≤ f + Δ by omega, ↓reduceDIte, hs2 Δ]
    refine ⟨hwp, ?_⟩
    intro n env body acc cnt v r hev
    cases n with
    | zero =>
      simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl fuel, fun Δ => by simp [evalLoop]⟩
    | succ n =>
      simp only [evalLoop] at hev
      cases h1 : evalWP fuel (acc :: cnt :: env) body with
      | none => simp [h1] at hev
      | some p1 =>
        rcases p1 with ⟨acc', rem⟩
        simp only [h1] at hev
        obtain ⟨hrem, hs1⟩ := hwp (acc :: cnt :: env) body acc' rem h1
        simp only [hrem, ↓reduceDIte] at hev
        obtain ⟨hr2, hs2⟩ := (ih rem hrem).2 n env body acc' (false :: cnt) v r hev
        refine ⟨by omega, fun Δ => ?_⟩
        simp only [evalLoop, hs1 Δ, show rem + Δ < fuel + Δ by omega, ↓reduceDIte, hs2 Δ]

/-- Remaining fuel strictly decreases on every successful `evalWP` evaluation. -/
theorem evalWP_rem_lt {fuel : Nat} {env : List Word} {p : WordProg} {v : Word} {r : Nat}
    (h : evalWP fuel env p = some (v, r)) : r < fuel :=
  ((evalWP_and_loop_invariants fuel).1 env p v r h).1

/-- Exact additive fuel shift for `evalWP`. -/
theorem evalWP_fuel_add {fuel : Nat} {env : List Word} {p : WordProg} {v : Word} {r : Nat}
    (h : evalWP fuel env p = some (v, r)) (Δ : Nat) :
    evalWP (fuel + Δ) env p = some (v, r + Δ) :=
  ((evalWP_and_loop_invariants fuel).1 env p v r h).2 Δ

/-- Remaining fuel never increases on `evalLoop`. -/
theorem evalLoop_rem_le {fuel n : Nat} {env : List Word} {body : WordProg}
    {acc cnt v : Word} {r : Nat}
    (h : evalLoop fuel n env body acc cnt = some (v, r)) : r ≤ fuel :=
  ((evalWP_and_loop_invariants fuel).2 n env body acc cnt v r h).1

/-- Exact additive fuel shift for `evalLoop`. -/
theorem evalLoop_fuel_add {fuel n : Nat} {env : List Word} {body : WordProg}
    {acc cnt v : Word} {r : Nat}
    (h : evalLoop fuel n env body acc cnt = some (v, r)) (Δ : Nat) :
    evalLoop (fuel + Δ) n env body acc cnt = some (v, r + Δ) :=
  ((evalWP_and_loop_invariants fuel).2 n env body acc cnt v r h).2 Δ

/-- Fuel monotonicity for `evalWP`. -/
theorem evalWP_fuel_mono {f₁ f₂ : Nat} {env : List Word} {p : WordProg} {v : Word} {r : Nat}
    (h : evalWP f₁ env p = some (v, r)) (hle : f₁ ≤ f₂) :
    evalWP f₂ env p = some (v, r + (f₂ - f₁)) := by
  have hsum : f₁ + (f₂ - f₁) = f₂ := Nat.add_sub_of_le hle
  have h' := evalWP_fuel_add h (f₂ - f₁)
  rwa [hsum] at h'

/-- Fuel monotonicity for `evalWordProg`. -/
theorem evalWordProg_fuel_mono {p : WordProg} {x v : Word} {f₁ f₂ : Nat}
    (h : evalWordProg p x f₁ = some v) (hle : f₁ ≤ f₂) :
    evalWordProg p x f₂ = some v := by
  unfold evalWordProg at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v', r⟩, hev, rfl⟩
  rw [evalWP_fuel_mono hev hle]
  rfl

/-- Determinism of `evalWordProg`: any two halting runs produce the same output word. -/
theorem evalWordProg_deterministic {p : WordProg} {x v₁ v₂ : Word} {f₁ f₂ : Nat}
    (h₁ : evalWordProg p x f₁ = some v₁) (h₂ : evalWordProg p x f₂ = some v₂) :
    v₁ = v₂ := by
  have hm₁ := evalWordProg_fuel_mono h₁ (Nat.le_max_left f₁ f₂)
  have hm₂ := evalWordProg_fuel_mono h₂ (Nat.le_max_right f₁ f₂)
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- Exact cost predicate: `evalWP` evaluates `p` in `env` to `v` using at most `cost` fuel. -/
def EvalBound (p : WordProg) (env : List Word) (v : Word) (cost : Nat) : Prop :=
  ∃ r, evalWP cost env p = some (v, r)

/-- Monotonicity of `EvalBound` in the fuel cost. -/
theorem EvalBound.mono {p : WordProg} {env : List Word} {v : Word} {c₁ c₂ : Nat}
    (h : EvalBound p env v c₁) (hle : c₁ ≤ c₂) : EvalBound p env v c₂ := by
  rcases h with ⟨r, hr⟩
  exact ⟨r + (c₂ - c₁), evalWP_fuel_mono hr hle⟩

/-- `EvalBound` implies `evalWordProg` on singleton environment `[x]`. -/
theorem EvalBound.to_evalWordProg {p : WordProg} {x v : Word} {cost : Nat}
    (h : EvalBound p [x] v cost) : evalWordProg p x cost = some v := by
  rcases h with ⟨r, hr⟩
  simp [evalWordProg, hr]

/-- `evalWordProg p x cost = some v` yields `EvalBound p [x] v cost`. -/
theorem evalBound_of_evalWordProg {p : WordProg} {x v : Word} {cost : Nat}
    (h : evalWordProg p x cost = some v) : EvalBound p [x] v cost := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v', r⟩, hr, rfl⟩
  exact ⟨r, hr⟩

/-- Maximum length of a word stored in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Every element of `env` has length at most `maxEnvLen env`. -/
theorem env_getD_length_le (env : List Word) (i : Nat) :
    (env[i]?.getD []).length ≤ maxEnvLen env := by
  induction env generalizing i with
  | nil => simp [maxEnvLen]
  | cons w ws ih =>
    cases i with
    | zero => simp [maxEnvLen]
    | succ i =>
      have h := ih i
      simp only [List.getElem?_cons_succ, maxEnvLen]
      omega

/-- Output length bound for `evalWP` and `evalLoop`: each computation increases length
by at most the fuel consumed. -/
theorem evalWP_and_loop_length_bound (fuel : Nat) :
    (∀ env p v r, evalWP fuel env p = some (v, r) →
      v.length + r ≤ maxEnvLen env + fuel) ∧
    (∀ n env body acc cnt v r, evalLoop fuel n env body acc cnt = some (v, r) →
      v.length + r ≤ max (max acc.length (cnt.length + n)) (maxEnvLen env) + fuel) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hwp : ∀ env p v r, evalWP fuel env p = some (v, r) →
        v.length + r ≤ maxEnvLen env + fuel := by
      intro env p v r hev
      cases fuel with
      | zero => simp [evalWP] at hev
      | succ f =>
        have ih_wp : ∀ f' < f + 1, ∀ env' p' v' r', evalWP f' env' p' = some (v', r') →
            v'.length + r' ≤ maxEnvLen env' + f' := fun f' hf' => (ih f' hf').1
        have ih_lp : ∀ f' < f + 1, ∀ n' env' body' acc' cnt' v' r',
            evalLoop f' n' env' body' acc' cnt' = some (v', r') →
            v'.length + r' ≤ max (max acc'.length (cnt'.length + n')) (maxEnvLen env') + f' :=
          fun f' hf' => (ih f' hf').2
        cases p with
        | var i =>
          simp only [evalWP, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩
          have := env_getD_length_le env i; omega
        | const w =>
          simp only [evalWP] at hev
          split at hev
          · next hle =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩; omega
          · cases hev
        | consBit b e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            simp; omega
        | tail e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have := ih_wp f (Nat.lt_succ_self f) env e v1 r1 h1
            have ht : v1.tail.length ≤ v1.length := by cases v1 <;> simp
            omega
        | headIsTrue e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have hr1 := evalWP_rem_lt h1
            cases v1 with
            | nil => simp [headIsTrueFn]; omega
            | cons b bs => cases b <;> simp [headIsTrueFn] <;> omega
        | isNil e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have hr1 := evalWP_rem_lt h1
            cases v1 <;> simp [boolToWord] <;> omega
        | eqWord e₁ e₂ | ltLen e₁ e₂ | getBit e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env e₂ with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨v2, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              split at hev
              · next hcost =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                refine Nat.le_trans (Nat.add_le_add_right (boolToWord_length_le _) _) ?_
                omega
              · cases hev
        | append e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env e₂ with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨v2, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              split at hev
              · next hcost =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                simp; omega
              · cases hev
        | pair e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env e₂ with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨v2, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              split at hev
              · next hcost =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                simp [pairWord_length]; omega
              · cases hev
        | fst e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have := fstWord_length_le v1; omega
            · cases hev
        | snd e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have := sndWord_length_le v1; omega
            · cases hev
        | isPair e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              refine Nat.le_trans (Nat.add_le_add_right (boolToWord_length_le _) _) ?_
              omega
            · cases hev
        | lenZeros e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              simp; omega
            · cases hev
        | nextWord e =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            split at hev
            · next hcost =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have := nextWordFn_length_le v1; omega
            · cases hev
        | setBit e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env e₂ with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨v2, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              split at hev
              · next hcost =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                have := setBitFn_length v1 v2.length; omega
              · cases hev
        | letIn e₁ e₂ =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env e₁ with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨v1, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            have hl1 := ih_wp f (Nat.lt_succ_self f) env e₁ v1 r1 h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            have hl2 := ih_wp r1 (by omega) (v1 :: env) e₂ v r hev
            simp only [maxEnvLen] at hl2
            omega
        | ite c t fprog =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env c with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vc, rc⟩
            simp only [h1] at hev
            have hrc := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hrc, ↓reduceDIte] at hev
            cases hempty : vc.isEmpty with
            | true =>
              simp only [hempty, ↓reduceIte] at hev
              have := ih_wp rc (by omega) env fprog v r hev; omega
            | false =>
              simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hev
              have := ih_wp rc (by omega) env t v r hev; omega
        | loop eCnt eInit eBody =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env eCnt with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vCnt, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            have hl1 := ih_wp f (Nat.lt_succ_self f) env eCnt vCnt r1 h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env eInit with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨vInit, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              have hl2 := ih_wp r1 (by omega) env eInit vInit r2 h2
              have hr2_le : r2 ≤ f := by omega
              simp only [hr2_le, ↓reduceDIte] at hev
              have hl3 := ih_lp r2 (by omega) vCnt.length env eBody vInit [] v r hev
              simp at hl3
              omega
        | sim eProg eIn eBud =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env eProg with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vCode, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            cases h2 : evalWP r1 env eIn with
            | none => simp [h2] at hev
            | some p2 =>
              rcases p2 with ⟨vIn, r2⟩
              simp only [h2] at hev
              have hr2 := evalWP_rem_lt h2
              simp only [show r2 ≤ f by omega, ↓reduceDIte] at hev
              cases h3 : evalWP r2 env eBud with
              | none => simp [h3] at hev
              | some p3 =>
                rcases p3 with ⟨vBud, r3⟩
                simp only [h3] at hev
                have hr3 := evalWP_rem_lt h3
                simp only [show r3 ≤ f by omega, ↓reduceDIte] at hev
                split at hev
                · next hcost =>
                  cases hdec : decodeProg vCode with
                  | none =>
                    simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl⟩; simp; omega
                  | some q =>
                    simp only [hdec] at hev
                    cases hsim : evalWP vBud.length [vIn] q with
                    | none =>
                      simp only [hsim, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩; simp; omega
                    | some pout =>
                      rcases pout with ⟨out, rout⟩
                      simp only [hsim, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩
                      have hlout := ih_wp vBud.length (by omega) [vIn] q out rout hsim
                      simp only [maxEnvLen] at hlout
                      simp; omega
                · cases hev
        | call callee arg =>
          simp only [evalWP] at hev
          cases h1 : evalWP f env arg with
          | none => simp [h1] at hev
          | some p1 =>
            rcases p1 with ⟨vArg, r1⟩
            simp only [h1] at hev
            have hr1 := evalWP_rem_lt h1
            have hl1 := ih_wp f (Nat.lt_succ_self f) env arg vArg r1 h1
            simp only [Nat.le_of_lt hr1, ↓reduceDIte] at hev
            have hl2 := ih_wp r1 (by omega) [vArg] callee v r hev
            simp only [maxEnvLen] at hl2
            omega
    refine ⟨hwp, ?_⟩
    intro n env body acc cnt v r hev
    cases n with
    | zero =>
      simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩; omega
    | succ n =>
      simp only [evalLoop] at hev
      cases h1 : evalWP fuel (acc :: cnt :: env) body with
      | none => simp [h1] at hev
      | some p1 =>
        rcases p1 with ⟨acc', rem⟩
        simp only [h1] at hev
        have hrem := evalWP_rem_lt h1
        have hl1 := hwp (acc :: cnt :: env) body acc' rem h1
        simp only [hrem, ↓reduceDIte] at hev
        have hl2 := (ih rem hrem).2 n env body acc' (false :: cnt) v r hev
        simp only [maxEnvLen, List.length_cons] at hl1 hl2
        omega

/-- Any word produced by `evalWordProg p x fuel` has length at most `x.length + fuel`. -/
theorem evalWordProg_output_length_le {p : WordProg} {x v : Word} {fuel : Nat}
    (h : evalWordProg p x fuel = some v) : v.length ≤ x.length + fuel := by
  rcases evalBound_of_evalWordProg h with ⟨r, hr⟩
  have hb := (evalWP_and_loop_length_bound fuel).1 [x] p v r hr
  simp only [maxEnvLen] at hb
  omega

/-! ### Step-Evaluation Helper Lemmas for `EvalBound` -/

/-- `var` evaluation bound (cost `1`). -/
theorem evalBound_var (env : List Word) (i : Nat) :
    EvalBound (.var i) env (env[i]?.getD []) 1 := ⟨0, by simp [evalWP]⟩

/-- `const` evaluation bound (cost `w.length + 1`). -/
theorem evalBound_const (env : List Word) (w : Word) :
    EvalBound (.const w) env w (w.length + 1) :=
  ⟨0, by simp [evalWP]⟩

/-- `consBit` evaluation bound. -/
theorem evalBound_consBit {env : List Word} {b : Bool} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.consBit b e) env (b :: v) (c + 1) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, by simp [evalWP, hr]⟩

/-- `tail` evaluation bound. -/
theorem evalBound_tail {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.tail e) env v.tail (c + 1) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, by simp [evalWP, hr]⟩

/-- `headIsTrue` evaluation bound. -/
theorem evalBound_headIsTrue {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.headIsTrue e) env (headIsTrueFn v) (c + 1) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, by simp [evalWP, hr]⟩

/-- `isNil` evaluation bound. -/
theorem evalBound_isNil {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.isNil e) env (boolToWord v.isEmpty) (c + 1) := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, by simp [evalWP, hr]⟩

/-- `eqWord` evaluation bound. -/
theorem evalBound_eqWord {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.eqWord e₁ e₂) env (boolToWord (v₁ == v₂))
      (c₁ + c₂ + v₁.length + v₂.length + 1) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have hlt2 := evalWP_rem_lt hr₂
  have h1' := evalWP_fuel_add hr₁ (c₂ + v₁.length + v₂.length)
  have h2' := evalWP_fuel_add hr₂ (r₁ + v₁.length + v₂.length)
  have heq1 : c₁ + (c₂ + v₁.length + v₂.length) = c₁ + c₂ + v₁.length + v₂.length := by omega
  have heq2 : c₂ + (r₁ + v₁.length + v₂.length) = r₁ + (c₂ + v₁.length + v₂.length) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + v₁.length + v₂.length) ≤ c₁ + c₂ + v₁.length + v₂.length by omega,
    ↓reduceDIte, h2', show v₁.length + v₂.length ≤ r₂ + (r₁ + v₁.length + v₂.length) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `ltLen` evaluation bound. -/
theorem evalBound_ltLen {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.ltLen e₁ e₂) env (boolToWord (decide (v₁.length < v₂.length)))
      (c₁ + c₂ + v₁.length + v₂.length + 1) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ (c₂ + v₁.length + v₂.length)
  have h2' := evalWP_fuel_add hr₂ (r₁ + v₁.length + v₂.length)
  have heq1 : c₁ + (c₂ + v₁.length + v₂.length) = c₁ + c₂ + v₁.length + v₂.length := by omega
  have heq2 : c₂ + (r₁ + v₁.length + v₂.length) = r₁ + (c₂ + v₁.length + v₂.length) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + v₁.length + v₂.length) ≤ c₁ + c₂ + v₁.length + v₂.length by omega,
    ↓reduceDIte, h2', show v₁.length + v₂.length ≤ r₂ + (r₁ + v₁.length + v₂.length) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `append` evaluation bound. -/
theorem evalBound_append {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.append e₁ e₂) env (v₁ ++ v₂)
      (c₁ + c₂ + v₁.length + v₂.length + 1) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ (c₂ + v₁.length + v₂.length)
  have h2' := evalWP_fuel_add hr₂ (r₁ + v₁.length + v₂.length)
  have heq1 : c₁ + (c₂ + v₁.length + v₂.length) = c₁ + c₂ + v₁.length + v₂.length := by omega
  have heq2 : c₂ + (r₁ + v₁.length + v₂.length) = r₁ + (c₂ + v₁.length + v₂.length) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + v₁.length + v₂.length) ≤ c₁ + c₂ + v₁.length + v₂.length by omega,
    ↓reduceDIte, h2', show v₁.length + v₂.length ≤ r₂ + (r₁ + v₁.length + v₂.length) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `pair` evaluation bound. -/
theorem evalBound_pair {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.pair e₁ e₂) env (pairWord v₁ v₂)
      (c₁ + c₂ + 2 * v₁.length + v₂.length + 2) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ (c₂ + 2 * v₁.length + v₂.length + 1)
  have h2' := evalWP_fuel_add hr₂ (r₁ + 2 * v₁.length + v₂.length + 1)
  have heq1 : c₁ + (c₂ + 2 * v₁.length + v₂.length + 1) =
      c₁ + c₂ + 2 * v₁.length + v₂.length + 1 := by omega
  have heq2 : c₂ + (r₁ + 2 * v₁.length + v₂.length + 1) =
      r₁ + (c₂ + 2 * v₁.length + v₂.length + 1) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  have htot : c₁ + c₂ + 2 * v₁.length + v₂.length + 2 =
      (c₁ + c₂ + 2 * v₁.length + v₂.length + 1) + 1 := by omega
  rw [htot]
  simp only [evalWP, h1', show r₁ + (c₂ + 2 * v₁.length + v₂.length + 1) ≤
      c₁ + c₂ + 2 * v₁.length + v₂.length + 1 by omega,
    ↓reduceDIte, h2', show 2 * v₁.length + v₂.length + 1 ≤
      r₂ + (r₁ + 2 * v₁.length + v₂.length + 1) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `fst` evaluation bound. -/
theorem evalBound_fst {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.fst e) env (fstWord v) (c + v.length + 1) := by
  rcases h with ⟨r, hr⟩
  have h' := evalWP_fuel_add hr v.length
  exact ⟨r, by simp [evalWP, h']⟩

/-- `snd` evaluation bound. -/
theorem evalBound_snd {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.snd e) env (sndWord v) (c + v.length + 1) := by
  rcases h with ⟨r, hr⟩
  have h' := evalWP_fuel_add hr v.length
  exact ⟨r, by simp [evalWP, h']⟩

/-- `isPair` evaluation bound. -/
theorem evalBound_isPair {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.isPair e) env (boolToWord (unpairWord v).isSome) (c + v.length + 1) := by
  rcases h with ⟨r, hr⟩
  have h' := evalWP_fuel_add hr v.length
  exact ⟨r, by simp [evalWP, h']⟩

/-- `lenZeros` evaluation bound. -/
theorem evalBound_lenZeros {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.lenZeros e) env (List.replicate v.length false) (c + v.length + 1) := by
  rcases h with ⟨r, hr⟩
  have h' := evalWP_fuel_add hr v.length
  exact ⟨r, by simp [evalWP, h']⟩

/-- `nextWord` evaluation bound. -/
theorem evalBound_nextWord {env : List Word} {e : WordProg} {v : Word} {c : Nat}
    (h : EvalBound e env v c) :
    EvalBound (.nextWord e) env (nextWordFn v) (c + v.length + 1) := by
  rcases h with ⟨r, hr⟩
  have h' := evalWP_fuel_add hr v.length
  exact ⟨r, by simp [evalWP, h']⟩

/-- `getBit` evaluation bound. -/
theorem evalBound_getBit {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.getBit e₁ e₂) env (boolToWord (getBitFn v₁ v₂.length))
      (c₁ + c₂ + v₁.length + v₂.length + 1) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ (c₂ + v₁.length + v₂.length)
  have h2' := evalWP_fuel_add hr₂ (r₁ + v₁.length + v₂.length)
  have heq1 : c₁ + (c₂ + v₁.length + v₂.length) = c₁ + c₂ + v₁.length + v₂.length := by omega
  have heq2 : c₂ + (r₁ + v₁.length + v₂.length) = r₁ + (c₂ + v₁.length + v₂.length) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + v₁.length + v₂.length) ≤ c₁ + c₂ + v₁.length + v₂.length by omega,
    ↓reduceDIte, h2', show v₁.length + v₂.length ≤ r₂ + (r₁ + v₁.length + v₂.length) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `setBit` evaluation bound. -/
theorem evalBound_setBit {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ env v₂ c₂) :
    EvalBound (.setBit e₁ e₂) env (setBitFn v₁ v₂.length)
      (c₁ + c₂ + v₁.length + v₂.length + 2) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ (c₂ + v₁.length + v₂.length + 1)
  have h2' := evalWP_fuel_add hr₂ (r₁ + v₁.length + v₂.length + 1)
  have heq1 : c₁ + (c₂ + v₁.length + v₂.length + 1) = c₁ + c₂ + v₁.length + v₂.length + 1 := by omega
  have heq2 : c₂ + (r₁ + v₁.length + v₂.length + 1) = r₁ + (c₂ + v₁.length + v₂.length + 1) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  have htot : c₁ + c₂ + v₁.length + v₂.length + 2 =
      (c₁ + c₂ + v₁.length + v₂.length + 1) + 1 := by omega
  rw [htot]
  simp only [evalWP, h1', show r₁ + (c₂ + v₁.length + v₂.length + 1) ≤
      c₁ + c₂ + v₁.length + v₂.length + 1 by omega,
    ↓reduceDIte, h2', show v₁.length + v₂.length + 1 ≤
      r₂ + (r₁ + v₁.length + v₂.length + 1) by omega, ↓reduceIte]
  congr 1; congr 1; omega

/-- `letIn` evaluation bound. -/
theorem evalBound_letIn {env : List Word} {e₁ e₂ : WordProg} {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalBound e₁ env v₁ c₁) (h₂ : EvalBound e₂ (v₁ :: env) v₂ c₂) :
    EvalBound (.letIn e₁ e₂) env v₂ (c₁ + c₂ + 1) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ c₂
  have h2' := evalWP_fuel_add hr₂ r₁
  rw [Nat.add_comm c₂ r₁] at h2'
  exact ⟨r₂ + r₁, by simp [evalWP, h1', show r₁ + c₂ ≤ c₁ + c₂ by omega, h2']⟩

/-- `ite` evaluation bound (branch-selected). -/
theorem evalBound_ite {env : List Word} {c t f : WordProg} {vc v : Word} {c₁ c₂ : Nat}
    (hc : EvalBound c env vc c₁)
    (hb : EvalBound (if vc.isEmpty then f else t) env v c₂) :
    EvalBound (.ite c t f) env v (c₁ + c₂ + 1) := by
  rcases hc with ⟨r₁, hr₁⟩
  rcases hb with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ c₂
  have h2' := evalWP_fuel_add hr₂ r₁
  rw [Nat.add_comm c₂ r₁] at h2'
  refine ⟨r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + c₂ ≤ c₁ + c₂ by omega, ↓reduceDIte]
  split at h2' <;> simp_all

/-- `call` evaluation bound (fresh 1-argument environment `[vArg]`). -/
theorem evalBound_call {env : List Word} {callee arg : WordProg} {vArg v : Word} {c₁ c₂ : Nat}
    (harg : EvalBound arg env vArg c₁) (hcal : EvalBound callee [vArg] v c₂) :
    EvalBound (.call callee arg) env v (c₁ + c₂ + 1) := by
  rcases harg with ⟨r₁, hr₁⟩
  rcases hcal with ⟨r₂, hr₂⟩
  have hlt1 := evalWP_rem_lt hr₁
  have h1' := evalWP_fuel_add hr₁ c₂
  have h2' := evalWP_fuel_add hr₂ r₁
  rw [Nat.add_comm c₂ r₁] at h2'
  exact ⟨r₂ + r₁, by simp [evalWP, h1', show r₁ + c₂ ≤ c₁ + c₂ by omega, h2']⟩

/-- `sim` evaluation bound returning `true :: out` if `decodeProg vCode = some q` halts
on `vIn` within `vBud.length` steps, and `[]` otherwise. -/
theorem evalBound_sim {env : List Word} {eProg eIn eBud : WordProg}
    {vCode vIn vBud : Word} {c₁ c₂ c₃ : Nat}
    (h₁ : EvalBound eProg env vCode c₁)
    (h₂ : EvalBound eIn env vIn c₂)
    (h₃ : EvalBound eBud env vBud c₃) :
    EvalBound (.sim eProg eIn eBud) env
      (match decodeProg vCode with
       | none => []
       | some q => match evalWordProg q vIn vBud.length with
         | none => []
         | some out => true :: out)
      (c₁ + c₂ + c₃ + vCode.length + vIn.length + vBud.length + 2) := by
  rcases h₁ with ⟨r₁, hr₁⟩
  rcases h₂ with ⟨r₂, hr₂⟩
  rcases h₃ with ⟨r₃, hr₃⟩
  have hlt1 := evalWP_rem_lt hr₁
  have hlt2 := evalWP_rem_lt hr₂
  have hlt3 := evalWP_rem_lt hr₃
  set cost := vCode.length + vIn.length + vBud.length + 1
  have h1' := evalWP_fuel_add hr₁ (c₂ + c₃ + cost)
  have h2' := evalWP_fuel_add hr₂ (r₁ + c₃ + cost)
  have h3' := evalWP_fuel_add hr₃ (r₂ + r₁ + cost)
  have heq1 : c₁ + (c₂ + c₃ + cost) = c₁ + c₂ + c₃ + cost := by omega
  have heq2 : c₂ + (r₁ + c₃ + cost) = r₁ + (c₂ + c₃ + cost) := by omega
  have heq3 : c₃ + (r₂ + r₁ + cost) = r₂ + (r₁ + c₃ + cost) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'; rw [heq3] at h3'
  have htot : c₁ + c₂ + c₃ + vCode.length + vIn.length + vBud.length + 2 =
      (c₁ + c₂ + c₃ + cost) + 1 := by omega
  rw [htot]
  refine ⟨r₃ + r₂ + r₁, ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + c₃ + cost) ≤ c₁ + c₂ + c₃ + cost by omega, ↓reduceDIte,
    h2', show r₂ + (r₁ + c₃ + cost) ≤ c₁ + c₂ + c₃ + cost by omega,
    h3', show r₃ + (r₂ + r₁ + cost) ≤ c₁ + c₂ + c₃ + cost by omega,
    show vCode.length + vIn.length + vBud.length + 1 ≤ r₃ + (r₂ + r₁ + cost) by omega]
  have hsub : r₃ + (r₂ + r₁ + cost) - (vCode.length + vIn.length + vBud.length + 1) =
      r₃ + r₂ + r₁ := by omega
  cases hdec : decodeProg vCode with
  | none => simp [hsub]
  | some q =>
    cases hsim : evalWP vBud.length [vIn] q with
    | none => simp [evalWordProg, hsim, hsub]
    | some p => simp [evalWordProg, hsim, hsub]

/-- Loop-induction evaluation bound: if each iteration `i < n` transforms `acc i` to
`acc (i + 1)` in at most `stepCost` fuel, `evalLoop` computes `acc n` in `n * stepCost` fuel. -/
theorem evalLoop_bound (n stepCost : Nat) (env : List Word) (body : WordProg)
    (acc : Nat → Word) (offset : Nat)
    (hstep : ∀ i < n, EvalBound body
      (acc i :: List.replicate (offset + i) false :: env) (acc (i + 1)) stepCost) :
    ∃ r, evalLoop (n * stepCost) n env body (acc 0) (List.replicate offset false) =
      some (acc n, r) := by
  induction n generalizing offset acc with
  | zero => exact ⟨0, by simp [evalLoop]⟩
  | succ n ih =>
    rcases hstep 0 (Nat.succ_pos n) with ⟨r₀, hr₀⟩
    have hlt0 := evalWP_rem_lt hr₀
    have h0' := evalWP_fuel_add hr₀ (n * stepCost)
    have hmul : (n + 1) * stepCost = stepCost + n * stepCost := by rw [Nat.succ_mul, Nat.add_comm]
    have hrep : false :: List.replicate offset false = List.replicate (offset + 1) false := by
      rw [List.replicate_succ]
    rcases ih (fun i => acc (i + 1)) (offset + 1) (fun i hi => by
      have h := hstep (i + 1) (Nat.succ_lt_succ hi)
      have heq : offset + (i + 1) = offset + 1 + i := by omega
      rw [heq] at h; exact h) with ⟨r₁, hr₁⟩
    have h1' := evalLoop_fuel_add hr₁ r₀
    rw [Nat.add_comm (n * stepCost) r₀] at h1'
    refine ⟨r₁ + r₀, ?_⟩
    rw [hmul]
    simp only [evalLoop, Nat.add_zero] at *
    rw [h0']
    simp only [show r₀ + n * stepCost < stepCost + n * stepCost by omega, ↓reduceDIte, hrep]
    exact h1'

/-- `loop` evaluation bound with uniform per-iteration fuel `stepCost`. -/
theorem evalBound_loop {env : List Word} {eCnt eInit eBody : WordProg}
    {vCnt : Word} {c₁ c₂ stepCost : Nat} (acc : Nat → Word)
    (hcnt : EvalBound eCnt env vCnt c₁)
    (hinit : EvalBound eInit env (acc 0) c₂)
    (hstep : ∀ i < vCnt.length, EvalBound eBody
      (acc i :: List.replicate i false :: env) (acc (i + 1)) stepCost) :
    EvalBound (.loop eCnt eInit eBody) env (acc vCnt.length)
      (c₁ + c₂ + vCnt.length * stepCost + 1) := by
  rcases hcnt with ⟨r₁, hr₁⟩
  rcases hinit with ⟨r₂, hr₂⟩
  rcases evalLoop_bound vCnt.length stepCost env eBody acc 0
    (by simpa using hstep) with ⟨r₃, hr₃⟩
  have hlt1 := evalWP_rem_lt hr₁
  have hlt2 := evalWP_rem_lt hr₂
  have h1' := evalWP_fuel_add hr₁ (c₂ + vCnt.length * stepCost)
  have h2' := evalWP_fuel_add hr₂ (r₁ + vCnt.length * stepCost)
  have h3' := evalLoop_fuel_add hr₃ (r₂ + r₁)
  have heq1 : c₁ + (c₂ + vCnt.length * stepCost) = c₁ + c₂ + vCnt.length * stepCost := by omega
  have heq2 : c₂ + (r₁ + vCnt.length * stepCost) = r₁ + (c₂ + vCnt.length * stepCost) := by omega
  have heq3 : vCnt.length * stepCost + (r₂ + r₁) = r₂ + (r₁ + vCnt.length * stepCost) := by omega
  rw [heq1] at h1'; rw [heq2] at h2'; rw [heq3] at h3'
  refine ⟨r₃ + (r₂ + r₁), ?_⟩
  simp only [evalWP, h1', show r₁ + (c₂ + vCnt.length * stepCost) ≤
      c₁ + c₂ + vCnt.length * stepCost by omega, ↓reduceDIte,
    h2', show r₂ + (r₁ + vCnt.length * stepCost) ≤ c₁ + c₂ + vCnt.length * stepCost by omega]
  simpa using h3'

/-! ## Section 3: Complexity Classes, Concrete `P` Languages, and Reducibilities -/

/-- Polynomial time bound `c * (n + 1) ^ d`. -/
def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

/-- Linear-exponential time bound `2 ^ (c * (n + 1))` for `E = DTIME(2^{O(n)})`. -/
def expLinBound (c n : Nat) : Nat := 2 ^ (c * (n + 1))

/-- Polynomial-exponential time bound `2 ^ (c * (n + 1) ^ d)` for `EXP = DTIME(2^{poly(n)})`. -/
def expPolyBound (c d n : Nat) : Nat := 2 ^ (c * (n + 1) ^ d)

/-- `p` halts on every input `x` within `T x.length` steps. -/
def RunsIn (p : WordProg) (T : Nat → Nat) : Prop :=
  ∀ x : Word, (evalWordProg p x (T x.length)).isSome

/-- `p` computes the word function `f` within `T x.length` steps on every input `x`. -/
def ComputesIn (p : WordProg) (f : Word → Word) (T : Nat → Nat) : Prop :=
  ∀ x : Word, evalWordProg p x (T x.length) = some (f x)

/-- `p` decides the language `L` within `T x.length` steps on every input `x`. -/
def DecidesIn (p : WordProg) (L : Lang) (T : Nat → Nat) : Prop :=
  ∀ x : Word, evalWordProg p x (T x.length) = some (boolToWord (L x))

/-- `DTIME(T)`: languages decided by a concrete `WordProg` within `T x.length` steps. -/
def InDTIME (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WordProg, DecidesIn p L T

/-- Polynomial-time computable word functions (`FP`). -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c d : Nat), ComputesIn p f (polyBound c d)

/-- Polynomial-time decidable languages (`P`). -/
def InP (L : Lang) : Prop :=
  ∃ c d : Nat, InDTIME (polyBound c d) L

/-- Nondeterministic polynomial-time languages (`NP`) via polynomial-length witness verification. -/
def InNP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c d cw dw : Nat),
    (∀ x w : Word, (evalWordProg p (pairWord x w)
      (polyBound c d (pairWord x w).length)).isSome) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧
        evalWordProg p (pairWord x w)
          (polyBound c d (pairWord x w).length) = some [true])

/-- Linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ c : Nat, InDTIME (expLinBound c) L

/-- Polynomial-exponential time `EXP = DTIME(2^{poly(n)})`. -/
def InEXP (L : Lang) : Prop :=
  ∃ c d : Nat, InDTIME (expPolyBound c d) L

/-- Monotonicity of `ComputesIn` under pointwise larger time bounds. -/
theorem computesIn_mono {p : WordProg} {f : Word → Word} {T₁ T₂ : Nat → Nat}
    (h : ComputesIn p f T₁) (hle : ∀ n, T₁ n ≤ T₂ n) : ComputesIn p f T₂ :=
  fun x => evalWordProg_fuel_mono (h x) (hle x.length)

/-- Monotonicity of `DecidesIn` under pointwise larger time bounds. -/
theorem decidesIn_mono {p : WordProg} {L : Lang} {T₁ T₂ : Nat → Nat}
    (h : DecidesIn p L T₁) (hle : ∀ n, T₁ n ≤ T₂ n) : DecidesIn p L T₂ :=
  fun x => evalWordProg_fuel_mono (h x) (hle x.length)

/-- Monotonicity of `InDTIME` under pointwise larger time bounds. -/
theorem inDTIME_mono {T₁ T₂ : Nat → Nat} {L : Lang}
    (h : InDTIME T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) : InDTIME T₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, decidesIn_mono hp hle⟩

/-- Every `PolyFn` function has polynomially bounded output length. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ polyBound c d x.length := by
  rcases hf with ⟨p, c, d, hp⟩
  refine ⟨c + 1, max d 1, fun x => ?_⟩
  have hl := evalWordProg_output_length_le (hp x)
  have h1 : (x.length + 1) ^ d ≤ (x.length + 1) ^ max d 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left d 1)
  have h2 : x.length ≤ (x.length + 1) ^ max d 1 := by
    calc x.length ≤ (x.length + 1) ^ 1 := by simp
      _ ≤ (x.length + 1) ^ max d 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right d 1)
  simp only [polyBound] at hl ⊢
  nlinarith

/-- The identity word function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x : Word => x) :=
  ⟨.var 0, 1, 0, fun x => by simp [evalWordProg, evalWP, polyBound]⟩

/-- Constant word functions are in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ : Word => w) :=
  ⟨.const w, w.length + 1, 0, fun x =>
    (evalBound_const [x] w).mono (by simp [polyBound]) |>.to_evalWordProg⟩

/-- Composition of two `PolyFn` functions is in `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  rcases polyFn_length_bound ⟨pg, cg, dg, hpg⟩ with ⟨cl, dl, hlen⟩
  refine ⟨.call pf pg, cg + cf * (cl + 1) ^ df + 2, max dg (dl * df), fun x => ?_⟩
  have hb := evalBound_call (evalBound_of_evalWordProg (hpg x))
    (evalBound_of_evalWordProg (hpf (g x)))
  apply (hb.mono ?_).to_evalWordProg
  simp only [polyBound]
  set n := x.length + 1
  have hn1 : 1 ≤ n := by omega
  have hgx : (g x).length + 1 ≤ (cl + 1) * n ^ dl := by
    have h0 : (g x).length ≤ cl * n ^ dl := hlen x
    have hpow : 1 ≤ n ^ dl := Nat.one_le_pow dl n hn1
    nlinarith
  have hpowf : ((g x).length + 1) ^ df ≤ (cl + 1) ^ df * n ^ (dl * df) := by
    calc ((g x).length + 1) ^ df ≤ ((cl + 1) * n ^ dl) ^ df := Nat.pow_le_pow_left hgx df
      _ = (cl + 1) ^ df * (n ^ dl) ^ df := mul_pow _ _ _
      _ = (cl + 1) ^ df * n ^ (dl * df) := by rw [← pow_mul]
  have hm1 : n ^ dg ≤ n ^ max dg (dl * df) := Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
  have hm2 : n ^ (dl * df) ≤ n ^ max dg (dl * df) := Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
  have hm0 : 1 ≤ n ^ max dg (dl * df) := Nat.one_le_pow _ n hn1
  have hstep1 : cg * n ^ dg ≤ cg * n ^ max dg (dl * df) := Nat.mul_le_mul_left cg hm1
  have hstep2 : cf * ((g x).length + 1) ^ df ≤ cf * (cl + 1) ^ df * n ^ max dg (dl * df) := by
    calc cf * ((g x).length + 1) ^ df
        ≤ cf * ((cl + 1) ^ df * n ^ (dl * df)) := Nat.mul_le_mul_left cf hpowf
      _ = cf * (cl + 1) ^ df * n ^ (dl * df) := by ring
      _ ≤ cf * (cl + 1) ^ df * n ^ max dg (dl * df) := Nat.mul_le_mul_left _ hm2
  nlinarith

/-- Prepending a constant bit is in `PolyFn`. -/
theorem polyFn_consBit (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) := by
  rcases hf with ⟨p, c, d, hp⟩
  refine ⟨.consBit b p, c + 1, d, fun x => ?_⟩
  have hb := evalBound_consBit (b := b) (evalBound_of_evalWordProg (hp x))
  apply (hb.mono ?_).to_evalWordProg
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
  simp only [polyBound]; nlinarith

/-- Pairing a constant prefix `c₀` with a `PolyFn` output is in `PolyFn`. -/
theorem polyFn_pairConst (c₀ : Word) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => pairWord c₀ (f x)) := by
  rcases hf with ⟨p, c, d, hp⟩
  rcases polyFn_length_bound ⟨p, c, d, hp⟩ with ⟨cl, dl, hlen⟩
  refine ⟨.pair (.const c₀) p, c + cl + 3 * c₀.length + 4, max d dl, fun x => ?_⟩
  have hb := evalBound_pair (evalBound_const [x] c₀) (evalBound_of_evalWordProg (hp x))
  apply (hb.mono ?_).to_evalWordProg
  have h1 : (x.length + 1) ^ d ≤ (x.length + 1) ^ max d dl :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
  have h2 : (x.length + 1) ^ dl ≤ (x.length + 1) ^ max d dl :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
  have h0 : 1 ≤ (x.length + 1) ^ max d dl := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hl := hlen x
  simp only [polyBound] at hl ⊢
  nlinarith

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨c, d, p, hp⟩
  refine ⟨.call p (.fst (.var 0)), c + 3, max d 1, 0, 0, ?_, ?_⟩
  · intro x w
    have h1 := evalBound_fst (evalBound_var [pairWord x w] 0)
    simp only [List.getElem?_cons_zero, Option.getD_some, fstWord_pairWord] at h1
    have hb := evalBound_call h1 (evalBound_of_evalWordProg (hp x))
    have hmon : 1 + (pairWord x w).length + 1 + polyBound c d x.length + 1 ≤
        polyBound (c + 3) (max d 1) (pairWord x w).length := by
      have hlen : x.length ≤ (pairWord x w).length := by simp [pairWord_length]; omega
      have hpow1 : (x.length + 1) ^ d ≤ ((pairWord x w).length + 1) ^ max d 1 :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left d 1))
      have hpow2 : (pairWord x w).length + 1 ≤ ((pairWord x w).length + 1) ^ max d 1 := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right d 1)
      have hpow0 : 1 ≤ ((pairWord x w).length + 1) ^ max d 1 :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [polyBound]; nlinarith
    rw [(hb.mono hmon).to_evalWordProg]; rfl
  · intro x
    have eval_eq : ∀ w : Word,
        evalWordProg (.call p (.fst (.var 0))) (pairWord x w)
          (polyBound (c + 3) (max d 1) (pairWord x w).length) = some (boolToWord (L x)) := by
      intro w
      have h1 := evalBound_fst (evalBound_var [pairWord x w] 0)
      simp only [List.getElem?_cons_zero, Option.getD_some, fstWord_pairWord] at h1
      have hb := evalBound_call h1 (evalBound_of_evalWordProg (hp x))
      have hmon : 1 + (pairWord x w).length + 1 + polyBound c d x.length + 1 ≤
          polyBound (c + 3) (max d 1) (pairWord x w).length := by
        have hlen : x.length ≤ (pairWord x w).length := by simp [pairWord_length]; omega
        have hpow1 : (x.length + 1) ^ d ≤ ((pairWord x w).length + 1) ^ max d 1 :=
          Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left d 1))
        have hpow2 : (pairWord x w).length + 1 ≤ ((pairWord x w).length + 1) ^ max d 1 := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right d 1)
        have hpow0 : 1 ≤ ((pairWord x w).length + 1) ^ max d 1 :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [polyBound]; nlinarith
      exact (hb.mono hmon).to_evalWordProg
    constructor
    · intro hLx
      refine ⟨[], by simp [polyBound], ?_⟩
      rw [eval_eq [], hLx]; rfl
    · rintro ⟨w, _, hw⟩
      rw [eval_eq w] at hw
      cases hLx : L x with
      | true => rfl
      | false => rw [hLx] at hw; simp [boolToWord] at hw

/-- `P ⊆ E`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨c, d, hdt⟩
  rcases exists_poly_le_expLin c d with ⟨k, hk⟩
  exact ⟨k, inDTIME_mono hdt hk⟩

/-- `E ⊆ EXP`. -/
theorem inE_subset_inEXP {L : Lang} (hL : InE L) : InEXP L := by
  rcases hL with ⟨c, hdt⟩
  exact ⟨c, 1, inDTIME_mono hdt (fun n => by simp [expLinBound, expPolyBound])⟩

/-- Complementing a program's Boolean decision output via `.isNil`. -/
theorem decidesIn_compl {p : WordProg} {L : Lang} {T : Nat → Nat} (hp : DecidesIn p L T) :
    DecidesIn (.isNil p) (complLang L) (fun n => T n + 1) := by
  intro x
  have hb := evalBound_isNil (evalBound_of_evalWordProg (hp x))
  have heq : (boolToWord (L x)).isEmpty = !L x := by cases L x <;> rfl
  rw [heq] at hb
  exact hb.to_evalWordProg

/-- `P` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨c, d, p, hp⟩
  refine ⟨c + 1, d, .isNil p, decidesIn_mono (decidesIn_compl hp) (fun n => ?_)⟩
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
  simp only [polyBound]; nlinarith

/-- `E` is closed under complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (complLang L) := by
  rcases hL with ⟨c, p, hp⟩
  refine ⟨c + 1, .isNil p, decidesIn_mono (decidesIn_compl hp) (fun n => ?_)⟩
  simp only [expLinBound]
  have hmul : (c + 1) * (n + 1) = c * (n + 1) + (n + 1) := by ring
  rw [hmul, pow_add]
  have h1 : 1 ≤ 2 ^ (c * (n + 1)) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
  nlinarith

/-- `EXP` is closed under complement. -/
theorem inEXP_compl {L : Lang} (hL : InEXP L) : InEXP (complLang L) := by
  rcases hL with ⟨c, d, p, hp⟩
  refine ⟨c + 1, d, .isNil p, decidesIn_mono (decidesIn_compl hp) (fun n => ?_)⟩
  simp only [expPolyBound]
  have hmul : (c + 1) * (n + 1) ^ d = c * (n + 1) ^ d + (n + 1) ^ d := by ring
  rw [hmul, pow_add]
  have h1 : 1 ≤ 2 ^ (c * (n + 1) ^ d) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ ((n + 1) ^ d) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ ((n + 1) ^ d) :=
        Nat.pow_le_pow_right (by omega) (Nat.one_le_pow d _ (Nat.succ_pos _))
  nlinarith

/-- `P` is closed under `PolyFn` preimages. -/
theorem inP_preimage_polyFn {L : Lang} {f : Word → Word} (hL : InP L) (hf : PolyFn f) :
    InP (fun x => L (f x)) := by
  rcases hL with ⟨cL, dL, pL, hpL⟩
  have hcomp : PolyFn (fun x => boolToWord (L (f x))) :=
    polyFn_comp ⟨pL, cL, dL, hpL⟩ hf
  rcases hcomp with ⟨p, c, d, hp⟩
  exact ⟨c, d, p, hp⟩

/-- Concrete language `0^* = { List.replicate k false | k : Nat }`. -/
def allFalseLang (w : Word) : Bool := w.all (fun b => !b)

/-- `allFalseLang w = true` iff every bit of `w` is `false`. -/
theorem allFalseLang_iff (w : Word) :
    allFalseLang w = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp [allFalseLang]
  | cons b bs ih =>
    cases b with
    | true => simp [allFalseLang, List.replicate_succ]
    | false =>
      simp only [allFalseLang, List.all_cons, Bool.not_false, Bool.true_and,
        List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih

/-- Every all-`false` string `List.replicate k false` belongs to `allFalseLang`. -/
@[simp] theorem allFalseLang_replicate (k : Nat) :
    allFalseLang (List.replicate k false) = true := by
  simp [allFalseLang]

/-- Concrete `WordProg` deciding `0^*` (`allFalseLang`) in linear-quadratic time. -/
def allFalseProg : WordProg :=
  .isNil (.fst (.loop (.var 0) (.pair (.const []) (.var 0))
    (.ite (.headIsTrue (.snd (.var 0)))
      (.pair (.const [true]) (.tail (.snd (.var 0))))
      (.pair (.fst (.var 0)) (.tail (.snd (.var 0)))))))

/-- `allFalseLang` (`0^*`) belongs to `InP`. -/
theorem allFalseLang_inP : InP allFalseLang := by
  refine ⟨16, 2, allFalseProg, fun x => ?_⟩
  let acc : Nat → Word := fun i =>
    pairWord (boolToWord (!(x.take i).all (fun b => !b))) (x.drop i)
  have hstep : ∀ i < x.length,
      EvalBound
        (.ite (.headIsTrue (.snd (.var 0)))
          (.pair (.const [true]) (.tail (.snd (.var 0))))
          (.pair (.fst (.var 0)) (.tail (.snd (.var 0)))))
        (acc i :: List.replicate i false :: [x]) (acc (i + 1)) (8 * x.length + 24) := by
    intro i hi
    have hdrop : x.drop i = x[i] :: x.drop (i + 1) := List.drop_eq_getElem_cons hi
    have htake : x.take (i + 1) = x.take i ++ [x[i]] := List.take_succ_eq_append_getElem hi
    have hsnd_acc : sndWord (acc i) = x.drop i := sndWord_pairWord _ _
    have hfst_acc : fstWord (acc i) = boolToWord (!(x.take i).all (fun b => !b)) :=
      fstWord_pairWord _ _
    have hlen_acc : (acc i).length ≤ x.length + 3 := by
      simp only [acc, pairWord_length, List.length_drop]
      have hb := boolToWord_length_le (!(x.take i).all (fun b => !b))
      omega
    have hcond : EvalBound (.headIsTrue (.snd (.var 0)))
        (acc i :: List.replicate i false :: [x])
        (headIsTrueFn (x.drop i)) (1 + (acc i).length + 1 + 1) := by
      have h1 := evalBound_snd (evalBound_var (acc i :: List.replicate i false :: [x]) 0)
      simp only [List.getElem?_cons_zero, Option.getD_some, hsnd_acc] at h1
      exact evalBound_headIsTrue h1
    have htail : EvalBound (.tail (.snd (.var 0)))
        (acc i :: List.replicate i false :: [x])
        (x.drop (i + 1)) (1 + (acc i).length + 1 + 1) := by
      have h1 := evalBound_snd (evalBound_var (acc i :: List.replicate i false :: [x]) 0)
      simp only [List.getElem?_cons_zero, Option.getD_some, hsnd_acc] at h1
      have h2 := evalBound_tail h1
      rw [hdrop] at h2; simpa using h2
    have hlen_drop : (x.drop (i + 1)).length ≤ x.length := by simp
    cases hxi : x[i] with
    | true =>
      have hc' : headIsTrueFn (x.drop i) = [true] := by
        rw [hdrop, hxi]; rfl
      rw [hc'] at hcond
      have hbr := evalBound_pair (evalBound_const (acc i :: List.replicate i false :: [x]) [true]) htail
      have hacc' : pairWord [true] (x.drop (i + 1)) = acc (i + 1) := by
        simp [acc, htake, hxi, boolToWord]
      rw [hacc'] at hbr
      exact (evalBound_ite hcond (by simpa using hbr)).mono (by simp; omega)
    | false =>
      have hc' : headIsTrueFn (x.drop i) = [] := by
        rw [hdrop, hxi]; rfl
      rw [hc'] at hcond
      have hfst := evalBound_fst (evalBound_var (acc i :: List.replicate i false :: [x]) 0)
      simp only [List.getElem?_cons_zero, Option.getD_some, hfst_acc] at hfst
      have hbr := evalBound_pair hfst htail
      have hacc' : pairWord (boolToWord (!(x.take i).all (fun b => !b))) (x.drop (i + 1)) =
          acc (i + 1) := by
        simp [acc, htake, hxi]
      rw [hacc'] at hbr
      have hb := boolToWord_length_le (!(x.take i).all (fun b => !b))
      exact (evalBound_ite hcond (by simpa using hbr)).mono (by omega)
  have hinit := evalBound_pair (evalBound_const [x] []) (evalBound_var [x] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some, List.length_nil] at hinit
  have hloop := evalBound_loop acc (evalBound_var [x] 0)
    (by simpa [acc, boolToWord] using hinit) hstep
  simp only [List.getElem?_cons_zero, Option.getD_some] at hloop
  have hfin := evalBound_isNil (evalBound_fst hloop)
  have hacc_end : fstWord (acc x.length) = boolToWord (!allFalseLang x) := by
    simp [acc, allFalseLang]
  have hacc_len : (acc x.length).length ≤ 3 := by
    have hb : (boolToWord (!allFalseLang x)).length ≤ 1 := by
      cases allFalseLang x <;> simp [boolToWord]
    simp only [acc, pairWord_length, List.drop_length, List.length_nil]
    have htake : x.take x.length = x := List.take_length
    rw [htake]
    change 2 * (boolToWord (!allFalseLang x)).length + 0 + 1 ≤ 3
    omega
  rw [hacc_end] at hfin
  have hbool : (boolToWord (!allFalseLang x)).isEmpty = allFalseLang x := by
    cases allFalseLang x <;> rfl
  rw [hbool] at hfin
  apply (hfin.mono ?_).to_evalWordProg
  simp only [polyBound]
  nlinarith

/-- The empty language `∅`. -/
def emptyLang : Lang := fun _ => false

/-- The universal language `Σ^*`. -/
def univLang : Lang := fun _ => true

/-- `emptyLang` belongs to `InP`. -/
theorem emptyLang_inP : InP emptyLang :=
  ⟨1, 0, .const [], fun x => (evalBound_const [x] []).mono (by simp [polyBound]) |>.to_evalWordProg⟩

/-- `univLang` belongs to `InP`. -/
theorem univLang_inP : InP univLang :=
  ⟨2, 0, .const [true], fun x => (evalBound_const [x] [true]).mono (by simp [polyBound]) |>.to_evalWordProg⟩

/-- Length-threshold language `{ w | N ≤ w.length }`. -/
def lenGeLang (N : Nat) : Lang := fun w => decide (N ≤ w.length)

/-- Every length-threshold language `lenGeLang N` belongs to `InP`. -/
theorem lenGeLang_inP (N : Nat) : InP (lenGeLang N) := by
  refine ⟨2 * N + 5, 1, .isNil (.ltLen (.var 0) (.const (List.replicate N false))), fun x => ?_⟩
  have h1 := evalBound_ltLen (evalBound_var [x] 0) (evalBound_const [x] (List.replicate N false))
  simp only [List.getElem?_cons_zero, Option.getD_some, List.length_replicate] at h1
  have h2 := evalBound_isNil h1
  have hb : (boolToWord (decide (x.length < N))).isEmpty = lenGeLang N x := by
    unfold lenGeLang
    by_cases h : x.length < N
    · have hge : ¬ (N ≤ x.length) := by omega
      simp [h, hge, boolToWord]
    · have hge : N ≤ x.length := by omega
      simp [h, hge, boolToWord]
  rw [hb] at h2
  apply (h2.mono ?_).to_evalWordProg
  simp only [polyBound]; nlinarith

/-! ### Polynomial-Time Reducibilities and Completeness -/

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time one-to-one reducibility `A ≤_{1-1}^p B`. -/
def PolyOneOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ Function.Injective f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time one-to-one, strictly length-increasing reducibility `A ≤_{1-1,li}^p B`. -/
def IsInjLengthIncRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ Function.Injective f ∧
    (∀ x : Word, x.length < (f x).length) ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time non-adaptive 2-truth-table reducibility `A ≤_{2-tt}^p B`. -/
def PolyTwoTTRed (A B : Lang) : Prop :=
  ∃ (q₁ q₂ : Word → Word) (eval : Bool → Bool → Bool),
    PolyFn q₁ ∧ PolyFn q₂ ∧ ∀ x : Word, A x = eval (B (q₁ x)) (B (q₂ x))

/-- `≤_{1-1,li}^p` implies `≤_{1-1}^p`. -/
theorem isInjLengthIncRed_imp_oneOne {A B : Lang} (h : IsInjLengthIncRed A B) :
    PolyOneOneRed A B := by
  rcases h with ⟨f, hf, hinj, _, hred⟩
  exact ⟨f, hf, hinj, hred⟩

/-- `≤_{1-1}^p` implies `≤_m^p`. -/
theorem polyOneOneRed_imp_manyOne {A B : Lang} (h : PolyOneOneRed A B) :
    PolyManyOneRed A B := by
  rcases h with ⟨f, hf, _, hred⟩
  exact ⟨f, hf, hred⟩

/-- `≤_m^p` implies `≤_{2-tt}^p`. -/
theorem polyManyOneRed_imp_twoTT {A B : Lang} (h : PolyManyOneRed A B) :
    PolyTwoTTRed A B := by
  rcases h with ⟨f, hf, hred⟩
  exact ⟨f, f, fun b₁ _ => b₁, hf, hf, hred⟩

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang}
    (h₁ : PolyManyOneRed A B) (h₂ : PolyManyOneRed B C) : PolyManyOneRed A C := by
  rcases h₁ with ⟨f, hf, hrf⟩
  rcases h₂ with ⟨g, hg, hrg⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => by rw [hrf x, hrg (f x)]⟩

/-- Transitivity of `≤_{1-1,li}^p`. -/
theorem isInjLengthIncRed_trans {A B C : Lang}
    (h₁ : IsInjLengthIncRed A B) (h₂ : IsInjLengthIncRed B C) : IsInjLengthIncRed A C := by
  rcases h₁ with ⟨f, hf, hinjf, hlif, hrf⟩
  rcases h₂ with ⟨g, hg, hinjg, hlig, hrg⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, hinjg.comp hinjf,
    fun x => Nat.lt_trans (hlif x) (hlig (f x)), fun x => by rw [hrf x, hrg (f x)]⟩

/-- `≤_m^p`-hardness for `E`. -/
def IsMHardE (K : Lang) : Prop := ∀ A : Lang, InE A → PolyManyOneRed A K

/-- `≤_m^p`-completeness for `E`. -/
def IsMCompleteE (K : Lang) : Prop := InE K ∧ IsMHardE K

/-- `≤_m^p`-hardness for `EXP`. -/
def IsMHardEXP (K : Lang) : Prop := ∀ A : Lang, InEXP A → PolyManyOneRed A K

/-- `≤_m^p`-completeness for `EXP`. -/
def IsMCompleteEXP (K : Lang) : Prop := InEXP K ∧ IsMHardEXP K

/-- `≤_{2-tt}^p`-completeness for `E`. -/
def IsTwoTTCompleteE (K : Lang) : Prop := InE K ∧ ∀ A : Lang, InE A → PolyTwoTTRed A K

/-! ## Section 4: `P`-Immunity, `a.e.` Complexity, `i.o.` Speedup, and Tag Machine -/

/-- `p` is a total decider for `L` (halts with `boolToWord (L x)` for every `x`). -/
def DecidesTotal (p : WordProg) (L : Lang) : Prop :=
  ∀ x : Word, ∃ fuel : Nat, evalWordProg p x fuel = some (boolToWord (L x))

/-- Every `InDTIME T` language has a total decider. -/
theorem decidesTotal_of_inDTIME {T : Nat → Nat} {L : Lang} (h : InDTIME T L) :
    ∃ p : WordProg, DecidesTotal p L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x => ⟨T x.length, hp x⟩⟩

/-- Almost-everywhere `DTIME(t)` hardness (`a.e.` complexity): every total decider of `L`
halts within `t x.length` steps on at most finitely many inputs. -/
def IsDTIMEHardAE (t : Nat → Nat) (L : Lang) : Prop :=
  ∀ p : WordProg, DecidesTotal p L →
    {x : Word | (evalWordProg p x (t x.length)).isSome}.Finite

/-- Infinitely-often `DTIME(t)` speedup (`i.o.` easiness): some total decider of `L`
halts within `t x.length` steps on infinitely many inputs. -/
def HasIOSpeedup (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WordProg, DecidesTotal p L ∧
    {x : Word | (evalWordProg p x (t x.length)).isSome}.Infinite

/-- Almost-everywhere polynomial-time hardness (`a.e.` `P`-hardness). -/
def IsPolyHardAE (L : Lang) : Prop := ∀ c d : Nat, IsDTIMEHardAE (polyBound c d) L

/-- Infinitely-often polynomial-time speedup (`i.o.` `P`-easiness). -/
def HasPolyIOSpeedup (L : Lang) : Prop := ∃ c d : Nat, HasIOSpeedup (polyBound c d) L

/-- `DTIME(t)`-immunity: `L` is infinite and contains no infinite `DTIME(t)` subset. -/
def IsDTIMEImmune (t : Nat → Nat) (L : Lang) : Prop :=
  {x : Word | L x = true}.Infinite ∧
    ∀ S : Lang, InDTIME t S → (∀ x, S x = true → L x = true) → {x : Word | S x = true}.Finite

/-- `DTIME(t)`-bi-immunity: both `L` and `complLang L` are `DTIME(t)`-immune. -/
def IsDTIMEBiImmune (t : Nat → Nat) (L : Lang) : Prop :=
  IsDTIMEImmune t L ∧ IsDTIMEImmune t (complLang L)

/-- `P`-immunity: `L` is infinite and contains no infinite `P`-decidable subset. -/
def IsPImmune (L : Lang) : Prop :=
  {x : Word | L x = true}.Infinite ∧
    ∀ S : Lang, InP S → (∀ x, S x = true → L x = true) → {x : Word | S x = true}.Finite

/-- `P`-bi-immunity: both `L` and `complLang L` are `P`-immune. -/
def IsPBiImmune (L : Lang) : Prop :=
  IsPImmune L ∧ IsPImmune (complLang L)

/-- `HasIOSpeedup t L` is the exact negation of `IsDTIMEHardAE t L`. -/
theorem hasIOSpeedup_iff_not_isDTIMEHardAE (t : Nat → Nat) (L : Lang) :
    HasIOSpeedup t L ↔ ¬ IsDTIMEHardAE t L := by
  unfold HasIOSpeedup IsDTIMEHardAE
  push Not
  rfl

/-- `HasPolyIOSpeedup L` is the exact negation of `IsPolyHardAE L`. -/
theorem hasPolyIOSpeedup_iff_not_isPolyHardAE (L : Lang) :
    HasPolyIOSpeedup L ↔ ¬ IsPolyHardAE L := by
  unfold HasPolyIOSpeedup IsPolyHardAE
  simp only [hasIOSpeedup_iff_not_isDTIMEHardAE]
  push Not
  rfl

/-- Helper `WordProg` computing `0 ^ (2 ^ e.length)` via repeated doubling (`exp2Prog`). -/
def exp2Prog (eLen : WordProg) : WordProg :=
  .loop eLen (.const [false]) (.append (.var 0) (.var 0))

/-- Evaluation bound for `exp2Prog`: produces `List.replicate (2 ^ v.length) false`
in `O(2 ^ (2 * v.length))` (in fact `≤ c + 4 * v.length * 2 ^ v.length + 5`) fuel. -/
theorem evalBound_exp2Prog {env : List Word} {eLen : WordProg} {v : Word} {c : Nat}
    (hv : EvalBound eLen env v c) :
    EvalBound (exp2Prog eLen) env (List.replicate (2 ^ v.length) false)
      (c + 3 + v.length * (2 * 2 ^ v.length + 3) + 1) := by
  let acc : Nat → Word := fun i => List.replicate (2 ^ i) false
  have hstep : ∀ i < v.length,
      EvalBound (.append (.var 0) (.var 0))
        (acc i :: List.replicate i false :: env) (acc (i + 1)) (2 * 2 ^ v.length + 3) := by
    intro i hi
    have h1 := evalBound_append
      (evalBound_var (acc i :: List.replicate i false :: env) 0)
      (evalBound_var (acc i :: List.replicate i false :: env) 0)
    simp only [List.getElem?_cons_zero, Option.getD_some, acc, List.length_replicate] at h1
    have hrep : List.replicate (2 ^ i) false ++ List.replicate (2 ^ i) false =
        List.replicate (2 ^ (i + 1)) false := by
      rw [← List.replicate_add, pow_succ, mul_two]
    rw [hrep] at h1
    have hpow : 2 ^ i ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hi)
    exact h1.mono (by omega)
  have hinit : EvalBound (.const [false]) env (acc 0) 2 := evalBound_const env [false]
  exact (evalBound_loop acc hv hinit hstep).mono (by omega)

/-- Helper `WordProg` constructing `List.replicate (c * (x.length + 1) ^ d) false` in poly time. -/
def polyUnaryProg : Nat → Nat → WordProg
  | 0, _ => .const []
  | c, 0 => .const (List.replicate c false)
  | c, d + 1 =>
    .loop (.consBit false (.lenZeros (.var 0))) (.const [])
      (.append (.var 0) (.call (polyUnaryProg c d) (.var 2)))

/-- `polyUnaryProg c d` computes `List.replicate (polyBound c d x.length) false` in poly time. -/
theorem polyUnaryProg_computes (c d : Nat) :
    ∃ (cp dp : Nat), ComputesIn (polyUnaryProg c d)
      (fun x => List.replicate (polyBound c d x.length) false) (polyBound cp dp) := by
  induction d with
  | zero =>
    cases c with
    | zero =>
      exact ⟨1, 0, fun x => (evalBound_const [x] []).mono (by simp [polyBound]) |>.to_evalWordProg⟩
    | succ c =>
      refine ⟨c + 2, 0, fun x => ?_⟩
      simpa [polyUnaryProg, polyBound] using
        (evalBound_const [x] (List.replicate (c + 1) false)).mono (by simp) |>.to_evalWordProg
  | succ d ih =>
    cases c with
    | zero =>
      exact ⟨1, 0, fun x => by
        simpa [polyUnaryProg, polyBound] using
          (evalBound_const [x] []).mono (by simp) |>.to_evalWordProg⟩
    | succ c =>
      rcases ih with ⟨cp, dp, hcp⟩
      refine ⟨cp + (c + 1) * 2 + 10, max (dp + 1) (d + 2), fun x => ?_⟩
      let m := polyBound (c + 1) d x.length
      let acc : Nat → Word := fun i => List.replicate (i * m) false
      have hcnt : EvalBound (.consBit false (.lenZeros (.var 0))) [x]
          (List.replicate (x.length + 1) false) (x.length + 3) := by
        have h1 := evalBound_consBit (b := false) (evalBound_lenZeros (evalBound_var [x] 0))
        simp only [List.getElem?_cons_zero, Option.getD_some] at h1
        have hrep : false :: List.replicate x.length false = List.replicate (x.length + 1) false := by
          rw [List.replicate_succ]
        rw [hrep] at h1
        exact h1.mono (by omega)
      have hstep : ∀ i < x.length + 1,
          EvalBound (.append (.var 0) (.call (polyUnaryProg (c + 1) d) (.var 2)))
            (acc i :: List.replicate i false :: [x]) (acc (i + 1))
            (polyBound cp dp x.length + (x.length + 2) * m + 4) := by
        intro i hi
        have hcall := evalBound_call
          (evalBound_var (acc i :: List.replicate i false :: [x]) 2)
          (evalBound_of_evalWordProg (hcp x))
        have hcall' : EvalBound (.call (polyUnaryProg (c + 1) d) (.var 2))
            (acc i :: List.replicate i false :: [x]) (List.replicate m false)
            (1 + polyBound cp dp x.length + 1) := hcall
        have happ := evalBound_append
          (evalBound_var (acc i :: List.replicate i false :: [x]) 0) hcall'
        simp only [List.getElem?_cons_zero, Option.getD_some, acc, List.length_replicate] at happ
        have hrep : List.replicate (i * m) false ++ List.replicate m false =
            List.replicate ((i + 1) * m) false := by
          rw [← List.replicate_add, Nat.succ_mul]
        rw [hrep] at happ
        have hle : i * m + m ≤ (x.length + 2) * m := by
          have : i + 1 ≤ x.length + 2 := by omega
          calc i * m + m = (i + 1) * m := by ring
            _ ≤ (x.length + 2) * m := Nat.mul_le_mul_right m this
        exact happ.mono (by omega)
      have hloop := evalBound_loop acc hcnt
        (by simpa [acc] using evalBound_const [x] [])
        (by simpa [List.length_replicate] using hstep)
      have hfin : acc (x.length + 1) = List.replicate (polyBound (c + 1) (d + 1) x.length) false := by
        simp only [acc, m, polyBound, pow_succ]
        congr 1; ring
      rw [List.length_replicate, hfin] at hloop
      apply (hloop.mono ?_).to_evalWordProg
      simp only [polyBound, m]
      set n := x.length + 1
      have hxl : x.length ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      have h1 : n * (cp * n ^ dp) ≤ cp * n ^ max (dp + 1) (d + 2) := by
        have hpow : n * n ^ dp ≤ n ^ max (dp + 1) (d + 2) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
        calc n * (cp * n ^ dp) = cp * (n * n ^ dp) := by ring
          _ ≤ cp * n ^ max (dp + 1) (d + 2) := Nat.mul_le_mul_left cp hpow
      have h2 : n * ((n + 1) * ((c + 1) * n ^ d)) ≤ (c + 1) * 2 * n ^ max (dp + 1) (d + 2) := by
        have hn2 : n + 1 ≤ 2 * n := by omega
        have hpow : n ^ (d + 2) ≤ n ^ max (dp + 1) (d + 2) :=
          Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
        calc n * ((n + 1) * ((c + 1) * n ^ d))
            ≤ n * ((2 * n) * ((c + 1) * n ^ d)) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hn2)
          _ = (c + 1) * 2 * (n ^ d * n * n) := by ring
          _ = (c + 1) * 2 * n ^ (d + 2) := by rw [pow_succ, pow_succ]
          _ ≤ (c + 1) * 2 * n ^ max (dp + 1) (d + 2) := Nat.mul_le_mul_left _ hpow
      have h3 : n ≤ n ^ max (dp + 1) (d + 2) := by
        calc n = n ^ 1 := by simp
          _ ≤ n ^ max (dp + 1) (d + 2) := Nat.pow_le_pow_right hn1 (by omega)
      have h0 : 1 ≤ n ^ max (dp + 1) (d + 2) := Nat.one_le_pow _ n hn1
      have hx2 : x.length + 2 = n + 1 := by omega
      rw [hx2]
      nlinarith

/-- Helper: given any `WordProg` `p` and poly bound `polyBound c d`, the set of inputs on which
`p` halts within `polyBound c d x.length` steps returning `target` is in `InP`. -/
theorem haltedWith_inP (p : WordProg) (c d : Nat) (target : Word) :
    InP (fun x => decide (evalWordProg p x (polyBound c d x.length) = some target)) := by
  rcases polyUnaryProg_computes c d with ⟨cp, dp, hcp⟩
  let q : WordProg :=
    .eqWord (.sim (.const (encodeProg p)) (.var 0) (polyUnaryProg c d)) (.const (true :: target))
  refine ⟨cp + 2 * c + 2 * (encodeProg p).length + 2 * target.length + 16,
    max (max dp d) 1, q, fun x => ?_⟩
  have hsim := evalBound_sim (evalBound_const [x] (encodeProg p))
    (evalBound_var [x] 0) (evalBound_of_evalWordProg (hcp x))
  simp only [List.getElem?_cons_zero, Option.getD_some, decodeProg_encodeProg,
    List.length_replicate] at hsim
  have heq := evalBound_eqWord hsim (evalBound_const [x] (true :: target))
  have hbool : (match evalWordProg p x (polyBound c d x.length) with
      | none => []
      | some out => true :: out) == true :: target ↔
      evalWordProg p x (polyBound c d x.length) = some target := by
    cases h : evalWordProg p x (polyBound c d x.length) with
    | none => simp
    | some out => simp
  have hbeq : ((match evalWordProg p x (polyBound c d x.length) with
      | none => []
      | some out => true :: out) == true :: target) =
      decide (evalWordProg p x (polyBound c d x.length) = some target) := by
    apply Bool.eq_iff_iff.mpr
    simpa using hbool
  rw [hbeq] at heq
  have hlen_sim : (match evalWordProg p x (polyBound c d x.length) with
      | none => []
      | some out => true :: out).length ≤ x.length + polyBound c d x.length + 1 := by
    cases h : evalWordProg p x (polyBound c d x.length) with
    | none => simp
    | some out =>
      have := evalWordProg_output_length_le h
      simp; omega
  apply (heq.mono ?_).to_evalWordProg
  simp only [polyBound, List.length_cons] at hlen_sim ⊢
  set n := x.length + 1
  have hxl : x.length ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h1 : n ^ dp ≤ n ^ max (max dp d) 1 :=
    Nat.pow_le_pow_right hn1 (Nat.le_trans (Nat.le_max_left dp d) (Nat.le_max_left _ _))
  have h2 : n ^ d ≤ n ^ max (max dp d) 1 :=
    Nat.pow_le_pow_right hn1 (Nat.le_trans (Nat.le_max_right dp d) (Nat.le_max_left _ _))
  have h3 : n ≤ n ^ max (max dp d) 1 := by
    calc n = n ^ 1 := by simp
      _ ≤ n ^ max (max dp d) 1 := Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
  have h0 : 1 ≤ n ^ max (max dp d) 1 := Nat.one_le_pow _ n hn1
  nlinarith

/-- Every `P`-bi-immune language is almost-everywhere hard for `P` (`IsPolyHardAE`). -/
theorem isPBiImmune_imp_isPolyHardAE {L : Lang} (hbi : IsPBiImmune L) :
    IsPolyHardAE L := by
  intro c d p htot
  let S_yes : Lang := fun x => decide (evalWordProg p x (polyBound c d x.length) = some [true])
  let S_no : Lang := fun x => decide (evalWordProg p x (polyBound c d x.length) = some [])
  have hP_yes : InP S_yes := haltedWith_inP p c d [true]
  have hP_no : InP S_no := haltedWith_inP p c d []
  have hsub_yes : ∀ x, S_yes x = true → L x = true := by
    intro x hx
    have hev : evalWordProg p x (polyBound c d x.length) = some [true] := by simpa [S_yes] using hx
    rcases htot x with ⟨f, hf⟩
    have hdet := evalWordProg_deterministic hev hf
    cases hLx : L x with
    | true => rfl
    | false => rw [hLx] at hdet; simp [boolToWord] at hdet
  have hsub_no : ∀ x, S_no x = true → complLang L x = true := by
    intro x hx
    have hev : evalWordProg p x (polyBound c d x.length) = some [] := by simpa [S_no] using hx
    rcases htot x with ⟨f, hf⟩
    have hdet := evalWordProg_deterministic hev hf
    cases hLx : L x with
    | false => simp [complLang, hLx]
    | true => rw [hLx] at hdet; simp [boolToWord] at hdet
  have hfin_yes : {x : Word | S_yes x = true}.Finite := hbi.1.2 S_yes hP_yes hsub_yes
  have hfin_no : {x : Word | S_no x = true}.Finite := hbi.2.2 S_no hP_no hsub_no
  have hcov : {x : Word | (evalWordProg p x (polyBound c d x.length)).isSome} ⊆
      {x : Word | S_yes x = true} ∪ {x : Word | S_no x = true} := by
    intro x hx
    cases hev : evalWordProg p x (polyBound c d x.length) with
    | none => simp [hev] at hx
    | some out =>
      rcases htot x with ⟨f, hf⟩
      have hdet := evalWordProg_deterministic hev hf
      cases hLx : L x with
      | true =>
        left
        rw [hLx] at hdet; subst hdet
        simp [S_yes, hev, boolToWord]
      | false =>
        right
        rw [hLx] at hdet; subst hdet
        simp [S_no, hev, boolToWord]
  exact (hfin_yes.union hfin_no).subset hcov

/-- If a decidable language `L` has an infinite `P`-subset (of `L` or `complLang L`), then
`L` admits infinitely-often polynomial-time speedup (`HasPolyIOSpeedup L`). -/
theorem infinite_p_subset_imp_hasPolyIOSpeedup {L S : Lang}
    (hdec : ∃ p : WordProg, DecidesTotal p L)
    (hSP : InP S) (hinf : {x : Word | S x = true}.Infinite)
    (hsub : (∀ x, S x = true → L x = true) ∨ (∀ x, S x = true → complLang L x = true)) :
    HasPolyIOSpeedup L := by
  rcases hdec with ⟨pL, hpL⟩
  rcases hSP with ⟨c, d, pS, hpS⟩
  rcases hsub with hsub_pos | hsub_neg
  · let pFast : WordProg := .ite pS (.const [true]) pL
    refine ⟨c + 4, d, pFast, ?_, ?_⟩
    · intro x
      rcases hpL x with ⟨fL, hfL⟩
      by_cases hSx : S x = true
      · refine ⟨polyBound c d x.length + 3, ?_⟩
        have hb := evalBound_ite (t := .const [true]) (f := pL) (evalBound_of_evalWordProg (hpS x))
          (by simpa [hSx, boolToWord] using evalBound_const [x] [true])
        rw [hsub_pos x hSx]
        exact (hb.mono (by omega)).to_evalWordProg
      · have hSf : S x = false := Bool.eq_false_iff.mpr hSx
        refine ⟨polyBound c d x.length + fL + 1, ?_⟩
        have hb := evalBound_ite (t := .const [true]) (f := pL) (evalBound_of_evalWordProg (hpS x))
          (by simpa [hSf, boolToWord] using evalBound_of_evalWordProg hfL)
        exact hb.to_evalWordProg
    · apply hinf.mono
      intro x hx
      have hSx : S x = true := hx
      have hb := evalBound_ite (t := .const [true]) (f := pL) (evalBound_of_evalWordProg (hpS x))
        (by simpa [hSx, boolToWord] using evalBound_const [x] [true])
      have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
      have hmon : polyBound c d x.length + 2 + 1 ≤ polyBound (c + 4) d x.length := by
        simp only [polyBound]; nlinarith
      change (evalWordProg pFast x (polyBound (c + 4) d x.length)).isSome
      rw [(hb.mono hmon).to_evalWordProg]; rfl
  · let pFast : WordProg := .ite pS (.const []) pL
    refine ⟨c + 4, d, pFast, ?_, ?_⟩
    · intro x
      rcases hpL x with ⟨fL, hfL⟩
      by_cases hSx : S x = true
      · refine ⟨polyBound c d x.length + 2, ?_⟩
        have hb := evalBound_ite (t := .const []) (f := pL) (evalBound_of_evalWordProg (hpS x))
          (by simpa [hSx, boolToWord] using evalBound_const [x] [])
        have hLf : L x = false := by
          have hc := hsub_neg x hSx; simp [complLang] at hc; exact hc
        rw [hLf]
        exact (hb.mono (by omega)).to_evalWordProg
      · have hSf : S x = false := Bool.eq_false_iff.mpr hSx
        refine ⟨polyBound c d x.length + fL + 1, ?_⟩
        have hb := evalBound_ite (t := .const []) (f := pL) (evalBound_of_evalWordProg (hpS x))
          (by simpa [hSf, boolToWord] using evalBound_of_evalWordProg hfL)
        exact hb.to_evalWordProg
    · apply hinf.mono
      intro x hx
      have hSx : S x = true := hx
      have hb := evalBound_ite (t := .const []) (f := pL) (evalBound_of_evalWordProg (hpS x))
        (by simpa [hSx, boolToWord] using evalBound_const [x] [])
      have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
      have hmon : polyBound c d x.length + 1 + 1 ≤ polyBound (c + 4) d x.length := by
        simp only [polyBound]; nlinarith
      change (evalWordProg pFast x (polyBound (c + 4) d x.length)).isSome
      rw [(hb.mono hmon).to_evalWordProg]; rfl

/-- **Berman (1976) / Balcázar–Schöning Characterization:** For any decidable language `L`
that is both infinite and co-infinite, `P`-bi-immunity is equivalent to almost-everywhere
polynomial-time hardness (`IsPBiImmune L ↔ IsPolyHardAE L`). -/
theorem isPBiImmune_iff_isPolyHardAE_of_decidable {L : Lang}
    (hdec : ∃ p : WordProg, DecidesTotal p L)
    (hinf : {x : Word | L x = true}.Infinite)
    (hcoinf : {x : Word | complLang L x = true}.Infinite) :
    IsPBiImmune L ↔ IsPolyHardAE L := by
  constructor
  · exact isPBiImmune_imp_isPolyHardAE
  · intro hae
    refine ⟨⟨hinf, fun S hSP hsub => ?_⟩, ⟨hcoinf, fun S hSP hsub => ?_⟩⟩
    · by_contra hSinf
      have hio := infinite_p_subset_imp_hasPolyIOSpeedup hdec hSP hSinf (Or.inl hsub)
      exact (hasPolyIOSpeedup_iff_not_isPolyHardAE L).mp hio hae
    · by_contra hSinf
      have hio := infinite_p_subset_imp_hasPolyIOSpeedup hdec hSP hSinf (Or.inr hsub)
      exact (hasPolyIOSpeedup_iff_not_isPolyHardAE L).mp hio hae

/-- Berman's self-referential tag/padding set `ber76TagSet K A` for any pair of languages `K, A`:
on `z = pairWord e x`, simulates `decodeProg e` on `z` for `2 ^ z.length` steps; if it halts
with `y`, outputs `¬ K y` when `y.length ≤ z.length` (shrinking elimination), `¬ A x₀` at
the first colliding `x₀ <_{ll} x` when `y.length > z.length` (collision elimination), and `A x`
otherwise. -/
def ber76FirstCollision (q : WordProg) (e y : Word) (budget : Nat) : Nat → Option Word
  | 0 => none
  | k + 1 =>
    match ber76FirstCollision q e y budget k with
    | some x₀ => some x₀
    | none =>
      let cur := natToWord k
      if evalWordProg q (pairWord e cur) budget = some y then some cur else none

/-- Specification of `ber76FirstCollision`: returns `some x₀` iff `x₀` is the
`wordToNat`-least word with `wordToNat x₀ < limit` whose `budget`-bounded run of `q`
on `pairWord e x₀` equals `y`. -/
theorem ber76FirstCollision_spec (q : WordProg) (e y : Word) (budget limit : Nat) :
    (∀ x₀, ber76FirstCollision q e y budget limit = some x₀ →
      wordToNat x₀ < limit ∧
      evalWordProg q (pairWord e x₀) budget = some y ∧
      ∀ x', wordToNat x' < wordToNat x₀ →
        evalWordProg q (pairWord e x') budget ≠ some y) ∧
    (ber76FirstCollision q e y budget limit = none →
      ∀ x', wordToNat x' < limit →
        evalWordProg q (pairWord e x') budget ≠ some y) := by
  induction limit with
  | zero =>
    refine ⟨fun _ h => by simp [ber76FirstCollision] at h,
      fun _ x' hx' => by omega⟩
  | succ k ih =>
    cases hprev : ber76FirstCollision q e y budget k with
    | some x₀ =>
      obtain ⟨hlt, hev, hmin⟩ := ih.1 x₀ hprev
      refine ⟨fun x₁ h => ?_, fun h => by simp [ber76FirstCollision, hprev] at h⟩
      simp only [ber76FirstCollision, hprev, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_of_lt hlt, hev, hmin⟩
    | none =>
      have hnone := ih.2 hprev
      by_cases hcur : evalWordProg q (pairWord e (natToWord k)) budget = some y
      · refine ⟨fun x₁ h => ?_, fun h => by simp [ber76FirstCollision, hprev, hcur] at h⟩
        simp only [ber76FirstCollision, hprev, hcur, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by simp, hcur, fun x' hx' => ?_⟩
        rw [wordToNat_natToWord] at hx'
        exact hnone x' hx'
      · refine ⟨fun x₁ h => by simp [ber76FirstCollision, hprev, hcur] at h, fun _ x' hx' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with hlt | heq
        · exact hnone x' hlt
        · have : x' = natToWord k := by rw [← heq, natToWord_wordToNat]
          rw [this]; exact hcur

/-- Berman's self-diagonalizing tag language `ber76TagSet K A` for any `K` and `A`. -/
def ber76TagSet (K A : Lang) : Lang := fun z =>
  match unpairWord z with
  | none => false
  | some (e, x) =>
    match decodeProg e with
    | none => A x
    | some q =>
      match evalWordProg q z (2 ^ z.length) with
      | none => A x
      | some y =>
        if y.length ≤ z.length then !K y
        else
          match ber76FirstCollision q e y (2 ^ z.length) (wordToNat x) with
          | some x₀ => !A x₀
          | none => A x

end PNP.Ber76
