/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relativized Isomorphism, Padding, and Disjoint `NP`-Pairs (Homer–Selman 1992, Core 1)

This module establishes the concrete relativized complexity-theoretic foundation for the
formalization of Steven Homer and Alan L. Selman (1992), *"Oracles for Structural Properties:
The Isomorphism Problem and Public-Key Cryptography"*, *Journal of Computer and System Sciences*
**44**(2):287–301 (`doi:10.1016/0022-0000(92)90023-c`; conference version in *4th Annual
Structure in Complexity Theory Symposium (SCT '89)*, pp. 3–11, `doi:10.1109/sct.1989.41809`).

## Main Components

1. **Self-Delimiting Word Coding and Polynomial Bounds (Section 1):**
   Defines binary words (`Word := List Bool`), oracles (`Oracle := Word → Bool`), unary/pair
   codecs (`unary`, `pairNatWord`, `pairWord`), binary natural-number codecs (`natToBits`,
   `bitsToNat`), the length-lexicographic order (`wordRank`, `rankToWord`, `lenLexLt`), and
   polynomial clock bounds (`polyBound`).
2. **Concrete Countable Charged Relativized Programs (`OracleWordProg`, Section 2):**
   Defines a finite-syntax, bijectively enumerable oracle-program language (`encodeProg` /
   `decodeProg` with `decodeProg_encodeProg`) and exact remaining-fuel operational semantics
   (`runProg`) obeying query-count, query-length, output-length, oracle-agreement locality
   (`runProg_congr`), and fuel-shift monotonicity (`runProg_add_fuel`) laws.
3. **Relativized Complexity Classes & Closure Combinators (Section 3):**
   Defines `InFP A`, `InFPOpt A`, `InP A`, `InNP A`, `InCoNP A`, `InUP A`, `InSigma2 A`,
   `InEXP A`, `InNEXP A`, `InE A`, and `InNE A`, together with compositional closure combinators,
   `P^A ⊆ UP^A ⊆ NP^A ⊆ Σ_2^{P,A} ⊆ EXP^A ⊆ NEXP^A`, `E^A ⊆ EXP^A`, and the padding equivalence
   `E^A ⊆ Σ_2^{P,A} ↔ EXP^A ⊆ Σ_2^{P,A}`.
4. **Relativized Berman–Hartmanis Padding & Cantor–Bernstein Isomorphism (Section 4):**
   Defines `PolyManyOneRed A`, `IsLengthIncreasing`, `IsOneOne`, `IsPInvertible A`,
   `Poly1LiInvRed A`, `IsPaddable A`, and `PIsomorphic A`, and proves
   `berman_hartmanis_cantor_bernstein_iso` and `paddable_interRed_implies_pIsomorphic`.
5. **Disjoint `NP^A`-Pairs & `P^A`-Separability Consequences (Section 5):**
   Defines `DisjointNPPair A`, `IsPSeparable A`, and `NoPInseparableDisjointNPPairs A`, proving
   that the absence of `P^A`-inseparable disjoint `NP^A` pairs forces `NP^A ∩ coNP^A = P^A`,
   `UP^A = P^A`, `P^A`-invertibility of every `1-1` strictly length-increasing `FP^A` function,
   and closure of `NP^A`-complete sets under disjoint union (when `P^A ≠ NP^A`).
-/

set_option autoImplicit false

namespace PNP.HS92

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Bit-Vectors, and Polynomial Bounds -/

/-- Binary words over `{false, true}` representing inputs, witnesses, outputs, and oracle queries. -/
abbrev Word := List Bool

/-- Boolean oracle mapping binary words to truth values. -/
abbrev Oracle := Word → Bool

/-- Convert a `Bool` to a canonical truth word (`[true]` for `true`, `[]` for `false`). -/
def boolToWord (b : Bool) : Word := if b then [true] else []

/-- Interpret a word as a `Bool` (`true` iff non-empty). -/
def wordToBool (w : Word) : Bool := !w.isEmpty

/-- Round-trip identity `wordToBool (boolToWord b) = b`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by
  cases b <;> rfl

/-- Injectivity of `boolToWord`. -/
theorem boolToWord_injective {b₁ b₂ : Bool} (h : boolToWord b₁ = boolToWord b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToWord] at h ⊢

/-- Length bound for `boolToWord`. -/
theorem boolToWord_length_le (b : Bool) : (boolToWord b).length ≤ 1 := by
  cases b <;> simp [boolToWord]

/-- Unary self-delimiting prefix `1^n 0` of length `n + 1`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading unary prefix `1^n 0`, returning `some (n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnary`. -/
theorem parseUnary_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    parseUnary w = some (n, rest) → w = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: rs, n, rest, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary] at h
    cases hp : parseUnary rs with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [unary, List.replicate_succ, parseUnary_sound rs p.1 p.2 hp]

/-- Self-delimiting pairing of a natural number and a word: `unary e ++ x`. -/
def pairNatWord (e : Nat) (x : Word) : Word := unary e ++ x

/-- Inverse of `pairNatWord`. -/
def unpairNatWord (z : Word) : Option (Nat × Word) := parseUnary z

/-- Exact length of `pairNatWord e x`. -/
@[simp] theorem pairNatWord_length (e : Nat) (x : Word) :
    (pairNatWord e x).length = e + 1 + x.length := by simp [pairNatWord, Nat.add_assoc]

/-- Round-trip law for `pairNatWord` and `unpairNatWord`. -/
@[simp] theorem unpairNatWord_pairNatWord (e : Nat) (x : Word) :
    unpairNatWord (pairNatWord e x) = some (e, x) := parseUnary_unary_append e x

/-- Soundness of `unpairNatWord`. -/
theorem unpairNatWord_sound {z : Word} {e : Nat} {x : Word}
    (h : unpairNatWord z = some (e, x)) : z = pairNatWord e x := parseUnary_sound z e x h

/-- Injectivity of `pairNatWord`. -/
theorem pairNatWord_injective {e₁ e₂ : Nat} {x₁ x₂ : Word}
    (h : pairNatWord e₁ x₁ = pairNatWord e₂ x₂) : e₁ = e₂ ∧ x₁ = x₂ := by
  have h' := congrArg unpairNatWord h; simpa using h'

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by simp [pairWord]; omega

/-- Round-trip law for `pairWord` and `unpairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_unary_append]; simp

/-- Soundness of `unpairWord`. -/
theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) : z = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary z with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have htk : (p.2.take p.1).length = p.1 := List.length_take_of_le hle
      simp only [pairWord, htk, List.append_assoc, List.take_append_drop]
      exact parseUnary_sound z p.1 p.2 hp
    · cases h

/-- Injectivity of `pairWord`. -/
theorem pairWord_injective {x₁ x₂ y₁ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h; simpa using h'

/-- Second projection of `unpairWord` is strictly shorter than the input. -/
theorem unpairWord_snd_len_lt {z x y : Word} (h : unpairWord z = some (x, y)) :
    y.length < z.length := by rw [unpairWord_sound h, pairWord_length]; omega

/-- Little-endian binary representation of a natural number (`[]` for `0`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Decode a little-endian binary word back to a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Round-trip identity `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ k =>
      rw [natToBits, bitsToNat, ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hmod | hmod <;> simp [hmod] <;> omega

/-- Length bound `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ k =>
      rw [natToBits, List.length_cons]
      have := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega)); omega

/-- Logarithmic length bound `(natToBits n).length ≤ Nat.log 2 n + 1`. -/
theorem natToBits_length_le_log (n : Nat) : (natToBits n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ k =>
      by_cases hk : k = 0
      · subst hk; simp [natToBits]
      · rw [natToBits, List.length_cons]
        have hih := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
        have hlog : Nat.log 2 (k + 1) = Nat.log 2 ((k + 1) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) (by omega)
        omega

/-- Encode an optional word as a binary word: `none ↦ []`, `some w ↦ true :: w`. -/
def encodeOptWord : Option Word → Word
  | none => []
  | some w => true :: w

/-- Inverse of `encodeOptWord`. -/
def decodeOptWord : Word → Option Word
  | [] => none
  | _ :: w => some w

/-- Round-trip law for `encodeOptWord` and `decodeOptWord`. -/
@[simp] theorem decodeOptWord_encodeOptWord (o : Option Word) :
    decodeOptWord (encodeOptWord o) = o := by cases o <;> rfl

/-- Length-lexicographic rank of a binary word (`Word ≃ Nat`). -/
def wordRank (w : Word) : Nat := (2 ^ w.length - 1) + bitsToNat w.reverse

/-- Big-endian bit value bound `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

/-- Fixed-width big-endian binary encoding of `n` in `k` bits. -/
def natToFixedBitsBE : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => natToFixedBitsBE k (n / 2) ++ [n % 2 == 1]

/-- Exact length of `natToFixedBitsBE k n`. -/
@[simp] theorem natToFixedBitsBE_length (k n : Nat) : (natToFixedBitsBE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToFixedBitsBE, ih]

/-- Value of `(natToFixedBitsBE k n).reverse` equals `n % 2 ^ k`. -/
theorem bitsToNat_reverse_natToFixedBitsBE (k n : Nat) :
    bitsToNat (natToFixedBitsBE k n).reverse = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [natToFixedBitsBE, bitsToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToFixedBitsBE, List.reverse_append, List.reverse_singleton,
      List.singleton_append, bitsToNat, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Exact recovery of `w` from `natToFixedBitsBE w.length (bitsToNat w.reverse)`. -/
theorem natToFixedBitsBE_bitsToNat_reverse (w : Word) :
    natToFixedBitsBE w.length (bitsToNat w.reverse) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    simp only [List.length_append, List.length_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, bitsToNat, natToFixedBitsBE]
    cases b with
    | false =>
      have hdiv : (0 + 2 * bitsToNat xs.reverse) / 2 = bitsToNat xs.reverse := by omega
      have hmod : (0 + 2 * bitsToNat xs.reverse) % 2 = 0 := by omega
      change natToFixedBitsBE xs.length ((0 + 2 * bitsToNat xs.reverse) / 2) ++
        [(0 + 2 * bitsToNat xs.reverse) % 2 == 1] = xs ++ [false]
      rw [hdiv, hmod, ih]; rfl
    | true =>
      have hdiv : (1 + 2 * bitsToNat xs.reverse) / 2 = bitsToNat xs.reverse := by omega
      have hmod : (1 + 2 * bitsToNat xs.reverse) % 2 = 1 := by omega
      change natToFixedBitsBE xs.length ((1 + 2 * bitsToNat xs.reverse) / 2) ++
        [(1 + 2 * bitsToNat xs.reverse) % 2 == 1] = xs ++ [true]
      rw [hdiv, hmod, ih]; rfl

/-- Inverse of `wordRank`: recover the `r`-th binary word in length-lexicographic order. -/
def rankToWord (r : Nat) : Word :=
  let len := Nat.log 2 (r + 1)
  natToFixedBitsBE len (r + 1 - 2 ^ len)

/-- `wordRank` is strictly injective (`rankToWord (wordRank w) = w`). -/
@[simp] theorem rankToWord_wordRank (w : Word) : rankToWord (wordRank w) = w := by
  dsimp only [rankToWord, wordRank]
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
  have hlt : bitsToNat w.reverse < 2 ^ w.length := by
    simpa [List.length_reverse] using bitsToNat_lt_two_pow w.reverse
  have hsum : 2 ^ w.length - 1 + bitsToNat w.reverse + 1 = 2 ^ w.length + bitsToNat w.reverse := by
    omega
  have hlog : Nat.log 2 (2 ^ w.length - 1 + bitsToNat w.reverse + 1) = w.length := by
    rw [hsum]
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ]; omega))
    · exact Nat.le_log_of_pow_le (by omega) (by omega)
  rw [hlog, hsum, Nat.add_sub_cancel_left]
  exact natToFixedBitsBE_bitsToNat_reverse w

/-- `wordRank` is injective on `Word`. -/
theorem wordRank_injective {w₁ w₂ : Word} (h : wordRank w₁ = wordRank w₂) : w₁ = w₂ := by
  have h' := congrArg rankToWord h; simpa using h'

/-- `wordRank (rankToWord r) = r` (surjectivity of `wordRank`). -/
@[simp] theorem wordRank_rankToWord (r : Nat) : wordRank (rankToWord r) = r := by
  unfold rankToWord wordRank
  set len := Nat.log 2 (r + 1)
  have hlo : 2 ^ len ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : r + 1 < 2 ^ (len + 1) := Nat.lt_pow_succ_log_self (by omega) (r + 1)
  have hsub : r + 1 - 2 ^ len < 2 ^ len := by rw [Nat.pow_succ] at hhi; omega
  have hpos : 1 ≤ 2 ^ len := Nat.one_le_pow _ _ (by omega)
  rw [natToFixedBitsBE_length, bitsToNat_reverse_natToFixedBitsBE, Nat.mod_eq_of_lt hsub]
  omega

/-- Strict length-lexicographic order on `Word`: `x < y ↔ wordRank x < wordRank y`. -/
def lenLexLt (x y : Word) : Prop := wordRank x < wordRank y

/-- Length monotonicity of `wordRank`. -/
theorem wordRank_lt_of_len_lt {x y : Word} (h : x.length < y.length) : wordRank x < wordRank y := by
  unfold wordRank
  have hx : bitsToNat x.reverse < 2 ^ x.length := by
    simpa [List.length_reverse] using bitsToNat_lt_two_pow x.reverse
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (x.length + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) h
  have h3 : 2 ^ (x.length + 1) = 2 ^ x.length + 2 ^ x.length := by ring
  omega

/-- Contrapositive: `wordRank x ≤ wordRank y → x.length ≤ y.length`. -/
theorem len_le_of_wordRank_le {x y : Word} (h : wordRank x ≤ wordRank y) : x.length ≤ y.length := by
  by_contra hgt
  have := wordRank_lt_of_len_lt (show y.length < x.length by omega); omega

/-- Upper bound `wordRank w < 2 ^ (w.length + 1)`. -/
theorem wordRank_lt_two_pow_succ (w : Word) : wordRank w < 2 ^ (w.length + 1) := by
  unfold wordRank
  have hx : bitsToNat w.reverse < 2 ^ w.length := by
    simpa [List.length_reverse] using bitsToNat_lt_two_pow w.reverse
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]; omega

/-- Predecessor in length-lexicographic order (`[]` maps to `[]`). -/
def prevLenLex (w : Word) : Word :=
  match wordRank w with
  | 0 => []
  | r + 1 => rankToWord r

/-- Positive polynomial clock bound `polyBound c d n = (c + 1) * (n + 2) ^ d`. -/
def polyBound (c d n : Nat) : Nat := (c + 1) * (n + 2) ^ d

/-- `polyBound` is always strictly positive. -/
theorem polyBound_pos (c d n : Nat) : 1 ≤ polyBound c d n := by
  unfold polyBound; have := Nat.one_le_pow d (n + 2) (by omega); nlinarith

/-- Monotonicity of `polyBound` in `n`. -/
theorem polyBound_mono_n {c d n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

/-- Monotonicity of `polyBound` in `c` and `d`. -/
theorem polyBound_mono_cd {c₁ c₂ d₁ d₂ n : Nat} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    polyBound c₁ d₁ n ≤ polyBound c₂ d₂ n :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hd)

/-- Linear lower bound `n + 1 ≤ polyBound c (d + 1) n`. -/
theorem add_one_le_polyBound_succ (c d n : Nat) : n + 1 ≤ polyBound c (d + 1) n := by
  unfold polyBound
  have h1 : n + 2 ≤ (n + 2) ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n + 2) (by omega : 1 ≤ d + 1)
  nlinarith

/-- Sum of two polynomial bounds is dominated by a single `polyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂ + 1) (max d₁ d₂) n := by
  unfold polyBound
  have h1 : (n + 2) ^ d₁ ≤ (n + 2) ^ max d₁ d₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 2) ^ d₂ ≤ (n + 2) ^ max d₁ d₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  nlinarith

/-- Product of two polynomial bounds is dominated by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤ polyBound ((c₁ + 1) * (c₂ + 1)) (d₁ + d₂) n := by
  unfold polyBound; rw [Nat.pow_add]
  have h1 : (c₁ + 1) * (n + 2) ^ d₁ * ((c₂ + 1) * (n + 2) ^ d₂) =
      ((c₁ + 1) * (c₂ + 1)) * ((n + 2) ^ d₁ * (n + 2) ^ d₂) := by ring
  rw [h1]; exact Nat.mul_le_mul_right _ (by omega)

/-- Composition of two polynomial bounds is dominated by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤
      polyBound ((c₁ + 1) * (c₂ + 3) ^ d₁) (d₁ * d₂) n := by
  unfold polyBound
  have hbase : (c₂ + 1) * (n + 2) ^ d₂ + 2 ≤ (c₂ + 3) * (n + 2) ^ d₂ := by
    have := Nat.one_le_pow d₂ (n + 2) (by omega); nlinarith
  have hpow : ((c₂ + 1) * (n + 2) ^ d₂ + 2) ^ d₁ ≤ ((c₂ + 3) * (n + 2) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d₂ d₁] at hpow
  have hmul := Nat.mul_le_mul_left (c₁ + 1) hpow
  have hre : (c₁ + 1) * ((c₂ + 3) ^ d₁ * (n + 2) ^ (d₁ * d₂)) =
      ((c₁ + 1) * (c₂ + 3) ^ d₁) * (n + 2) ^ (d₁ * d₂) := by ring
  rw [hre] at hmul
  exact le_trans hmul (Nat.mul_le_mul_right _ (by omega))

/-! ## Section 2: Concrete Countable Charged Relativized Program Model (`OracleWordProg`) -/

/-- Primitive deterministic word operations available inside `OracleWordProg`. -/
inductive WordPrim : Type where
  | fst
  | snd
  | unpairNatFst
  | unpairNatSnd
  | consBit (b : Bool)
  | tail
  | isNonEmpty
  | boolNot
  | eqPair
  | leLenPair
  | appendPair
  | unaryOfLen
  | polyPad (c d : Nat)
  | prevLenLexOp
  | getBitPair
  | revWord
  | dropPair
  | takePair
  | lenToBits
  | tagBand (b0 b1 : Bool)
  | natRankToWord
  | wordToRankBits
  | unpairNatCode
  | pairNatWordOp
  | expPad (c d : Nat)
  deriving DecidableEq

/-- Evaluate a primitive deterministic word operation. -/
def evalPrim : WordPrim → Word → Word
  | .fst, z => match unpairWord z with | some (a, _) => a | none => []
  | .snd, z => match unpairWord z with | some (_, b) => b | none => []
  | .unpairNatFst, z => match unpairNatWord z with | some (e, _) => natToBits e | none => []
  | .unpairNatSnd, z => match unpairNatWord z with | some (_, x) => x | none => []
  | .consBit b, w => b :: w
  | .tail, w => w.tail
  | .isNonEmpty, w => boolToWord (!w.isEmpty)
  | .boolNot, w => boolToWord w.isEmpty
  | .eqPair, z =>
    match unpairWord z with | some (a, b) => boolToWord (a == b) | none => []
  | .leLenPair, z =>
    match unpairWord z with | some (a, b) => boolToWord (a.length ≤ b.length) | none => []
  | .appendPair, z =>
    match unpairWord z with | some (a, b) => a ++ b | none => []
  | .unaryOfLen, w => List.replicate w.length true
  | .polyPad c d, w => List.replicate (polyBound c d w.length) true
  | .prevLenLexOp, w => prevLenLex w
  | .getBitPair, z =>
    match unpairWord z with | some (x, idx) => boolToWord (x.getD idx.length false) | none => []
  | .revWord, w => w.reverse
  | .dropPair, z =>
    match unpairWord z with | some (x, k) => x.drop k.length | none => []
  | .takePair, z =>
    match unpairWord z with | some (x, k) => x.take k.length | none => []
  | .lenToBits, w => natToBits w.length
  | .tagBand b0 b1, w => b0 :: b1 :: w
  | .natRankToWord, w => rankToWord (bitsToNat w)
  | .wordToRankBits, w => natToBits (wordRank w)
  | .unpairNatCode, z =>
    match unpairNatWord z with
    | some (e, x) =>
      let code := e.unpair.1
      let cd := e.unpair.2
      let c := cd.unpair.1
      let d := cd.unpair.2
      pairWord (natToBits code) (pairWord (natToBits (polyBound c d z.length)) (pairWord x z))
    | none => []
  | .pairNatWordOp, z =>
    match unpairWord z with | some (eBits, x) => pairNatWord (bitsToNat eBits) x | none => []
  | .expPad c d, w => List.replicate (2 ^ polyBound c d w.length) true

/-- Explicit fuel cost charged by `evalPrim op x` (always `≥ max (evalPrim op x).length x.length + 1`). -/
def primCost (op : WordPrim) (x : Word) : Nat := max (evalPrim op x).length x.length + 1

/-- Every primitive operation charges strictly more fuel than its output length. -/
theorem evalPrim_length_lt_primCost (op : WordPrim) (x : Word) :
    (evalPrim op x).length < primCost op x := by unfold primCost; omega

/-- Deterministic finite-automaton transition loop used by `OracleWordProg.runDFA`. -/
def runDFALoop (tf tt : List Nat) : Nat → Word → Nat
  | st, [] => st
  | st, false :: xs => runDFALoop tf tt (tf.getD st 0) xs
  | st, true :: xs => runDFALoop tf tt (tt.getD st 0) xs

/-- Concrete countable relativized program syntax with explicit loops, DFA execution, and
universal clocked self-simulation. -/
inductive OracleWordProg : Type where
  | id
  | const (w : Word)
  | prim (op : WordPrim)
  | seq (p₁ p₂ : OracleWordProg)
  | pair (p₁ p₂ : OracleWordProg)
  | ifNonEmpty (c t e : OracleWordProg)
  | query (p : OracleWordProg)
  | loop (step : OracleWordProg)
  | runDFA (start : Nat) (acc : List Bool) (tf tt : List Nat)
  | simClocked
  deriving DecidableEq

/-- Encode a `List Nat` bijectively into `Nat`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Decode a `Nat` back to `List Nat`. -/
def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 =>
    have _ : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    n.unpair.1 :: decodeNatList n.unpair.2
termination_by n => n

/-- Round-trip law for `encodeNatList`/`decodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List Nat) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => simp [encodeNatList, decodeNatList]
  | cons a as ih => simp [encodeNatList, decodeNatList, ih]

/-- Encode a `WordPrim` injectively as `Nat`. -/
def encodeWordPrim : WordPrim → Nat
  | .fst => 0 | .snd => 1 | .unpairNatFst => 2 | .unpairNatSnd => 3
  | .consBit false => 4 | .consBit true => 5 | .tail => 6 | .isNonEmpty => 7
  | .boolNot => 8 | .eqPair => 9 | .leLenPair => 10 | .appendPair => 11
  | .unaryOfLen => 12 | .prevLenLexOp => 13 | .getBitPair => 14 | .revWord => 15
  | .dropPair => 16 | .takePair => 17 | .lenToBits => 18
  | .tagBand false false => 19 | .tagBand false true => 20
  | .tagBand true false => 21 | .tagBand true true => 22
  | .natRankToWord => 23 | .wordToRankBits => 24
  | .unpairNatCode => 25 | .pairNatWordOp => 26
  | .polyPad c d => Nat.pair 0 (Nat.pair c d) + 27
  | .expPad c d => Nat.pair 1 (Nat.pair c d) + 27

/-- Decode a `Nat` back to `WordPrim`. -/
def decodeWordPrim : Nat → WordPrim
  | 0 => .fst | 1 => .snd | 2 => .unpairNatFst | 3 => .unpairNatSnd
  | 4 => .consBit false | 5 => .consBit true | 6 => .tail | 7 => .isNonEmpty
  | 8 => .boolNot | 9 => .eqPair | 10 => .leLenPair | 11 => .appendPair
  | 12 => .unaryOfLen | 13 => .prevLenLexOp | 14 => .getBitPair | 15 => .revWord
  | 16 => .dropPair | 17 => .takePair | 18 => .lenToBits
  | 19 => .tagBand false false | 20 => .tagBand false true
  | 21 => .tagBand true false | 22 => .tagBand true true
  | 23 => .natRankToWord | 24 => .wordToRankBits
  | 25 => .unpairNatCode | 26 => .pairNatWordOp
  | k + 27 =>
    if k.unpair.1 = 0 then .polyPad k.unpair.2.unpair.1 k.unpair.2.unpair.2
    else .expPad k.unpair.2.unpair.1 k.unpair.2.unpair.2

/-- Round-trip law `decodeWordPrim (encodeWordPrim op) = op`. -/
@[simp] theorem decodeWordPrim_encodeWordPrim (op : WordPrim) :
    decodeWordPrim (encodeWordPrim op) = op := by
  cases op with
  | consBit b => cases b <;> rfl
  | tagBand b0 b1 => cases b0 <;> cases b1 <;> rfl
  | polyPad c d => simp [encodeWordPrim, decodeWordPrim]
  | expPad c d => simp [encodeWordPrim, decodeWordPrim]
  | _ => rfl

/-- Encode an `OracleWordProg` injectively as `Nat`. -/
def encodeProg : OracleWordProg → Nat
  | .id => 0
  | .simClocked => 1
  | .const w => Nat.pair 2 (wordRank w) + 2
  | .prim op => Nat.pair 3 (encodeWordPrim op) + 2
  | .seq p₁ p₂ => Nat.pair 4 (Nat.pair (encodeProg p₁) (encodeProg p₂)) + 2
  | .pair p₁ p₂ => Nat.pair 5 (Nat.pair (encodeProg p₁) (encodeProg p₂)) + 2
  | .ifNonEmpty c t e =>
    Nat.pair 6 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e))) + 2
  | .query p => Nat.pair 7 (encodeProg p) + 2
  | .loop step => Nat.pair 8 (encodeProg step) + 2
  | .runDFA st acc tf tt =>
    Nat.pair 9 (Nat.pair st (Nat.pair (wordRank acc)
      (Nat.pair (encodeNatList tf) (encodeNatList tt)))) + 2

/-- Decode a `Nat` back to `OracleWordProg`. -/
def decodeProg : Nat → OracleWordProg
  | 0 => .id
  | 1 => .simClocked
  | n + 2 =>
    let tag := n.unpair.1
    let body := n.unpair.2
    have hbody : body < n + 2 := by have := Nat.unpair_right_le n; omega
    match tag with
    | 2 => .const (rankToWord body)
    | 3 => .prim (decodeWordPrim body)
    | 4 =>
      have _ : body.unpair.1 < n + 2 := lt_of_le_of_lt (Nat.unpair_left_le body) hbody
      have _ : body.unpair.2 < n + 2 := lt_of_le_of_lt (Nat.unpair_right_le body) hbody
      .seq (decodeProg body.unpair.1) (decodeProg body.unpair.2)
    | 5 =>
      have _ : body.unpair.1 < n + 2 := lt_of_le_of_lt (Nat.unpair_left_le body) hbody
      have _ : body.unpair.2 < n + 2 := lt_of_le_of_lt (Nat.unpair_right_le body) hbody
      .pair (decodeProg body.unpair.1) (decodeProg body.unpair.2)
    | 6 =>
      have _ : body.unpair.1 < n + 2 := lt_of_le_of_lt (Nat.unpair_left_le body) hbody
      have h23 : body.unpair.2 < n + 2 := lt_of_le_of_lt (Nat.unpair_right_le body) hbody
      have _ : body.unpair.2.unpair.1 < n + 2 :=
        lt_of_le_of_lt (Nat.unpair_left_le body.unpair.2) h23
      have _ : body.unpair.2.unpair.2 < n + 2 :=
        lt_of_le_of_lt (Nat.unpair_right_le body.unpair.2) h23
      .ifNonEmpty (decodeProg body.unpair.1) (decodeProg body.unpair.2.unpair.1)
        (decodeProg body.unpair.2.unpair.2)
    | 7 => .query (decodeProg body)
    | 8 => .loop (decodeProg body)
    | 9 =>
      let st := body.unpair.1; let r1 := body.unpair.2; let r2 := r1.unpair.2
      .runDFA st (rankToWord r1.unpair.1) (decodeNatList r2.unpair.1) (decodeNatList r2.unpair.2)
    | _ => .id
termination_by n => n

/-- Round-trip identity `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleWordProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | id => simp [encodeProg, decodeProg]
  | simClocked => simp [encodeProg, decodeProg]
  | const w => simp [encodeProg, decodeProg]
  | prim op => simp [encodeProg, decodeProg]
  | seq p₁ p₂ ih₁ ih₂ => simp [encodeProg, decodeProg, ih₁, ih₂]
  | pair p₁ p₂ ih₁ ih₂ => simp [encodeProg, decodeProg, ih₁, ih₂]
  | ifNonEmpty c t e ihc iht ihe => simp [encodeProg, decodeProg, ihc, iht, ihe]
  | query p ih => simp [encodeProg, decodeProg, ih]
  | loop step ih => simp [encodeProg, decodeProg, ih]
  | runDFA st acc tf tt => simp [encodeProg, decodeProg]

/-- Auxiliary syntactic size of an `OracleWordProg`. -/
def progSize : OracleWordProg → Nat
  | .id => 1
  | .const _ => 1
  | .prim _ => 1
  | .runDFA _ _ _ _ => 1
  | .simClocked => 1
  | .seq p₁ p₂ => progSize p₁ + progSize p₂ + 1
  | .pair p₁ p₂ => progSize p₁ + progSize p₂ + 1
  | .ifNonEmpty c t e => progSize c + progSize t + progSize e + 1
  | .query p => progSize p + 1
  | .loop p => progSize p + 1

/-- Concrete charged operational semantics `runProg A p x fuel` returning
`(output, remainingFuel, queriesAsked)`. -/
def runProg (A : Oracle) (p : OracleWordProg) (x : Word) (fuel : Nat) :
    Option Word × Nat × List Word :=
  match p with
  | .id =>
    if 1 ≤ fuel then (some x, fuel - 1, []) else (none, 0, [])
  | .const w =>
    if w.length + 1 ≤ fuel then (some w, fuel - (w.length + 1), []) else (none, 0, [])
  | .prim op =>
    let cost := primCost op x
    if cost ≤ fuel then (some (evalPrim op x), fuel - cost, []) else (none, 0, [])
  | .runDFA start acc tf tt =>
    let cost := x.length + 1
    if cost ≤ fuel then
      (some (boolToWord (acc.getD (runDFALoop tf tt start x) false)), fuel - cost, [])
    else (none, 0, [])
  | .seq p₁ p₂ =>
    match runProg A p₁ x fuel with
    | (none, rem₁, qs₁) => (none, rem₁, qs₁)
    | (some y₁, rem₁, qs₁) =>
      if _hrem : rem₁ ≤ fuel then
        let r2 := runProg A p₂ y₁ rem₁
        (r2.1, r2.2.1, qs₁ ++ r2.2.2)
      else (none, 0, qs₁)
  | .pair p₁ p₂ =>
    match runProg A p₁ x fuel with
    | (none, rem₁, qs₁) => (none, rem₁, qs₁)
    | (some y₁, rem₁, qs₁) =>
      if _hrem : rem₁ ≤ fuel then
        match runProg A p₂ x rem₁ with
        | (none, rem₂, qs₂) => (none, rem₂, qs₁ ++ qs₂)
        | (some y₂, rem₂, qs₂) =>
          let extra := y₁.length + y₂.length + 1
          if extra ≤ rem₂ then
            (some (pairWord y₁ y₂), rem₂ - extra, qs₁ ++ qs₂)
          else (none, 0, qs₁ ++ qs₂)
      else (none, 0, qs₁)
  | .ifNonEmpty c t e =>
    match runProg A c x fuel with
    | (none, remc, qsc) => (none, remc, qsc)
    | (some cv, remc, qsc) =>
      if _hrem : remc ≤ fuel then
        if cv.isEmpty then
          let re := runProg A e x remc; (re.1, re.2.1, qsc ++ re.2.2)
        else
          let rt := runProg A t x remc; (rt.1, rt.2.1, qsc ++ rt.2.2)
      else (none, 0, qsc)
  | .query p₁ =>
    match runProg A p₁ x fuel with
    | (none, rem₁, qs₁) => (none, rem₁, qs₁)
    | (some q, rem₁, qs₁) =>
      if q.length + 1 ≤ rem₁ then
        (some (boolToWord (A q)), rem₁ - (q.length + 1), qs₁ ++ [q])
      else (none, 0, qs₁)
  | .loop step =>
    match fuel with
    | 0 => (none, 0, [])
    | fuel' + 1 =>
      match unpairWord x with
      | none => (some [], fuel', [])
      | some ([], st) => (some st, fuel', [])
      | some (_ :: rest, st) =>
        if _hpad : 2 * rest.length + 1 ≤ fuel' then
          match runProg A step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) with
          | (none, rem₁, qs₁) => (none, rem₁, qs₁)
          | (some st', rem₁, qs₁) =>
            if _hrem : rem₁ ≤ fuel' - (2 * rest.length + 1) then
              let r2 := runProg A (.loop step) (pairWord rest st') rem₁
              (r2.1, r2.2.1, qs₁ ++ r2.2.2)
            else (none, 0, qs₁)
        else (none, 0, [])
  | .simClocked =>
    match unpairWord x with
    | some (codeW, rest) =>
      match unpairWord rest with
      | some (budW, inp) =>
        if _hbud : bitsToNat budW + 1 ≤ fuel then
          let sub := runProg A (decodeProg (bitsToNat codeW)) inp (bitsToNat budW)
          let out := encodeOptWord sub.1
          let cost := bitsToNat budW + out.length + 1
          if cost ≤ fuel then (some out, fuel - cost, sub.2.2) else (none, 0, sub.2.2)
        else (none, 0, [])
      | none => if 1 ≤ fuel then (some [], fuel - 1, []) else (none, 0, [])
    | none => if 1 ≤ fuel then (some [], fuel - 1, []) else (none, 0, [])
termination_by (fuel, progSize p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (exact Prod.Lex.left _ _ (by omega))
    | (exact Prod.Lex.right _ (by simp only [progSize]; omega))
    | (cases eq_or_lt_of_le ‹_ ≤ _› with
        | inl h => rw [h]; exact Prod.Lex.right _ (by simp only [progSize]; omega)
        | inr h => exact Prod.Lex.left _ _ h)

-- Well-founded lexicographic induction principle on `(fuel, progSize p)`.
private theorem prog_lex_ind (P : Nat → OracleWordProg → Prop)
    (ih : ∀ fuel p,
      (∀ f' p', f' < fuel ∨ (f' = fuel ∧ progSize p' < progSize p) → P f' p') → P fuel p) :
    ∀ fuel p, P fuel p := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ihF =>
    intro p
    generalize hs : progSize p = s
    induction s using Nat.strong_induction_on generalizing p with
    | h s ihS =>
      apply ih fuel p; intro f' p' hlt
      rcases hlt with hf | ⟨rfl, hp⟩
      · exact ihF f' hf p'
      · rw [hs] at hp; exact ihS (progSize p') hp p' rfl

/-- Core operational invariants of `runProg`: remaining fuel `≤ fuel`, query count plus remaining
fuel `≤ fuel`, every query has length `< fuel`, and output length satisfies the telescoping bound
`y.length ≤ x.length + (fuel - rem)`. -/
theorem runProg_invariants (A : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (x : Word),
      let r := runProg A p x fuel
      r.2.1 ≤ fuel ∧
      r.2.2.length + r.2.1 ≤ fuel ∧
      (∀ q ∈ r.2.2, q.length < fuel) ∧
      (∀ y, r.1 = some y → y.length ≤ x.length + (fuel - r.2.1)) := by
  refine prog_lex_ind (fun fuel p => ∀ x, _) ?_
  intro fuel p ih x
  cases p with
  | id =>
    rw [runProg]; split_ifs <;> dsimp only
    · exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; omega⟩
    · exact ⟨by omega, by simp, by simp, by simp⟩
  | const w =>
    rw [runProg]; split_ifs <;> dsimp only
    · exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; omega⟩
    · exact ⟨by omega, by simp, by simp, by simp⟩
  | prim op =>
    rw [runProg]; dsimp only; split_ifs <;> dsimp only
    · have := evalPrim_length_lt_primCost op x
      exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; omega⟩
    · exact ⟨by omega, by simp, by simp, by simp⟩
  | runDFA start acc tf tt =>
    rw [runProg]; dsimp only; split_ifs <;> dsimp only
    · have := boolToWord_length_le (acc.getD (runDFALoop tf tt start x) false)
      exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; omega⟩
    · exact ⟨by omega, by simp, by simp, by simp⟩
  | seq p₁ p₂ =>
    have h1 := ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x
    rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hrem1, hq1, hql1, hout1⟩
      cases res₁ with
      | none => exact ⟨hrem1, hq1, hql1, by simp⟩
      | some y₁ =>
        simp only [hrem1, ↓reduceDIte]
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.seq p₁ p₂)) := by
          cases eq_or_lt_of_le hrem1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        rcases ih rem₁ p₂ hlt2 y₁ with ⟨hrem2, hq2, hql2, hout2⟩
        have hy1 := hout1 y₁ rfl
        refine ⟨le_trans hrem2 hrem1, by simp; omega, ?_, fun y hy => by have := hout2 y hy; omega⟩
        intro q hq; simp only [List.mem_append] at hq
        rcases hq with hq | hq
        · exact hql1 q hq
        · exact lt_of_lt_of_le (hql2 q hq) hrem1
  | pair p₁ p₂ =>
    have h1 := ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x
    rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hrem1, hq1, hql1, hout1⟩
      cases res₁ with
      | none => exact ⟨hrem1, hq1, hql1, by simp⟩
      | some y₁ =>
        simp only [hrem1, ↓reduceDIte]
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.pair p₁ p₂)) := by
          cases eq_or_lt_of_le hrem1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        have h2 := ih rem₁ p₂ hlt2 x
        cases hr2 : runProg A p₂ x rem₁ with
        | mk res₂ rest₂ =>
          rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at h2; dsimp only at h2 ⊢
          rcases h2 with ⟨hrem2, hq2, hql2, hout2⟩
          cases res₂ with
          | none =>
            refine ⟨le_trans hrem2 hrem1, by simp; omega, ?_, by simp⟩
            intro q hq; simp only [List.mem_append] at hq
            rcases hq with hq | hq
            · exact hql1 q hq
            · exact lt_of_lt_of_le (hql2 q hq) hrem1
          | some y₂ =>
            dsimp only; split_ifs <;> dsimp only
            · have hy1 := hout1 y₁ rfl; have hy2 := hout2 y₂ rfl
              refine ⟨by omega, by simp; omega, ?_, ?_⟩
              · intro q hq; simp only [List.mem_append] at hq
                rcases hq with hq | hq
                · exact hql1 q hq
                · exact lt_of_lt_of_le (hql2 q hq) hrem1
              · intro y hy; cases hy; simp only [pairWord_length]; omega
            · refine ⟨by omega, by simp; omega, ?_, by simp⟩
              intro q hq; simp only [List.mem_append] at hq
              rcases hq with hq | hq
              · exact hql1 q hq
              · exact lt_of_lt_of_le (hql2 q hq) hrem1
  | ifNonEmpty c t e =>
    have hc := ih fuel c (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x
    rw [runProg]
    cases hrc : runProg A c x fuel with
    | mk resc restc =>
      rcases restc with ⟨remc, qsc⟩; rw [hrc] at hc; dsimp only at hc ⊢
      rcases hc with ⟨hremc, hqc, hqlc, _⟩
      cases resc with
      | none => exact ⟨hremc, hqc, hqlc, by simp⟩
      | some cv =>
        simp only [hremc, ↓reduceDIte]; split_ifs <;> dsimp only
        · have hlte : remc < fuel ∨ (remc = fuel ∧ progSize e < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hremc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          rcases ih remc e hlte x with ⟨hreme, hqe, hqle, houte⟩
          refine ⟨le_trans hreme hremc, by simp; omega, ?_, fun y hy => by have := houte y hy; omega⟩
          intro q hq; simp only [List.mem_append] at hq
          rcases hq with hq | hq
          · exact hqlc q hq
          · exact lt_of_lt_of_le (hqle q hq) hremc
        · have hltt : remc < fuel ∨ (remc = fuel ∧ progSize t < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hremc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          rcases ih remc t hltt x with ⟨hremt, hqt, hqlt, houtt⟩
          refine ⟨le_trans hremt hremc, by simp; omega, ?_, fun y hy => by have := houtt y hy; omega⟩
          intro q hq; simp only [List.mem_append] at hq
          rcases hq with hq | hq
          · exact hqlc q hq
          · exact lt_of_lt_of_le (hqlt q hq) hremc
  | query p₁ =>
    have h1 := ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x
    rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at h1; dsimp only at h1 ⊢
      rcases h1 with ⟨hrem1, hq1, hql1, _⟩
      cases res₁ with
      | none => exact ⟨hrem1, hq1, hql1, by simp⟩
      | some q =>
        dsimp only; split_ifs <;> dsimp only
        · have := boolToWord_length_le (A q)
          refine ⟨by omega, by simp; omega, ?_, fun y hy => by cases hy; omega⟩
          intro q' hq'; simp only [List.mem_append, List.mem_singleton] at hq'
          rcases hq' with hq' | rfl
          · exact hql1 q' hq'
          · omega
        · exact ⟨by omega, by omega, hql1, by simp⟩
  | loop step =>
    cases fuel with
    | zero => rw [runProg]; dsimp only; exact ⟨by omega, by simp, by simp, by simp⟩
    | succ fuel' =>
      rw [runProg]
      cases hu : unpairWord x with
      | none => dsimp only; exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; simp⟩
      | some cst =>
        rcases cst with ⟨cnt, st⟩
        have hstlt : st.length < x.length := unpairWord_snd_len_lt hu
        cases cnt with
        | nil => dsimp only; exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; omega⟩
        | cons b rest =>
          dsimp only; split_ifs with hpad
          · have h1 := ih (fuel' - (2 * rest.length + 1)) step (Or.inl (by omega))
              (pairWord (true :: rest) st)
            cases hr1 : runProg A step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) with
            | mk res₁ rest₁ =>
              rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at h1; dsimp only at h1 ⊢
              rcases h1 with ⟨hrem1, hq1, hql1, hout1⟩
              cases res₁ with
              | none =>
                dsimp only
                exact ⟨by omega, by omega, fun q hq => by have := hql1 q hq; omega, by simp⟩
              | some st' =>
                simp only [hrem1, ↓reduceDIte]
                rcases ih rem₁ (.loop step) (Or.inl (by omega)) (pairWord rest st') with
                  ⟨hrem2, hq2, hql2, hout2⟩
                have hxs := unpairWord_sound hu
                have hy1 := hout1 st' rfl
                rw [hxs] at *
                simp only [pairWord_length, List.length_cons] at hy1 ⊢
                refine ⟨by omega, by simp; omega, ?_, ?_⟩
                · intro q hq; simp only [List.mem_append] at hq
                  rcases hq with hq | hq
                  · have := hql1 q hq; omega
                  · have := hql2 q hq; omega
                · intro y hy; have hy2 := hout2 y hy; simp only [pairWord_length] at hy2; omega
          · dsimp only; exact ⟨by omega, by simp, by simp, by simp⟩
  | simClocked =>
    rw [runProg]
    cases hu1 : unpairWord x with
    | none =>
      dsimp only; split_ifs <;> dsimp only
      · exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; simp⟩
      · exact ⟨by omega, by simp, by simp, by simp⟩
    | some cr =>
      rcases cr with ⟨codeW, rest⟩; dsimp only
      cases hu2 : unpairWord rest with
      | none =>
        dsimp only; split_ifs <;> dsimp only
        · exact ⟨by omega, by simp, by simp, fun y hy => by cases hy; simp⟩
        · exact ⟨by omega, by simp, by simp, by simp⟩
      | some bi =>
        rcases bi with ⟨budW, inp⟩; dsimp only; split_ifs <;> dsimp only
        · rcases ih (bitsToNat budW) (decodeProg (bitsToNat codeW)) (Or.inl (by omega)) inp with
            ⟨_, hqs, hqls, _⟩
          exact ⟨by omega, by omega, fun q hq => by have := hqls q hq; omega,
            fun y hy => by cases hy; omega⟩
        · rcases ih (bitsToNat budW) (decodeProg (bitsToNat codeW)) (Or.inl (by omega)) inp with
            ⟨_, hqs, hqls, _⟩
          exact ⟨by omega, by omega, fun q hq => by have := hqls q hq; omega, by simp⟩
        · exact ⟨by omega, by simp, by simp, by simp⟩

/-- Oracle-agreement locality for `runProg`: if `A` and `B` agree on every query in
`(runProg A p x fuel).2.2`, then `runProg A p x fuel = runProg B p x fuel`. -/
theorem runProg_congr (A B : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (x : Word),
      (∀ q ∈ (runProg A p x fuel).2.2, A q = B q) →
      runProg A p x fuel = runProg B p x fuel := by
  refine prog_lex_ind (fun fuel p => ∀ x, _) ?_
  intro fuel p ih x hagr
  cases p with
  | id | const _ | prim _ | runDFA _ _ _ _ => simp [runProg]
  | seq p₁ p₂ =>
    have hinv1 := (runProg_invariants A fuel p₁ x).1
    rw [runProg] at hagr; rw [runProg, runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hagr; dsimp only at hinv1 hagr ⊢
      have heq1 : runProg A p₁ x fuel = runProg B p₁ x fuel := by
        apply ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x; rw [hr1]; intro q hq
        cases res₁ with
        | none => exact hagr q hq
        | some y₁ => simp only [hinv1, ↓reduceDIte] at hagr; exact hagr q (List.mem_append_left _ hq)
      rw [← heq1, hr1]
      cases res₁ with
      | none => rfl
      | some y₁ =>
        simp only [hinv1, ↓reduceDIte] at hagr ⊢
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.seq p₁ p₂)) := by
          cases eq_or_lt_of_le hinv1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        rw [ih rem₁ p₂ hlt2 y₁ (fun q hq => hagr q (List.mem_append_right _ hq))]
  | pair p₁ p₂ =>
    have hinv1 := (runProg_invariants A fuel p₁ x).1
    rw [runProg] at hagr; rw [runProg, runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hagr; dsimp only at hinv1 hagr ⊢
      have hqs1 : ∀ q ∈ qs₁, A q = B q := by
        intro q hq
        cases res₁ with
        | none => exact hagr q hq
        | some y₁ =>
          simp only [hinv1, ↓reduceDIte] at hagr
          cases hr2 : runProg A p₂ x rem₁ with
          | mk res₂ rest₂ =>
            rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at hagr
            cases res₂ with
            | none => exact hagr q (List.mem_append_left _ hq)
            | some y₂ => dsimp only at hagr; split_ifs at hagr <;> exact hagr q (List.mem_append_left _ hq)
      rw [← ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x (by rw [hr1]; exact hqs1), hr1]
      cases res₁ with
      | none => rfl
      | some y₁ =>
        simp only [hinv1, ↓reduceDIte] at hagr ⊢
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.pair p₁ p₂)) := by
          cases eq_or_lt_of_le hinv1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        have hqs2 : ∀ q ∈ (runProg A p₂ x rem₁).2.2, A q = B q := by
          intro q hq
          cases hr2 : runProg A p₂ x rem₁ with
          | mk res₂ rest₂ =>
            rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at hagr hq
            cases res₂ with
            | none => exact hagr q (List.mem_append_right _ hq)
            | some y₂ => dsimp only at hagr; split_ifs at hagr <;> exact hagr q (List.mem_append_right _ hq)
        rw [ih rem₁ p₂ hlt2 x hqs2]
  | ifNonEmpty c t e =>
    have hinvc := (runProg_invariants A fuel c x).1
    rw [runProg] at hagr; rw [runProg, runProg]
    cases hrc : runProg A c x fuel with
    | mk resc restc =>
      rcases restc with ⟨remc, qsc⟩; rw [hrc] at hinvc hagr; dsimp only at hinvc hagr ⊢
      have hqsc : ∀ q ∈ qsc, A q = B q := by
        intro q hq
        cases resc with
        | none => exact hagr q hq
        | some cv =>
          simp only [hinvc, ↓reduceDIte] at hagr
          split_ifs at hagr <;> exact hagr q (List.mem_append_left _ hq)
      rw [← ih fuel c (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x (by rw [hrc]; exact hqsc), hrc]
      cases resc with
      | none => rfl
      | some cv =>
        simp only [hinvc, ↓reduceDIte] at hagr ⊢
        split_ifs with hem
        · simp only [hem, ↓reduceIte] at hagr
          have hlte : remc < fuel ∨ (remc = fuel ∧ progSize e < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hinvc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          rw [ih remc e hlte x (fun q hq => hagr q (List.mem_append_right _ hq))]
        · have hemf : cv.isEmpty = false := Bool.eq_false_iff.mpr hem
          simp only [hemf, Bool.false_eq_true, ↓reduceIte] at hagr
          have hltt : remc < fuel ∨ (remc = fuel ∧ progSize t < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hinvc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          rw [ih remc t hltt x (fun q hq => hagr q (List.mem_append_right _ hq))]
  | query p₁ =>
    rw [runProg] at hagr; rw [runProg, runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hagr
      have hqs1 : ∀ q ∈ qs₁, A q = B q := by
        intro q hq
        cases res₁ with
        | none => exact hagr q hq
        | some q0 =>
          dsimp only at hagr
          split_ifs at hagr
          · exact hagr q (List.mem_append_left _ hq)
          · exact hagr q hq
      rw [← ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x (by rw [hr1]; exact hqs1), hr1]
      cases res₁ with
      | none => rfl
      | some q0 =>
        dsimp only at hagr ⊢
        split_ifs with hlen
        · simp only [hlen, ↓reduceIte] at hagr
          rw [hagr q0 (by simp)]
        · rfl
  | loop step =>
    cases fuel with
    | zero => rw [runProg, runProg]
    | succ fuel' =>
      rw [runProg] at hagr; rw [runProg, runProg]
      cases hu : unpairWord x with
      | none => rfl
      | some cst =>
        rcases cst with ⟨cnt, st⟩; rw [hu] at hagr; dsimp only at hagr ⊢
        cases cnt with
        | nil => rfl
        | cons b rest =>
          dsimp only at hagr ⊢; split_ifs with hpad
          · have hinv1 := (runProg_invariants A (fuel' - (2 * rest.length + 1)) step
              (pairWord (true :: rest) st)).1
            simp only [hpad, ↓reduceDIte] at hagr
            cases hr1 : runProg A step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) with
            | mk res₁ rest₁ =>
              rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hagr; dsimp only at hinv1 hagr ⊢
              have heq1 : runProg A step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) =
                  runProg B step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) := by
                apply ih (fuel' - (2 * rest.length + 1)) step (Or.inl (by omega)) _; rw [hr1]; intro q hq
                cases res₁ with
                | none => exact hagr q hq
                | some st' =>
                  simp only [hinv1, ↓reduceDIte] at hagr; exact hagr q (List.mem_append_left _ hq)
              rw [← heq1, hr1]
              cases res₁ with
              | none => rfl
              | some st' =>
                simp only [hinv1, ↓reduceDIte] at hagr ⊢
                rw [ih rem₁ (.loop step) (Or.inl (by omega)) (pairWord rest st')
                  (fun q hq => hagr q (List.mem_append_right _ hq))]
          · rfl
  | simClocked =>
    rw [runProg] at hagr; rw [runProg, runProg]
    cases hu1 : unpairWord x with
    | none => rfl
    | some cr =>
      rcases cr with ⟨codeW, rest⟩; rw [hu1] at hagr; dsimp only at hagr ⊢
      cases hu2 : unpairWord rest with
      | none => rfl
      | some bi =>
        rcases bi with ⟨budW, inp⟩; rw [hu2] at hagr; dsimp only at hagr ⊢
        by_cases hbud : bitsToNat budW + 1 ≤ fuel
        · simp only [hbud, ↓reduceDIte] at hagr ⊢
          have heqsub : runProg A (decodeProg (bitsToNat codeW)) inp (bitsToNat budW) =
              runProg B (decodeProg (bitsToNat codeW)) inp (bitsToNat budW) :=
            ih (bitsToNat budW) (decodeProg (bitsToNat codeW)) (Or.inl (by omega)) inp
              (by intro q hq; split_ifs at hagr <;> exact hagr q hq)
          rw [heqsub]
        · simp only [hbud, ↓reduceDIte]

/-- Exact fuel-shift monotonicity for `runProg`. -/
theorem runProg_add_fuel (A : Oracle) :
    ∀ (fuel : Nat) (p : OracleWordProg) (x y : Word) (rem : Nat) (qs : List Word) (Δ : Nat),
      runProg A p x fuel = (some y, rem, qs) →
      runProg A p x (fuel + Δ) = (some y, rem + Δ, qs) := by
  refine prog_lex_ind (fun fuel p => ∀ x y rem qs Δ, _) ?_
  intro fuel p ih x y rem qs Δ hrun
  cases p with
  | id =>
    rw [runProg] at hrun; rw [runProg]; split_ifs at hrun with h1
    · rcases hrun with ⟨rfl, rfl, rfl⟩
      have h2 : 1 ≤ fuel + Δ := by omega
      simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
    · cases hrun
  | const w =>
    rw [runProg] at hrun; rw [runProg]; split_ifs at hrun with h1
    · rcases hrun with ⟨rfl, rfl, rfl⟩
      have h2 : y.length + 1 ≤ fuel + Δ := by omega
      simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
    · cases hrun
  | prim op =>
    rw [runProg] at hrun; rw [runProg]; split_ifs at hrun with h1
    · rcases hrun with ⟨rfl, rfl, rfl⟩
      have h2 : primCost op x ≤ fuel + Δ := by omega
      simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
    · cases hrun
  | runDFA start acc tf tt =>
    rw [runProg] at hrun; rw [runProg]; split_ifs at hrun with h1
    · rcases hrun with ⟨rfl, rfl, rfl⟩
      have h2 : x.length + 1 ≤ fuel + Δ := by omega
      simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
    · cases hrun
  | seq p₁ p₂ =>
    have hinv1 := (runProg_invariants A fuel p₁ x).1
    rw [runProg] at hrun; rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hrun; dsimp only at hinv1 hrun ⊢
      cases res₁ with
      | none => cases hrun
      | some y₁ =>
        simp only [hinv1, ↓reduceDIte] at hrun
        rw [ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x y₁ rem₁ qs₁ Δ hr1]
        have hrem1' : rem₁ + Δ ≤ fuel + Δ := by omega
        simp only [hrem1', ↓reduceDIte]
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.seq p₁ p₂)) := by
          cases eq_or_lt_of_le hinv1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        cases hr2 : runProg A p₂ y₁ rem₁ with
        | mk res₂ rest₂ =>
          rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at hrun; dsimp only at hrun
          cases res₂ with
          | none => cases hrun
          | some y₂ =>
            rcases hrun with ⟨rfl, rfl, rfl⟩
            rw [ih rem₁ p₂ hlt2 y₁ y rem qs₂ Δ hr2]
  | pair p₁ p₂ =>
    have hinv1 := (runProg_invariants A fuel p₁ x).1
    rw [runProg] at hrun; rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hrun; dsimp only at hinv1 hrun ⊢
      cases res₁ with
      | none => cases hrun
      | some y₁ =>
        simp only [hinv1, ↓reduceDIte] at hrun
        rw [ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x y₁ rem₁ qs₁ Δ hr1]
        have hrem1' : rem₁ + Δ ≤ fuel + Δ := by omega
        simp only [hrem1', ↓reduceDIte]
        have hlt2 : rem₁ < fuel ∨ (rem₁ = fuel ∧ progSize p₂ < progSize (.pair p₁ p₂)) := by
          cases eq_or_lt_of_le hinv1 with
          | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
          | inr hlt => exact Or.inl hlt
        cases hr2 : runProg A p₂ x rem₁ with
        | mk res₂ rest₂ =>
          rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at hrun
          cases res₂ with
          | none => cases hrun
          | some y₂ =>
            dsimp only at hrun; split_ifs at hrun with hex
            · rcases hrun with ⟨rfl, rfl, rfl⟩
              rw [ih rem₁ p₂ hlt2 x y₂ rem₂ qs₂ Δ hr2]; dsimp only
              have hex' : y₁.length + y₂.length + 1 ≤ rem₂ + Δ := by omega
              simp only [hex', ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
            · cases hrun
  | ifNonEmpty c t e =>
    have hinvc := (runProg_invariants A fuel c x).1
    rw [runProg] at hrun; rw [runProg]
    cases hrc : runProg A c x fuel with
    | mk resc restc =>
      rcases restc with ⟨remc, qsc⟩; rw [hrc] at hinvc hrun; dsimp only at hinvc hrun ⊢
      cases resc with
      | none => cases hrun
      | some cv =>
        simp only [hinvc, ↓reduceDIte] at hrun
        rw [ih fuel c (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x cv remc qsc Δ hrc]
        have hremc' : remc + Δ ≤ fuel + Δ := by omega
        simp only [hremc', ↓reduceDIte]
        split_ifs at hrun with hem
        · simp only [hem, ↓reduceIte]
          have hlte : remc < fuel ∨ (remc = fuel ∧ progSize e < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hinvc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          cases hre : runProg A e x remc with
          | mk rese reste =>
            rcases reste with ⟨reme, qse⟩; rw [hre] at hrun; dsimp only at hrun
            cases rese with
            | none => cases hrun
            | some ye =>
              rcases hrun with ⟨rfl, rfl, rfl⟩
              rw [ih remc e hlte x y rem qse Δ hre]
        · have hemf : cv.isEmpty = false := Bool.eq_false_iff.mpr hem
          simp only [hemf, Bool.false_eq_true, ↓reduceIte]
          have hltt : remc < fuel ∨ (remc = fuel ∧ progSize t < progSize (.ifNonEmpty c t e)) := by
            cases eq_or_lt_of_le hinvc with
            | inl heq => exact Or.inr ⟨heq, by simp only [progSize]; omega⟩
            | inr hlt => exact Or.inl hlt
          cases hrt : runProg A t x remc with
          | mk restt resttt =>
            rcases resttt with ⟨remt, qst⟩; rw [hrt] at hrun; dsimp only at hrun
            cases restt with
            | none => cases hrun
            | some yt =>
              rcases hrun with ⟨rfl, rfl, rfl⟩
              rw [ih remc t hltt x y rem qst Δ hrt]
  | query p₁ =>
    rw [runProg] at hrun; rw [runProg]
    cases hr1 : runProg A p₁ x fuel with
    | mk res₁ rest₁ =>
      rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hrun
      cases res₁ with
      | none => cases hrun
      | some q =>
        dsimp only at hrun; split_ifs at hrun with hlen
        · rcases hrun with ⟨rfl, rfl, rfl⟩
          rw [ih fuel p₁ (Or.inr ⟨rfl, by simp only [progSize]; omega⟩) x q rem₁ qs₁ Δ hr1]
          dsimp only
          have hlen' : q.length + 1 ≤ rem₁ + Δ := by omega
          simp only [hlen', ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
        · cases hrun
  | loop step =>
    cases fuel with
    | zero => rw [runProg] at hrun; cases hrun
    | succ fuel' =>
      rw [runProg] at hrun
      have hsucc : fuel' + 1 + Δ = (fuel' + Δ) + 1 := by omega
      rw [hsucc, runProg]
      cases hu : unpairWord x with
      | none => rw [hu] at hrun; dsimp only at hrun ⊢; rcases hrun with ⟨rfl, rfl, rfl⟩; rfl
      | some cst =>
        rcases cst with ⟨cnt, st⟩; rw [hu] at hrun; dsimp only at hrun ⊢
        cases cnt with
        | nil => rcases hrun with ⟨rfl, rfl, rfl⟩; rfl
        | cons b rest =>
          dsimp only at hrun ⊢; split_ifs at hrun with hpad
          · have hpad' : 2 * rest.length + 1 ≤ fuel' + Δ := by omega
            simp only [hpad', ↓reduceDIte]
            have hsubeq : fuel' + Δ - (2 * rest.length + 1) = (fuel' - (2 * rest.length + 1)) + Δ := by omega
            rw [hsubeq]
            have hinv1 := (runProg_invariants A (fuel' - (2 * rest.length + 1)) step
              (pairWord (true :: rest) st)).1
            cases hr1 : runProg A step (pairWord (true :: rest) st) (fuel' - (2 * rest.length + 1)) with
            | mk res₁ rest₁ =>
              rcases rest₁ with ⟨rem₁, qs₁⟩; rw [hr1] at hinv1 hrun; dsimp only at hinv1 hrun ⊢
              cases res₁ with
              | none => cases hrun
              | some st' =>
                simp only [hinv1, ↓reduceDIte] at hrun
                rw [ih (fuel' - (2 * rest.length + 1)) step (Or.inl (by omega)) _ st' rem₁ qs₁ Δ hr1]
                have hrem1' : rem₁ + Δ ≤ fuel' - (2 * rest.length + 1) + Δ := by omega
                simp only [hrem1', ↓reduceDIte]
                cases hr2 : runProg A (.loop step) (pairWord rest st') rem₁ with
                | mk res₂ rest₂ =>
                  rcases rest₂ with ⟨rem₂, qs₂⟩; rw [hr2] at hrun; dsimp only at hrun
                  cases res₂ with
                  | none => cases hrun
                  | some y₂ =>
                    rcases hrun with ⟨rfl, rfl, rfl⟩
                    rw [ih rem₁ (.loop step) (Or.inl (by omega)) (pairWord rest st') y rem qs₂ Δ hr2]
          · cases hrun
  | simClocked =>
    rw [runProg] at hrun; rw [runProg]
    cases hu1 : unpairWord x with
    | none =>
      rw [hu1] at hrun; dsimp only at hrun ⊢; split_ifs at hrun with h1
      · rcases hrun with ⟨rfl, rfl, rfl⟩
        have h2 : 1 ≤ fuel + Δ := by omega
        simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
      · cases hrun
    | some cr =>
      rcases cr with ⟨codeW, rest⟩; rw [hu1] at hrun; dsimp only at hrun ⊢
      cases hu2 : unpairWord rest with
      | none =>
        rw [hu2] at hrun; dsimp only at hrun ⊢; split_ifs at hrun with h1
        · rcases hrun with ⟨rfl, rfl, rfl⟩
          have h2 : 1 ≤ fuel + Δ := by omega
          simp only [h2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]; omega
        · cases hrun
      | some bi =>
        rcases bi with ⟨budW, inp⟩; rw [hu2] at hrun; dsimp only at hrun ⊢
        split_ifs at hrun with hbud hcost
        · rcases hrun with ⟨rfl, rfl, rfl⟩
          have hbud' : bitsToNat budW + 1 ≤ fuel + Δ := by omega
          have hcost' : bitsToNat budW +
              (encodeOptWord (runProg A (decodeProg (bitsToNat codeW)) inp
                (bitsToNat budW)).1).length + 1 ≤ fuel + Δ := by omega
          simp only [hbud', ↓reduceDIte, hcost', ↓reduceIte, Prod.mk.injEq, true_and, and_true]
          omega
        · cases hrun
        · cases hrun

/-- Fuel monotonicity corollary for `runProg`. -/
theorem runProg_mono {A : Oracle} {p : OracleWordProg} {x y : Word} {fuel₁ fuel₂ rem : Nat}
    {qs : List Word} (h : runProg A p x fuel₁ = (some y, rem, qs)) (hle : fuel₁ ≤ fuel₂) :
    (runProg A p x fuel₂).1 = some y := by
  have h2 := runProg_add_fuel A fuel₁ p x y rem qs (fuel₂ - fuel₁) h
  rw [Nat.add_sub_cancel' hle] at h2; simp [h2]

/-- Fuel monotonicity expressed directly on `(runProg A p x fuel).1 = some y`. -/
theorem runProg_fst_mono {A : Oracle} {p : OracleWordProg} {x y : Word} {fuel₁ fuel₂ : Nat}
    (h : (runProg A p x fuel₁).1 = some y) (hle : fuel₁ ≤ fuel₂) :
    (runProg A p x fuel₂).1 = some y := by
  cases hr : runProg A p x fuel₁ with
  | mk res rest =>
    rcases rest with ⟨rem, qs⟩; rw [hr] at h; cases h
    exact runProg_mono hr hle

/-! ## Section 3: Relativized Complexity Classes & Compositional Combinators -/

/-- Relativized polynomial-time computable word functions `FP^A`. -/
def InFP (A : Oracle) (f : Word → Word) : Prop :=
  ∃ (p : OracleWordProg) (c d : Nat), ∀ x : Word,
    (runProg A p x (polyBound c d x.length)).1 = some (f x)

/-- Relativized polynomial-time computable partial word functions `Word → Option Word`. -/
def InFPOpt (A : Oracle) (f : Word → Option Word) : Prop :=
  InFP A (fun x => encodeOptWord (f x))

/-- Relativized deterministic polynomial time `P^A`. -/
def InP (A : Oracle) (L : Word → Bool) : Prop :=
  InFP A (fun x => boolToWord (L x))

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (cw dw : Nat), InP A V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧ V (pairWord x w) = true

/-- Relativized co-nondeterministic polynomial time `coNP^A`. -/
def InCoNP (A : Oracle) (L : Word → Bool) : Prop :=
  InNP A (fun x => !L x)

/-- Relativized unambiguous nondeterministic polynomial time `UP^A`. -/
def InUP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (cw dw : Nat), InP A V ∧
    (∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧ V (pairWord x w) = true) ∧
    (∀ x w₁ w₂ : Word, w₁.length ≤ polyBound cw dw x.length → w₂.length ≤ polyBound cw dw x.length →
      V (pairWord x w₁) = true → V (pairWord x w₂) = true → w₁ = w₂)

/-- Relativized second level of the polynomial hierarchy `Σ_2^{P,A}`. -/
def InSigma2 (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (c1 d1 c2 d2 : Nat), InP A V ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ polyBound c1 d1 x.length ∧
      ∀ v : Word, v.length ≤ polyBound c2 d2 x.length →
        V (pairWord x (pairWord u v)) = true

/-- Relativized deterministic exponential time `EXP^A = DTIME^A(2^{poly(n)})`. -/
def InEXP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (p : OracleWordProg) (c d : Nat), ∀ x : Word,
    (runProg A p x (2 ^ polyBound c d x.length)).1 = some (boolToWord (L x))

/-- Relativized nondeterministic exponential time `NEXP^A`. -/
def InNEXP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (cw dw : Nat), InEXP A V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ 2 ^ polyBound cw dw x.length ∧ V (pairWord x w) = true

/-- Relativized linear-exponential deterministic time `E^A = DTIME^A(2^{O(n)})`. -/
def InE (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (p : OracleWordProg) (c : Nat), ∀ x : Word,
    (runProg A p x (2 ^ ((c + 1) * (x.length + 2)))).1 = some (boolToWord (L x))

/-- Relativized linear-exponential nondeterministic time `NE^A`. -/
def InNE (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (cw : Nat), InE A V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ 2 ^ ((cw + 1) * (x.length + 2)) ∧ V (pairWord x w) = true

/-- Extensionality for `InFP A`. -/
theorem inFP_of_eq {A : Oracle} {f g : Word → Word} (hf : InFP A f) (h : ∀ x, f x = g x) :
    InFP A g := by
  rcases hf with ⟨p, c, d, hp⟩; exact ⟨p, c, d, fun x => h x ▸ hp x⟩

/-- Extensionality for `InP A`. -/
theorem inP_of_eq {A : Oracle} {L₁ L₂ : Word → Bool} (h1 : InP A L₁) (h : ∀ x, L₁ x = L₂ x) :
    InP A L₂ := inFP_of_eq h1 (fun x => by rw [h x])

/-- Every `InFP A` function has a polynomial output-length bound. -/
theorem inFP_output_len_le {A : Oracle} {f : Word → Word} (hf : InFP A f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ polyBound c d x.length := by
  rcases hf with ⟨p, c, d, hp⟩
  refine ⟨c + 1, max d 1, fun x => ?_⟩
  have hinv := (runProg_invariants A (polyBound c d x.length) p x).2.2.2 (f x) (hp x)
  have h1 : polyBound c d x.length ≤ polyBound c (max d 1) x.length :=
    polyBound_mono_cd (le_refl c) (le_max_left d 1)
  have h2 : x.length ≤ polyBound 0 (max d 1) x.length := by
    have ha : x.length + 1 ≤ polyBound 0 1 x.length := add_one_le_polyBound_succ 0 0 x.length
    have hb : polyBound 0 1 x.length ≤ polyBound 0 (max d 1) x.length :=
      polyBound_mono_cd (le_refl 0) (le_max_right d 1)
    omega
  have hsub : polyBound c d x.length - (runProg A p x (polyBound c d x.length)).2.1 ≤
      polyBound c d x.length := Nat.sub_le _ _
  have hle : (f x).length ≤ x.length + polyBound c d x.length := by omega
  unfold polyBound at h1 h2 hle ⊢; nlinarith

/-- Helper: `runProg A p x fuel = (some y, rem, qs)` implies `fuel` can be replaced by any
larger `fuel'`, leaving at least `fuel' - fuel` fuel remaining. -/
theorem runProg_halts_with_slack {A : Oracle} {p : OracleWordProg} {x y : Word} {fuel Δ : Nat}
    (h : (runProg A p x fuel).1 = some y) :
    ∃ rem qs, runProg A p x (fuel + Δ) = (some y, rem, qs) ∧ Δ ≤ rem := by
  cases hr : runProg A p x fuel with
  | mk res rest =>
    rcases rest with ⟨rem₀, qs₀⟩; rw [hr] at h; cases h
    exact ⟨rem₀ + Δ, qs₀, runProg_add_fuel A fuel p x y rem₀ qs₀ Δ hr, by omega⟩

/-- Identity function lies in `FP^A`. -/
theorem inFP_id (A : Oracle) : InFP A (fun x => x) :=
  ⟨.id, 0, 0, fun x => by rw [runProg]; have := polyBound_pos 0 0 x.length; simp [this]⟩

/-- Constant word function lies in `FP^A`. -/
theorem inFP_const (A : Oracle) (w : Word) : InFP A (fun _ => w) :=
  ⟨.const w, w.length + 1, 0, fun x => by
    rw [runProg]; have : w.length + 1 ≤ polyBound (w.length + 1) 0 x.length := by
      simp [polyBound]
    simp [this]⟩

/-- Any `WordPrim` with a polynomial cost bound lies in `FP^A`. -/
theorem inFP_prim (A : Oracle) (op : WordPrim) {c d : Nat}
    (hcost : ∀ x : Word, primCost op x ≤ polyBound c d x.length) : InFP A (evalPrim op) :=
  ⟨.prim op, c, d, fun x => by rw [runProg]; simp [hcost x]⟩

/-- Composition of two `InFP A` functions lies in `FP^A`. -/
theorem inFP_comp {A : Oracle} {f g : Word → Word} (hf : InFP A f) (hg : InFP A g) :
    InFP A (fun x => g (f x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  obtain ⟨cl, dl, hlen⟩ := inFP_output_len_le ⟨pf, cf, df, hpf⟩
  let C1 := (cg + 1) * (cl + 3) ^ dg
  let D1 := dg * dl
  refine ⟨.seq pf pg, cf + C1 + 1, max df D1, fun x => ?_⟩
  have hsum : polyBound cf df x.length + polyBound C1 D1 x.length ≤
      polyBound (cf + C1 + 1) (max df D1) x.length := polyBound_add_le cf df C1 D1 x.length
  obtain ⟨rem₁, qs₁, hr1, hge1⟩ := runProg_halts_with_slack (Δ := polyBound C1 D1 x.length) (hpf x)
  have hstep : (runProg A (.seq pf pg) x (polyBound cf df x.length + polyBound C1 D1 x.length)).1 =
      some (g (f x)) := by
    rw [runProg, hr1]
    have hremle : rem₁ ≤ polyBound cf df x.length + polyBound C1 D1 x.length := by
      have := (runProg_invariants A (polyBound cf df x.length + polyBound C1 D1 x.length) pf x).1
      rw [hr1] at this; exact this
    simp only [hremle, ↓reduceDIte]
    have hg1 : polyBound cg dg (f x).length ≤ polyBound C1 D1 x.length :=
      le_trans (polyBound_mono_n (hlen x)) (polyBound_comp_le cg dg cl dl x.length)
    exact runProg_fst_mono (hpg (f x)) (le_trans hg1 hge1)
  exact runProg_fst_mono hstep hsum

/-- Pairing of two `InFP A` functions lies in `FP^A`. -/
theorem inFP_pair {A : Oracle} {f g : Word → Word} (hf : InFP A f) (hg : InFP A g) :
    InFP A (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  obtain ⟨c1, d1, hl1⟩ := inFP_output_len_le ⟨pf, cf, df, hpf⟩
  obtain ⟨c2, d2, hl2⟩ := inFP_output_len_le ⟨pg, cg, dg, hpg⟩
  let D := max (max df dg) (max d1 d2)
  let C := cf + cg + c1 + c2 + 8
  refine ⟨.pair pf pg, C, D, fun x => ?_⟩
  let F1 := polyBound cf df x.length
  let F2 := polyBound cg dg x.length
  let F3 := polyBound c1 d1 x.length + polyBound c2 d2 x.length + 1
  have htot : F1 + (F2 + F3) ≤ polyBound C D x.length := by
    have hpf1 : F1 ≤ polyBound cf D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hpf2 : F2 ≤ polyBound cg D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hpf3 : polyBound c1 d1 x.length ≤ polyBound c1 D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hpf4 : polyBound c2 d2 x.length ≤ polyBound c2 D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpos : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    dsimp only [F1, F2, F3, C] at hpf1 hpf2 ⊢
    unfold polyBound at hpf1 hpf2 hpf3 hpf4 ⊢; nlinarith
  obtain ⟨rem₁, qs₁, hr1, hge1⟩ := runProg_halts_with_slack (Δ := F2 + F3) (hpf x)
  have hstep : (runProg A (.pair pf pg) x (F1 + (F2 + F3))).1 = some (pairWord (f x) (g x)) := by
    rw [runProg, hr1]
    have hremle : rem₁ ≤ F1 + (F2 + F3) := by
      have := (runProg_invariants A (F1 + (F2 + F3)) pf x).1; rw [hr1] at this; exact this
    simp only [hremle, ↓reduceDIte]
    obtain ⟨rem₂, qs₂, hr2, hge2⟩ := runProg_halts_with_slack (Δ := rem₁ - F2) (hpg x)
    have hrem1eq : F2 + (rem₁ - F2) = rem₁ := by omega
    rw [hrem1eq] at hr2; rw [hr2]; dsimp only
    have hex : (f x).length + (g x).length + 1 ≤ rem₂ := by
      have := hl1 x; have := hl2 x; omega
    simp [hex]
  exact runProg_fst_mono hstep htot

/-- Conditional branching of `InFP A` functions lies in `FP^A`. -/
theorem inFP_if {A : Oracle} {c t e : Word → Word} (hc : InFP A c) (ht : InFP A t) (he : InFP A e) :
    InFP A (fun x => if (c x).isEmpty then e x else t x) := by
  rcases hc with ⟨pc, cc, dc, hpc⟩
  rcases ht with ⟨pt, ct, dt, hpt⟩
  rcases he with ⟨pe, ce, de, hpe⟩
  let D := max dc (max dt de)
  let C := cc + ct + ce + 4
  refine ⟨.ifNonEmpty pc pt pe, C, D, fun x => ?_⟩
  let Fc := polyBound cc dc x.length
  let Ft := polyBound ct dt x.length
  let Fe := polyBound ce de x.length
  have htot : Fc + max Ft Fe ≤ polyBound C D x.length := by
    have h1 : Fc ≤ polyBound cc D x.length := polyBound_mono_cd (le_refl _) (le_max_left _ _)
    have h2 : Ft ≤ polyBound ct D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h3 : Fe ≤ polyBound ce D x.length :=
      polyBound_mono_cd (le_refl _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpos : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    unfold polyBound at h1 h2 h3 ⊢; simp only [C]
    rcases le_total Ft Fe with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith
  obtain ⟨remc, qsc, hrc, hgec⟩ := runProg_halts_with_slack (Δ := max Ft Fe) (hpc x)
  have hstep : (runProg A (.ifNonEmpty pc pt pe) x (Fc + max Ft Fe)).1 =
      some (if (c x).isEmpty then e x else t x) := by
    rw [runProg, hrc]
    have hremle : remc ≤ Fc + max Ft Fe := by
      have := (runProg_invariants A (Fc + max Ft Fe) pc x).1; rw [hrc] at this; exact this
    simp only [hremle, ↓reduceDIte]
    split_ifs
    · exact runProg_fst_mono (hpe x) (le_trans (le_max_right _ _) hgec)
    · exact runProg_fst_mono (hpt x) (le_trans (le_max_left _ _) hgec)
  exact runProg_fst_mono hstep htot

/-- Oracle query of an `InFP A` query-generator lies in `P^A`. -/
theorem inP_query {A : Oracle} {q : Word → Word} (hq : InFP A q) :
    InP A (fun x => A (q x)) := by
  rcases hq with ⟨pq, cq, dq, hpq⟩
  obtain ⟨cl, dl, hlen⟩ := inFP_output_len_le ⟨pq, cq, dq, hpq⟩
  let D := max dq dl
  let C := cq + cl + 4
  refine ⟨.query pq, C, D, fun x => ?_⟩
  let F1 := polyBound cq dq x.length
  let F2 := polyBound cl dl x.length + 1
  have htot : F1 + F2 ≤ polyBound C D x.length := by
    have h1 : F1 ≤ polyBound cq D x.length := polyBound_mono_cd (le_refl _) (le_max_left _ _)
    have h2 : polyBound cl dl x.length ≤ polyBound cl D x.length := polyBound_mono_cd (le_refl _) (le_max_right _ _)
    have hpos : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    dsimp only [F1, F2, C] at h1 ⊢
    unfold polyBound at h1 h2 ⊢; nlinarith
  obtain ⟨rem₁, qs₁, hr1, hge1⟩ := runProg_halts_with_slack (Δ := F2) (hpq x)
  have hstep : (runProg A (.query pq) x (F1 + F2)).1 = some (boolToWord (A (q x))) := by
    rw [runProg, hr1]; dsimp only
    have : (q x).length + 1 ≤ rem₁ := by have := hlen x; omega
    simp [this]
  exact runProg_fst_mono hstep htot

/-- Pure semantics of bounded countdown iteration matching `OracleWordProg.loop`. -/
def iterCountdown (step : Word → Word) : Word → Word → Word
  | [], st => st
  | _ :: rest, st => iterCountdown step rest (step (pairWord (true :: rest) st))

/-- Exact fuel bound for `OracleWordProg.loop step` when every step in the countdown starting from
`(cnt, st)` halts within `C` fuel (stated directly by structural recursion on `cnt`). -/
def LoopStepFits (A : Oracle) (pStep : OracleWordProg) (step : Word → Word) (C : Nat) :
    Word → Word → Prop
  | [], _ => True
  | _ :: rest, st =>
    (runProg A pStep (pairWord (true :: rest) st) C).1 =
      some (step (pairWord (true :: rest) st)) ∧
    LoopStepFits A pStep step C rest (step (pairWord (true :: rest) st))

/-- If `LoopStepFits A pStep step C cnt st`, then `OracleWordProg.loop pStep` halts on
`pairWord cnt st` in `cnt.length * (C + 1) + 1` fuel with exact output `iterCountdown step cnt st`. -/
theorem runProg_loop_of_fits {A : Oracle} {pStep : OracleWordProg} {step : Word → Word} {C : Nat} :
    ∀ (cnt st : Word), LoopStepFits A pStep step C cnt st →
      (runProg A (.loop pStep) (pairWord cnt st)
        (cnt.length * (C + 2 * cnt.length + 2) + 1)).1 =
        some (iterCountdown step cnt st)
  | [], st, _ => by rw [runProg]; simp [iterCountdown]
  | b :: rest, st, ⟨hnow, hnext⟩ => by
    let F_rem := rest.length * (C + 2 * rest.length + 2) + 1
    let F_inner := C + F_rem
    have hpad : 2 * rest.length + 1 ≤ (2 * rest.length + 1) + F_inner := by omega
    have hfuel : (2 * rest.length + 1 + F_inner) + 1 ≤
        (b :: rest).length * (C + 2 * (b :: rest).length + 2) + 1 := by
      simp only [List.length_cons, F_inner, F_rem]; nlinarith
    apply runProg_fst_mono (fuel₁ := (2 * rest.length + 1 + F_inner) + 1) _ hfuel
    rw [runProg, unpairWord_pairWord]; dsimp only
    simp only [hpad, ↓reduceDIte, Nat.add_sub_cancel_left]
    obtain ⟨rem₁, qs₁, hr1, hge1⟩ := runProg_halts_with_slack (Δ := F_rem) hnow
    rw [hr1]
    have hremle : rem₁ ≤ F_inner := by
      have := (runProg_invariants A F_inner pStep (pairWord (true :: rest) st)).1
      rw [hr1] at this; exact this
    simp only [hremle, ↓reduceDIte, iterCountdown]
    exact runProg_fst_mono (runProg_loop_of_fits rest (step (pairWord (true :: rest) st)) hnext) hge1

/-- Helper: `LoopStepFits` holds whenever every intermediate state along `iterCountdown` has length
`≤ B` and `step` is computed by `pStep` in `polyBound cs ds` fuel. -/
def IterStateBound (step : Word → Word) (B : Nat) : Word → Word → Prop
  | [], _ => True
  | _ :: rest, st =>
    st.length ≤ B ∧ IterStateBound step B rest (step (pairWord (true :: rest) st))

/-- Convert an `IterStateBound` into `LoopStepFits` for any `pStep` computing `step` in
`polyBound cs ds` fuel. -/
theorem loopStepFits_of_stateBound {A : Oracle} {pStep : OracleWordProg} {step : Word → Word}
    {cs ds L B : Nat}
    (hp : ∀ z, (runProg A pStep z (polyBound cs ds z.length)).1 = some (step z)) :
    ∀ (cnt st : Word), cnt.length ≤ L → IterStateBound step B cnt st →
      LoopStepFits A pStep step (polyBound cs ds (2 * L + B + 1)) cnt st
  | [], _, _, _ => trivial
  | b :: rest, st, hL, ⟨hst, hnext⟩ => by
    refine ⟨runProg_fst_mono (hp _) (polyBound_mono_n ?_),
      loopStepFits_of_stateBound hp rest _ (by simp at hL; omega) hnext⟩
    simp only [pairWord_length, List.length_cons] at hL ⊢; omega

/-- Polynomially bounded countdown iteration lies in `FP^A`: if `cntFn`, `initFn`, and `stepFn`
lie in `FP^A` and all intermediate states stay polynomially bounded (`IterStateBound`), then
`x ↦ iterCountdown stepFn (cntFn x) (initFn x)` lies in `FP^A`. -/
theorem inFP_iterCountdown {A : Oracle} {cntFn initFn stepFn : Word → Word} {cb db : Nat}
    (hcnt : InFP A cntFn) (hinit : InFP A initFn) (hstep : InFP A stepFn)
    (hbd : ∀ x : Word, IterStateBound stepFn (polyBound cb db x.length) (cntFn x) (initFn x)) :
    InFP A (fun x => iterCountdown stepFn (cntFn x) (initFn x)) := by
  have hpair : InFP A (fun x => pairWord (cntFn x) (initFn x)) := inFP_pair hcnt hinit
  rcases hpair with ⟨pp, cp, dp, hpp⟩
  rcases hstep with ⟨ps, cs, ds, hps⟩
  obtain ⟨cl, dl, hcl⟩ := inFP_output_len_le hcnt
  let cm := 2 * cl + cb + 4
  let dm := max dl db
  let cStep := (cs + 1) * (cm + 3) ^ ds
  let dStep := ds * dm
  let cLoop := (cl + 1) * (cStep + 2 * cl + 5) + 2
  let dLoop := dl + max dStep dl
  refine ⟨.seq pp (.loop ps), cp + cLoop + 1, max dp dLoop, fun x => ?_⟩
  have hL : (cntFn x).length ≤ polyBound cl dl x.length := hcl x
  have hB : 2 * polyBound cl dl x.length + polyBound cb db x.length + 1 ≤
      polyBound cm dm x.length := by
    have h1 : polyBound cl dl x.length ≤ polyBound cl dm x.length :=
      polyBound_mono_cd (le_refl _) (le_max_left _ _)
    have h2 : polyBound cb db x.length ≤ polyBound cb dm x.length :=
      polyBound_mono_cd (le_refl _) (le_max_right _ _)
    have hpos : 1 ≤ (x.length + 2) ^ dm := Nat.one_le_pow _ _ (by omega)
    unfold polyBound at h1 h2 ⊢; simp only [cm]; nlinarith
  have hC : polyBound cs ds (2 * polyBound cl dl x.length + polyBound cb db x.length + 1) ≤
      polyBound cStep dStep x.length :=
    le_trans (polyBound_mono_n hB) (polyBound_comp_le cs ds cm dm x.length)
  have hfits := loopStepFits_of_stateBound hps (cntFn x) (initFn x) hL (hbd x)
  have hloop1 := runProg_loop_of_fits (cntFn x) (initFn x) hfits
  have hloopFuel : (cntFn x).length *
      (polyBound cs ds (2 * polyBound cl dl x.length + polyBound cb db x.length + 1) +
        2 * (cntFn x).length + 2) + 1 ≤
      polyBound cLoop dLoop x.length := by
    have hD1 : polyBound cStep dStep x.length ≤ polyBound cStep (max dStep dl) x.length :=
      polyBound_mono_cd (le_refl _) (le_max_left _ _)
    have hD2 : polyBound cl dl x.length ≤ polyBound cl (max dStep dl) x.length :=
      polyBound_mono_cd (le_refl _) (le_max_right _ _)
    have hposD : 1 ≤ (x.length + 2) ^ max dStep dl := Nat.one_le_pow _ _ (by omega)
    have hfac : polyBound cs ds (2 * polyBound cl dl x.length + polyBound cb db x.length + 1) +
        2 * (cntFn x).length + 2 ≤ polyBound (cStep + 2 * cl + 4) (max dStep dl) x.length := by
      unfold polyBound at hD1 hD2 hC hL ⊢; nlinarith
    have hm1 : (cntFn x).length *
        (polyBound cs ds (2 * polyBound cl dl x.length + polyBound cb db x.length + 1) +
          2 * (cntFn x).length + 2) ≤
        polyBound cl dl x.length * polyBound (cStep + 2 * cl + 4) (max dStep dl) x.length :=
      Nat.mul_le_mul hL hfac
    have hm2 := polyBound_mul_le cl dl (cStep + 2 * cl + 4) (max dStep dl) x.length
    have hpos : 1 ≤ (x.length + 2) ^ dLoop := Nat.one_le_pow _ _ (by omega)
    have h3 : polyBound ((cl + 1) * (cStep + 2 * cl + 4 + 1)) (dl + max dStep dl) x.length + 1 ≤
        polyBound cLoop dLoop x.length := by
      unfold polyBound; simp only [cLoop, dLoop]; nlinarith
    omega
  have hsum := polyBound_add_le cp dp cLoop dLoop x.length
  obtain ⟨rem₁, qs₁, hr1, hge1⟩ := runProg_halts_with_slack (Δ := polyBound cLoop dLoop x.length) (hpp x)
  have hstep' : (runProg A (.seq pp (.loop ps)) x
      (polyBound cp dp x.length + polyBound cLoop dLoop x.length)).1 =
      some (iterCountdown stepFn (cntFn x) (initFn x)) := by
    rw [runProg, hr1]
    have hremle : rem₁ ≤ polyBound cp dp x.length + polyBound cLoop dLoop x.length := by
      have := (runProg_invariants A (polyBound cp dp x.length + polyBound cLoop dLoop x.length) pp x).1
      rw [hr1] at this; exact this
    simp only [hremle, ↓reduceDIte]
    exact runProg_fst_mono hloop1 (le_trans hloopFuel hge1)
  exact runProg_fst_mono hstep' hsum

/-- Helper: any `WordPrim` whose output length is at most `x.length + 2` lies in `FP^A`. -/
theorem inFP_prim_linear (A : Oracle) (op : WordPrim)
    (hlen : ∀ x : Word, (evalPrim op x).length ≤ x.length + 2) : InFP A (evalPrim op) := by
  refine inFP_prim A op (c := 1) (d := 1) fun x => ?_
  have h1 := hlen x; unfold primCost polyBound; simp only [Nat.pow_one]; omega

/-- First projection of `pairWord` lies in `FP^A`. -/
theorem inFP_fst (A : Oracle) : InFP A (evalPrim .fst) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr =>
    have hs := unpairWord_sound hu
    simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega

/-- Second projection of `pairWord` lies in `FP^A`. -/
theorem inFP_snd (A : Oracle) : InFP A (evalPrim .snd) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr =>
    have hs := unpairWord_sound hu
    simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega

/-- Prepending a constant bit lies in `FP^A`. -/
theorem inFP_consBit (A : Oracle) (b : Bool) : InFP A (fun x => b :: x) :=
  inFP_prim_linear A (.consBit b) (fun x => by simp [evalPrim])

/-- Taking the tail of a word lies in `FP^A`. -/
theorem inFP_tail (A : Oracle) : InFP A (fun x => x.tail) :=
  inFP_prim_linear A .tail (fun x => by cases x with | nil => simp [evalPrim] | cons _ tl => simp [evalPrim]; omega)

/-- Non-emptiness test lies in `FP^A`. -/
theorem inFP_isNonEmpty (A : Oracle) : InFP A (fun x => boolToWord (!x.isEmpty)) :=
  inFP_prim_linear A .isNonEmpty (fun x => by
    have := boolToWord_length_le (!x.isEmpty); simp only [evalPrim]; omega)

/-- Boolean negation on truth words lies in `FP^A`. -/
theorem inFP_boolNot (A : Oracle) : InFP A (fun x => boolToWord x.isEmpty) :=
  inFP_prim_linear A .boolNot (fun x => by
    have := boolToWord_length_le x.isEmpty; simp only [evalPrim]; omega)

/-- Word equality test on `pairWord` lies in `FP^A`. -/
theorem inFP_eqPair (A : Oracle) : InFP A (evalPrim .eqPair) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr => simp only [evalPrim, hu]; have := boolToWord_length_le (pr.1 == pr.2); omega

/-- Length comparison test on `pairWord` lies in `FP^A`. -/
theorem inFP_leLenPair (A : Oracle) : InFP A (evalPrim .leLenPair) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr => simp only [evalPrim, hu]; have := boolToWord_length_le (pr.1.length ≤ pr.2.length); omega

/-- Word concatenation on `pairWord` lies in `FP^A`. -/
theorem inFP_appendPair (A : Oracle) : InFP A (evalPrim .appendPair) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr =>
    have hs := unpairWord_sound hu
    simp only [evalPrim, hu]; rw [hs, pairWord_length, List.length_append]; omega

/-- Unary word of length `x.length` lies in `FP^A`. -/
theorem inFP_unaryOfLen (A : Oracle) : InFP A (fun x => List.replicate x.length true) :=
  inFP_prim_linear A .unaryOfLen (fun x => by simp [evalPrim])

/-- Polynomial unary padding `x ↦ List.replicate (polyBound c d x.length) true` lies in `FP^A`. -/
theorem inFP_polyPad (A : Oracle) (c d : Nat) :
    InFP A (fun x => List.replicate (polyBound c d x.length) true) := by
  refine inFP_prim A (.polyPad c d) (c := c + 2) (d := max d 1) fun x => ?_
  unfold primCost evalPrim; simp only [List.length_replicate]
  have h1 : polyBound c d x.length ≤ polyBound c (max d 1) x.length :=
    polyBound_mono_cd (le_refl _) (le_max_left _ _)
  have h2 : x.length + 1 ≤ polyBound 0 (max d 1) x.length :=
    le_trans (add_one_le_polyBound_succ 0 0 x.length) (polyBound_mono_cd (le_refl _) (le_max_right _ _))
  have hpos : 1 ≤ (x.length + 2) ^ max d 1 := Nat.one_le_pow _ _ (by omega)
  have hx1 : x.length ≤ polyBound (c + 1) (max d 1) x.length := by unfold polyBound at h2 ⊢; nlinarith
  have hx2 : polyBound c d x.length ≤ polyBound (c + 1) (max d 1) x.length := by unfold polyBound at h1 ⊢; nlinarith
  have hmax : max x.length (polyBound c d x.length) ≤ polyBound (c + 1) (max d 1) x.length :=
    Nat.max_le.mpr ⟨hx1, hx2⟩
  have hstep : polyBound (c + 1) (max d 1) x.length + 1 ≤ polyBound (c + 2) (max d 1) x.length := by
    unfold polyBound; nlinarith
  omega

/-- Word reversal lies in `FP^A`. -/
theorem inFP_revWord (A : Oracle) : InFP A (fun x => x.reverse) :=
  inFP_prim_linear A .revWord (fun x => by simp [evalPrim])

/-- Band tagging `x ↦ b0 :: b1 :: x` lies in `FP^A`. -/
theorem inFP_tagBand (A : Oracle) (b0 b1 : Bool) : InFP A (fun x => b0 :: b1 :: x) :=
  inFP_prim_linear A (.tagBand b0 b1) (fun x => by simp [evalPrim])

/-- Bit indexing `pairWord x idx ↦ boolToWord (x.getD idx.length false)` lies in `FP^A`. -/
theorem inFP_getBitPair (A : Oracle) : InFP A (evalPrim .getBitPair) := by
  apply inFP_prim_linear; intro x
  cases hu : unpairWord x with
  | none => simp [evalPrim, hu]
  | some pr =>
    simp only [evalPrim, hu]; have := boolToWord_length_le (pr.1.getD pr.2.length false); omega

/-- Prepending a fixed unary prefix `pairNatWord e x` lies in `FP^A`. -/
theorem inFP_pairNatWordConst (A : Oracle) (e : Nat) : InFP A (fun x => pairNatWord e x) := by
  refine inFP_of_eq (inFP_comp (inFP_pair (inFP_const A (unary e)) (inFP_id A)) (inFP_appendPair A)) ?_
  intro x; simp [evalPrim, pairNatWord]

/-- Word equality `fun x => decide (f x = g x)` lies in `P^A` for `f, g ∈ FP^A`. -/
theorem inFP_eq {A : Oracle} {f g : Word → Word} (hf : InFP A f) (hg : InFP A g) :
    InP A (fun x => f x == g x) :=
  inFP_of_eq (inFP_comp (inFP_pair hf hg) (inFP_eqPair A)) (fun x => by simp [evalPrim])

/-- Length comparison `fun x => decide ((f x).length ≤ (g x).length)` lies in `P^A`. -/
theorem inFP_leLen {A : Oracle} {f g : Word → Word} (hf : InFP A f) (hg : InFP A g) :
    InP A (fun x => decide ((f x).length ≤ (g x).length)) :=
  inFP_of_eq (inFP_comp (inFP_pair hf hg) (inFP_leLenPair A)) (fun x => by simp [evalPrim])

/-- `InP A` is closed under Boolean complement. -/
theorem inP_compl {A : Oracle} {L : Word → Bool} (hL : InP A L) : InP A (fun x => !L x) :=
  inFP_of_eq (inFP_comp hL (inFP_boolNot A)) (fun x => by cases h : L x <;> simp [boolToWord, h])

/-- `InP A` is closed under disjunction. -/
theorem inP_or {A : Oracle} {L₁ L₂ : Word → Bool} (h1 : InP A L₁) (h2 : InP A L₂) :
    InP A (fun x => L₁ x || L₂ x) :=
  inFP_of_eq (inFP_if h1 (inFP_const A [true]) h2)
    (fun x => by cases h1x : L₁ x <;> cases h2x : L₂ x <;> simp [boolToWord, h1x, h2x])

/-- `InP A` is closed under conjunction. -/
theorem inP_and {A : Oracle} {L₁ L₂ : Word → Bool} (h1 : InP A L₁) (h2 : InP A L₂) :
    InP A (fun x => L₁ x && L₂ x) :=
  inFP_of_eq (inFP_if h1 h2 (inFP_const A []))
    (fun x => by cases h1x : L₁ x <;> cases h2x : L₂ x <;> simp [boolToWord, h1x, h2x])

/-- Every `P^A` language lies in `UP^A`. -/
theorem inP_subset_inUP {A : Oracle} {L : Word → Bool} (hL : InP A L) : InUP A L := by
  refine ⟨fun z => match unpairWord z with | some (x, w) => L x && w.isEmpty | none => false,
    0, 0, ?_, ?_, ?_⟩
  · have h1 : InP A (fun z => L (evalPrim .fst z)) := inFP_comp (inFP_fst A) hL
    have h2 : InP A (fun z => (evalPrim .snd z).isEmpty) := inFP_comp (inFP_snd A) (inFP_boolNot A)
    have hchk : InP A (fun z => pairWord (evalPrim .fst z) (evalPrim .snd z) == z) :=
      inFP_eq (inFP_pair (inFP_fst A) (inFP_snd A)) (inFP_id A)
    refine inP_of_eq (inP_and hchk (inP_and h1 h2)) fun z => ?_
    cases hu : unpairWord z with
    | none =>
      have hne : pairWord (evalPrim .fst z) (evalPrim .snd z) ≠ z := by
        intro heq; have := congrArg unpairWord heq; simp [hu] at this
      simp [hne]
    | some pr =>
      have hs := unpairWord_sound hu
      simp [evalPrim, hu, ← hs]
  · intro x
    constructor
    · intro hx; exact ⟨[], by simp, by simp [hx]⟩
    · rintro ⟨w, _, hw⟩; simp only [unpairWord_pairWord, Bool.and_eq_true] at hw; exact hw.1
  · intro x w₁ w₂ _ _ h1 h2
    simp only [unpairWord_pairWord, Bool.and_eq_true, List.isEmpty_iff] at h1 h2
    rw [h1.2, h2.2]

/-- Every `UP^A` language lies in `NP^A`. -/
theorem inUP_subset_inNP {A : Oracle} {L : Word → Bool} (hL : InUP A L) : InNP A L := by
  rcases hL with ⟨V, cw, dw, hV, hiff, _⟩; exact ⟨V, cw, dw, hV, hiff⟩

/-- Every `P^A` language lies in `NP^A`. -/
theorem inP_subset_inNP {A : Oracle} {L : Word → Bool} (hL : InP A L) : InNP A L :=
  inUP_subset_inNP (inP_subset_inUP hL)

/-- Every `NP^A` language lies in `Σ_2^{P,A}`. -/
theorem inNP_subset_inSigma2 {A : Oracle} {L : Word → Bool} (hL : InNP A L) : InSigma2 A L := by
  rcases hL with ⟨V, cw, dw, hV, hiff⟩
  refine ⟨fun z => V (pairWord (evalPrim .fst z) (evalPrim .fst (evalPrim .snd z))), cw, dw, 0, 0, ?_, ?_⟩
  · exact inFP_comp (inFP_pair (inFP_fst A) (inFP_comp (inFP_snd A) (inFP_fst A))) hV
  · intro x; rw [hiff x]
    constructor
    · rintro ⟨w, hw, hVw⟩; refine ⟨w, hw, fun v _ => ?_⟩; simpa [evalPrim] using hVw
    · rintro ⟨w, hw, hall⟩; exact ⟨w, hw, by simpa [evalPrim] using hall [] (by simp)⟩

/-- `NP^A` is closed under union. -/
theorem inNP_union {A : Oracle} {L₁ L₂ : Word → Bool} (h1 : InNP A L₁) (h2 : InNP A L₂) :
    InNP A (fun x => L₁ x || L₂ x) := by
  rcases h1 with ⟨V₁, c1, d1, hV1, hiff1⟩
  rcases h2 with ⟨V₂, c2, d2, hV2, hiff2⟩
  let C := max c1 c2 + 1
  let D := max d1 d2
  let V : Word → Bool := fun z =>
    let x := evalPrim .fst z
    let w := evalPrim .snd z
    if w.isEmpty then false
    else if w.headD false then
      decide (w.tail.length ≤ polyBound c1 d1 x.length) && V₁ (pairWord x w.tail)
    else
      decide (w.tail.length ≤ polyBound c2 d2 x.length) && V₂ (pairWord x w.tail)
  refine ⟨V, C, D, ?_, ?_⟩
  · have hhead : InFP A (fun z => boolToWord ((evalPrim .snd z).headD false)) :=
      inFP_of_eq (inFP_comp (inFP_pair (inFP_snd A) (inFP_const A [])) (inFP_getBitPair A))
        (fun z => by cases evalPrim .snd z <;> simp [evalPrim])
    have hl1 : InP A (fun z => decide ((evalPrim .snd z).tail.length ≤ polyBound c1 d1 (evalPrim .fst z).length)) :=
      inP_of_eq (inFP_leLen (inFP_comp (inFP_snd A) (inFP_tail A))
        (inFP_comp (inFP_fst A) (inFP_polyPad A c1 d1))) (fun z => by simp)
    have hl2 : InP A (fun z => decide ((evalPrim .snd z).tail.length ≤ polyBound c2 d2 (evalPrim .fst z).length)) :=
      inP_of_eq (inFP_leLen (inFP_comp (inFP_snd A) (inFP_tail A))
        (inFP_comp (inFP_fst A) (inFP_polyPad A c2 d2))) (fun z => by simp)
    have hp1 : InP A (fun z => decide ((evalPrim .snd z).tail.length ≤ polyBound c1 d1 (evalPrim .fst z).length) &&
        V₁ (pairWord (evalPrim .fst z) (evalPrim .snd z).tail)) :=
      inP_and hl1 (inFP_comp (inFP_pair (inFP_fst A) (inFP_comp (inFP_snd A) (inFP_tail A))) hV1)
    have hp2 : InP A (fun z => decide ((evalPrim .snd z).tail.length ≤ polyBound c2 d2 (evalPrim .fst z).length) &&
        V₂ (pairWord (evalPrim .fst z) (evalPrim .snd z).tail)) :=
      inP_and hl2 (inFP_comp (inFP_pair (inFP_fst A) (inFP_comp (inFP_snd A) (inFP_tail A))) hV2)
    refine inFP_of_eq (inFP_if (inFP_comp (inFP_snd A) (inFP_isNonEmpty A))
      (inFP_if hhead hp1 hp2) (inFP_const A [])) fun z => ?_
    dsimp only [V]
    cases hw : evalPrim .snd z with
    | nil => simp [boolToWord]
    | cons b bs => cases b <;> simp [boolToWord]
  · intro x
    simp only [Bool.or_eq_true, hiff1 x, hiff2 x]
    have hbd1 : polyBound c1 d1 x.length + 1 ≤ polyBound C D x.length := by
      have hle := polyBound_mono_cd (n := x.length) (le_max_left c1 c2) (le_max_left d1 d2)
      have hpos : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
      unfold polyBound at hle ⊢; simp only [C, D]; nlinarith
    have hbd2 : polyBound c2 d2 x.length + 1 ≤ polyBound C D x.length := by
      have hle := polyBound_mono_cd (n := x.length) (le_max_right c1 c2) (le_max_right d1 d2)
      have hpos : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
      unfold polyBound at hle ⊢; simp only [C, D]; nlinarith
    constructor
    · rintro (⟨w, hw, hV⟩ | ⟨w, hw, hV⟩)
      · exact ⟨true :: w, by simp; omega, by simp [V, evalPrim, hw, hV]⟩
      · exact ⟨false :: w, by simp; omega, by simp [V, evalPrim, hw, hV]⟩
    · rintro ⟨w, hw, hV⟩
      cases w with
      | nil => simp [V, evalPrim] at hV
      | cons b bs =>
        cases b with
        | true =>
          simp only [V, evalPrim, unpairWord_pairWord, List.isEmpty_cons, List.headD_cons,
            List.tail_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hV
          exact Or.inl ⟨bs, hV.1, hV.2⟩
        | false =>
          simp only [V, evalPrim, unpairWord_pairWord, List.isEmpty_cons, List.headD_cons,
            List.tail_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hV
          exact Or.inr ⟨bs, hV.1, hV.2⟩

/-- Every `E^A` language lies in `EXP^A`. -/
theorem inE_subset_inEXP {A : Oracle} {L : Word → Bool} (hL : InE A L) : InEXP A L := by
  rcases hL with ⟨p, c, hp⟩
  refine ⟨p, c, 1, fun x => ?_⟩
  have h1 : (c + 1) * (x.length + 2) = polyBound c 1 x.length := by simp [polyBound]
  rw [← h1]; exact hp x

-- Helper: executing `.seq (.prim .fst) p` when `p` runs in `2 ^ b(|fst z|)`.
private theorem runProg_seq_fst_exp {A : Oracle} {p : OracleWordProg} {y : Word} {z : Word} {b B : Nat}
    (hp : (runProg A p (evalPrim .fst z) (2 ^ b)).1 = some y)
    (hb : b + 1 ≤ B) (hz : z.length + 3 ≤ B) :
    (runProg A (.seq (.prim .fst) p) z (2 ^ B)).1 = some y := by
  have hfl : (evalPrim .fst z).length ≤ z.length := by
    cases hu : unpairWord z with
    | none => simp [evalPrim, hu]
    | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
  have hf1 : primCost .fst z ≤ z.length + 2 := by unfold primCost; omega
  have h2 : z.length + 2 ≤ 2 ^ (B - 1) :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : 2 ^ b ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsp : 2 ^ B = 2 ^ (B - 1) + 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega]
    rw [Nat.pow_succ]; omega
  apply runProg_fst_mono (fuel₁ := primCost .fst z + 2 ^ b) _ (by omega)
  rw [runProg]
  have hr1 : runProg A (.prim .fst) z (primCost .fst z + 2 ^ b) = (some (evalPrim .fst z), 2 ^ b, []) := by
    rw [runProg]; simp
  rw [hr1]
  have hrem : 2 ^ b ≤ primCost .fst z + 2 ^ b := Nat.le_add_left _ _
  simp only [hrem, ↓reduceDIte]
  exact hp

/-- Every `EXP^A` language lies in `NEXP^A`. -/
theorem inEXP_subset_inNEXP {A : Oracle} {L : Word → Bool} (hL : InEXP A L) : InNEXP A L := by
  rcases hL with ⟨p, c, d, hp⟩
  refine ⟨fun z => L (evalPrim .fst z), 0, 0, ⟨.seq (.prim .fst) p, c + 3, max d 1, fun z => ?_⟩,
    fun x => ⟨fun hx => ⟨[], by simp, by simp [evalPrim, hx]⟩, fun ⟨_, _, hw⟩ => by simpa [evalPrim] using hw⟩⟩
  have hfl : (evalPrim .fst z).length ≤ z.length := by
    cases hu : unpairWord z with
    | none => simp [evalPrim, hu]
    | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
  have h1 : polyBound c d (evalPrim .fst z).length ≤ polyBound c (max d 1) z.length :=
    le_trans (polyBound_mono_n hfl) (polyBound_mono_cd (le_refl _) (le_max_left _ _))
  have h2 : z.length + 2 ≤ polyBound 0 (max d 1) z.length := by
    have := add_one_le_polyBound_succ 0 0 z.length
    have := polyBound_mono_cd (n := z.length) (le_refl 0) (le_max_right d 1)
    unfold polyBound at *; nlinarith
  have hpos : 1 ≤ (z.length + 2) ^ max d 1 := Nat.one_le_pow _ _ (by omega)
  exact runProg_seq_fst_exp (hp (evalPrim .fst z)) (by unfold polyBound at h1 ⊢; nlinarith)
    (by unfold polyBound at h2 ⊢; nlinarith)

/-- Every `E^A` language lies in `NE^A`. -/
theorem inE_subset_inNE {A : Oracle} {L : Word → Bool} (hL : InE A L) : InNE A L := by
  rcases hL with ⟨p, c, hp⟩
  refine ⟨fun z => L (evalPrim .fst z), 0, ⟨.seq (.prim .fst) p, c + 3, fun z => ?_⟩,
    fun x => ⟨fun hx => ⟨[], by simp, by simp [evalPrim, hx]⟩, fun ⟨_, _, hw⟩ => by simpa [evalPrim] using hw⟩⟩
  have hfl : (evalPrim .fst z).length ≤ z.length := by
    cases hu : unpairWord z with
    | none => simp [evalPrim, hu]
    | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
  exact runProg_seq_fst_exp (hp (evalPrim .fst z)) (by nlinarith) (by nlinarith)

/-- Exponential-time oracle function class `FEXP^A`: functions computable in `2^{poly(|x|)}` steps. -/
def InFExp (A : Oracle) (f : Word → Word) : Prop :=
  ∃ p c d, ∀ x, (runProg A p x (2 ^ polyBound c d x.length)).1 = some (f x)

/-- Extensionality for `InFExp`. -/
theorem inFExp_of_eq {A : Oracle} {f g : Word → Word} (hf : InFExp A f) (h : ∀ x, f x = g x) :
    InFExp A g := by
  rcases hf with ⟨p, c, d, hp⟩; exact ⟨p, c, d, fun x => by rw [← h x]; exact hp x⟩

/-- Every `FP^A` function lies in `FEXP^A`. -/
theorem inFExp_of_inFP {A : Oracle} {f : Word → Word} (hf : InFP A f) : InFExp A f := by
  rcases hf with ⟨p, c, d, hp⟩
  exact ⟨p, c, d, fun x => runProg_fst_mono (hp x) (Nat.le_of_lt Nat.lt_two_pow_self)⟩

-- Helper: sum of two powers of two bounded by a single `2 ^ polyBound`.
private theorem two_pow_poly_add_le (c1 d1 c2 d2 : Nat) :
    ∀ n, 2 ^ polyBound c1 d1 n + 2 ^ polyBound c2 d2 n ≤
      2 ^ polyBound (c1 + c2 + 2) (max d1 d2) n := by
  intro n
  have h1 : polyBound c1 d1 n + 1 ≤ polyBound (c1 + c2 + 2) (max d1 d2) n := by
    have hle := polyBound_mono_cd (n := n) (le_refl c1) (le_max_left d1 d2)
    have hpos : 1 ≤ (n + 2) ^ max d1 d2 := Nat.one_le_pow _ _ (by omega)
    unfold polyBound at hle ⊢; nlinarith
  have h2 : polyBound c2 d2 n + 1 ≤ polyBound (c1 + c2 + 2) (max d1 d2) n := by
    have hle := polyBound_mono_cd (n := n) (le_refl c2) (le_max_right d1 d2)
    have hpos : 1 ≤ (n + 2) ^ max d1 d2 := Nat.one_le_pow _ _ (by omega)
    unfold polyBound at hle ⊢; nlinarith
  set E := polyBound (c1 + c2 + 2) (max d1 d2) n
  have hp1 : 2 ^ polyBound c1 d1 n ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ polyBound c2 d2 n ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hE : 1 ≤ E := polyBound_pos _ _ _
  have hsp : 2 ^ E = 2 ^ (E - 1) + 2 ^ (E - 1) := by
    conv_lhs => rw [show E = (E - 1) + 1 by omega]
    rw [Nat.pow_succ]; omega
  omega

/-- Composition of `InFExp` functions when the inner function has polynomial output length. -/
theorem inFExp_comp_polyLen {A : Oracle} {f g : Word → Word}
    (hf : InFExp A f) (hlen : ∃ cL dL, ∀ x, (f x).length ≤ polyBound cL dL x.length)
    (hg : InFExp A g) : InFExp A (fun x => g (f x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hlen with ⟨cL, dL, hL⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  let cC := (cg + 1) * (cL + 3) ^ dg
  let dC := dg * dL
  refine ⟨.seq pf pg, cf + cC + 2, max df dC, fun x => ?_⟩
  have htot := two_pow_poly_add_le cf df cC dC x.length
  apply runProg_fst_mono (fuel₁ := 2 ^ polyBound cf df x.length + 2 ^ polyBound cC dC x.length) _ htot
  obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := 2 ^ polyBound cC dC x.length) (hpf x)
  rw [runProg, h1]
  have hrle : r1 ≤ 2 ^ polyBound cf df x.length + 2 ^ polyBound cC dC x.length := by
    have := (runProg_invariants A (2 ^ polyBound cf df x.length + 2 ^ polyBound cC dC x.length) pf x).1
    rw [h1] at this; exact this
  simp only [hrle, ↓reduceDIte]
  have hgx := hpg (f x)
  have hbd : polyBound cg dg (f x).length ≤ polyBound cC dC x.length :=
    le_trans (polyBound_mono_n (hL x)) (polyBound_comp_le cg dg cL dL x.length)
  exact runProg_fst_mono hgx (le_trans (Nat.pow_le_pow_right (by omega) hbd) hrem1)

/-- Pairing of two `InFExp` functions with polynomial output lengths. -/
theorem inFExp_pair {A : Oracle} {f g : Word → Word}
    (hf : InFExp A f) (hfl : ∃ c1 d1, ∀ x, (f x).length ≤ polyBound c1 d1 x.length)
    (hg : InFExp A g) (hgl : ∃ c2 d2, ∀ x, (g x).length ≤ polyBound c2 d2 x.length) :
    InFExp A (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩; rcases hfl with ⟨c1, d1, hl1⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩; rcases hgl with ⟨c2, d2, hl2⟩
  let C := cf + cg + 2 * c1 + c2 + 10
  let D := max (max df dg) (max d1 d2)
  refine ⟨.pair pf pg, C, D, fun x => ?_⟩
  set f1 := 2 ^ polyBound cf df x.length
  set f2 := 2 ^ polyBound cg dg x.length
  set f3 := 2 * (f x).length + (g x).length + 2
  have hf3 : f3 ≤ 2 ^ polyBound (2 * c1 + c2 + 5) (max d1 d2) x.length := by
    have h1 := le_trans (hl1 x) (polyBound_mono_cd (le_refl _) (le_max_left d1 d2))
    have h2 := le_trans (hl2 x) (polyBound_mono_cd (le_refl _) (le_max_right d1 d2))
    have hpos : 1 ≤ (x.length + 2) ^ max d1 d2 := Nat.one_le_pow _ _ (by omega)
    have hsum : f3 ≤ polyBound (2 * c1 + c2 + 5) (max d1 d2) x.length := by
      unfold f3 polyBound at h1 h2 ⊢; nlinarith
    exact le_trans hsum (Nat.le_of_lt Nat.lt_two_pow_self)
  have htot : f1 + f2 + f3 ≤ 2 ^ polyBound C D x.length := by
    have ha := two_pow_poly_add_le cf df cg dg x.length
    have hb := two_pow_poly_add_le (cf + cg + 2) (max df dg) (2 * c1 + c2 + 5) (max d1 d2) x.length
    have hcd : polyBound (cf + cg + 2 + (2 * c1 + c2 + 5) + 2) (max (max df dg) (max d1 d2)) x.length ≤
        polyBound C D x.length := polyBound_mono_cd (by omega) (le_refl _)
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hcd
    omega
  apply runProg_fst_mono (fuel₁ := f1 + (f2 + f3)) _ (by omega)
  obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := f2 + f3) (hpf x)
  rw [runProg, h1]
  have hr1le : r1 ≤ f1 + (f2 + f3) := by
    have := (runProg_invariants A (f1 + (f2 + f3)) pf x).1; rw [h1] at this; exact this
  simp only [hr1le, ↓reduceDIte]
  obtain ⟨r2, qs2, h2, hrem2⟩ := runProg_halts_with_slack (Δ := r1 - f2) (hpg x)
  have hr1eq : f2 + (r1 - f2) = r1 := by omega
  rw [hr1eq] at h2; rw [h2]; dsimp only
  have hcost : (pairWord (f x) (g x)).length + 1 ≤ r2 := by rw [pairWord_length]; omega
  split_ifs; · rfl
  · omega

/-- Conditional branching in `InFExp`. -/
theorem inFExp_if {A : Oracle} {c t e : Word → Word}
    (hc : InFExp A c) (ht : InFExp A t) (he : InFExp A e) :
    InFExp A (fun x => if (c x).isEmpty then e x else t x) := by
  rcases hc with ⟨pc, cc, dc, hpc⟩; rcases ht with ⟨pt, ct, dt, hpt⟩; rcases he with ⟨pe, ce, de, hpe⟩
  let C := cc + ct + ce + 6
  let D := max dc (max dt de)
  refine ⟨.ifNonEmpty pc pt pe, C, D, fun x => ?_⟩
  set f1 := 2 ^ polyBound cc dc x.length
  set f2 := 2 ^ polyBound (max ct ce) (max dt de) x.length
  have htot : f1 + f2 ≤ 2 ^ polyBound C D x.length := by
    have h1 := two_pow_poly_add_le cc dc (max ct ce) (max dt de) x.length
    have h2 : polyBound (cc + max ct ce + 2) (max dc (max dt de)) x.length ≤ polyBound C D x.length :=
      polyBound_mono_cd (by omega) (le_refl _)
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
  apply runProg_fst_mono (fuel₁ := f1 + f2) _ htot
  obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := f2) (hpc x)
  rw [runProg, h1]
  have hr1le : r1 ≤ f1 + f2 := by
    have := (runProg_invariants A (f1 + f2) pc x).1; rw [h1] at this; exact this
  simp only [hr1le, ↓reduceDIte]
  split_ifs with hem
  · exact runProg_fst_mono (hpe x) (le_trans (Nat.pow_le_pow_right (by omega)
      (polyBound_mono_cd (le_max_right ct ce) (le_max_right dt de))) hrem1)
  · exact runProg_fst_mono (hpt x) (le_trans (Nat.pow_le_pow_right (by omega)
      (polyBound_mono_cd (le_max_left ct ce) (le_max_left dt de))) hrem1)

/-- Exponential-iteration countdown combinator: iterating an `InFExp` state transformer `body`
(ignoring the countdown counter) for `2 ^ polyBound cM dM |x|` steps while the state remains
polynomially bounded stays in `InFExp A`. -/
theorem inFExp_iterCountdown_body {A : Oracle} {body init : Word → Word}
    (cM dM cS dS : Nat)
    (hbody : InFExp A body) (hinit : InFP A init)
    (hbd : ∀ x, IterStateBound (fun z => body (evalPrim .snd z)) (polyBound cS dS x.length)
      (List.replicate (2 ^ polyBound cM dM x.length) true) (init x)) :
    InFExp A (fun x => iterCountdown (fun z => body (evalPrim .snd z))
      (List.replicate (2 ^ polyBound cM dM x.length) true) (init x)) := by
  rcases hbody with ⟨pB, cB, dB, hpB⟩
  rcases hinit with ⟨pI, cI, dI, hpI⟩
  let cBS := (cB + 1) * (cS + 3) ^ dB
  let dBS := dB * dS
  let pStep : OracleWordProg := .seq (.prim .snd) pB
  let pAll : OracleWordProg := .seq (.pair (.prim (.expPad cM dM)) pI) (.loop pStep)
  let C := 4 * (cM + cS + cBS + cI + 6)
  let D := max (max dM dS) (max (max dBS dI) 1)
  refine ⟨pAll, C, D, fun x => ?_⟩
  set M := 2 ^ polyBound cM dM x.length
  set S := polyBound cS dS x.length
  set F_B := 2 ^ polyBound cBS dBS x.length
  set stepF := (2 * M + 2 * S + 3) + F_B
  -- Step 1: Show `LoopStepFits A pStep (fun z => body (evalPrim .snd z)) stepF` on the countdown.
  have hfits : LoopStepFits A pStep (fun z => body (evalPrim .snd z)) stepF
      (List.replicate M true) (init x) := by
    have hgen : ∀ (m : Nat) (st : Word), m ≤ M →
        IterStateBound (fun z => body (evalPrim .snd z)) S (List.replicate m true) st →
        LoopStepFits A pStep (fun z => body (evalPrim .snd z)) stepF (List.replicate m true) st := by
      intro m
      induction m with
      | zero => intro _ _ _; trivial
      | succ m' ih =>
        intro st hm hsb
        rcases hsb with ⟨hstS, hnext⟩
        refine ⟨?_, ih _ (by omega) hnext⟩
        -- Execute `pStep = .seq (.prim .snd) pB` on `pairWord (true :: replicate m' true) st` with fuel `stepF`.
        set z := pairWord (true :: List.replicate m' true) st
        have hcost : primCost .snd z ≤ 2 * M + 2 * S + 3 := by
          simp only [primCost, evalPrim, z, unpairWord_pairWord, pairWord_length, List.length_cons,
            List.length_replicate]; omega
        apply runProg_fst_mono (fuel₁ := primCost .snd z + F_B) _ (by omega)
        rw [runProg]
        have h1 : runProg A (.prim .snd) z (primCost .snd z + F_B) = (some st, F_B, []) := by
          rw [runProg]
          have hle : primCost .snd z ≤ primCost .snd z + F_B := Nat.le_add_right _ _
          simp [hle, z, evalPrim]
        rw [h1]
        have hrem : F_B ≤ primCost .snd z + F_B := Nat.le_add_left _ _
        simp only [hrem, ↓reduceDIte]
        have hbdB : polyBound cB dB st.length ≤ polyBound cBS dBS x.length :=
          le_trans (polyBound_mono_n hstS) (polyBound_comp_le cB dB cS dS x.length)
        have hres := runProg_fst_mono (hpB st) (Nat.pow_le_pow_right (by omega) hbdB)
        simpa [z, evalPrim] using hres
    exact hgen M (init x) (le_refl _) (hbd x)
  have hloop := runProg_loop_of_fits (A := A) (pStep := pStep)
    (step := fun z => body (evalPrim .snd z)) (List.replicate M true) (init x) hfits
  simp only [List.length_replicate] at hloop
  -- Step 2: Total fuel bound for `pAll = .seq (.pair (.prim (.expPad cM dM)) pI) (.loop pStep)`.
  set F_loop := M * (stepF + 2 * M + 2) + 1
  set F_exp := x.length + M + 2
  set F_init := polyBound cI dI x.length
  set F_pair := 2 * M + (init x).length + 2
  have hinitLen : (init x).length ≤ x.length + F_init := by
    have := (runProg_invariants A F_init pI x).2.2.2 (init x) (hpI x); omega
  have hTotLe : (F_exp + F_init + F_pair) + F_loop ≤ 2 ^ polyBound C D x.length := by
    set E := polyBound (cM + cS + cBS + cI + 6) D x.length
    have hposD : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    have hM_le : polyBound cM dM x.length ≤ E :=
      polyBound_mono_cd (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hBS_le : polyBound cBS dBS x.length ≤ E :=
      polyBound_mono_cd (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hS_le : S ≤ E := polyBound_mono_cd (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hI_le : F_init ≤ E :=
      polyBound_mono_cd (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hx_le : x.length + 2 ≤ E := by
      have h1 : x.length + 2 ≤ (x.length + 2) ^ D := by
        have hge : 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ D := Nat.pow_le_pow_right (by omega) hge
      unfold E polyBound; nlinarith
    have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by omega)
    have hM2 : M ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hM_le
    have hFB2 : F_B ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hBS_le
    have hS2 : S ≤ 2 ^ E := le_trans hS_le (Nat.le_of_lt Nat.lt_two_pow_self)
    have hI2 : F_init ≤ 2 ^ E := le_trans hI_le (Nat.le_of_lt Nat.lt_two_pow_self)
    have hx2 : x.length + 2 ≤ 2 ^ E := le_trans hx_le (Nat.le_of_lt Nat.lt_two_pow_self)
    have h2E_sq : 16 * 2 ^ E * 2 ^ E ≤ 2 ^ (2 * E + 4) := by
      have hmul : 2 ^ E * 2 ^ E = 2 ^ (2 * E) := by rw [← Nat.pow_add]; congr 1; omega
      have h16 : 2 ^ (2 * E + 4) = 16 * 2 ^ (2 * E) := by rw [Nat.pow_add]; norm_num; ring
      nlinarith
    have hE4 : 2 * E + 4 ≤ polyBound C D x.length := by unfold E C polyBound; nlinarith
    have hpowE : 2 ^ (2 * E + 4) ≤ 2 ^ polyBound C D x.length := Nat.pow_le_pow_right (by omega) hE4
    have hstepF_le : stepF + 2 * M + 2 ≤ 10 * 2 ^ E := by unfold stepF; omega
    have hFloop_le : F_loop ≤ 10 * 2 ^ E * 2 ^ E + 1 := by
      unfold F_loop
      have : M * (stepF + 2 * M + 2) ≤ 2 ^ E * (10 * 2 ^ E) := Nat.mul_le_mul hM2 hstepF_le
      nlinarith
    have hPrep_le : F_exp + F_init + F_pair ≤ 8 * 2 ^ E := by unfold F_exp F_pair; omega
    have h2E_sq' : 20 * 2 ^ E * 2 ^ E ≤ 2 ^ (2 * E + 5) := by
      have hmul : 2 ^ E * 2 ^ E = 2 ^ (2 * E) := by rw [← Nat.pow_add]; congr 1; omega
      have h32 : 2 ^ (2 * E + 5) = 32 * 2 ^ (2 * E) := by rw [Nat.pow_add]; norm_num; ring
      nlinarith
    have hE5 : 2 * E + 5 ≤ polyBound C D x.length := by unfold E C polyBound; nlinarith
    have hpowE5 : 2 ^ (2 * E + 5) ≤ 2 ^ polyBound C D x.length := Nat.pow_le_pow_right (by omega) hE5
    nlinarith
  apply runProg_fst_mono (fuel₁ := (F_exp + F_init + F_pair) + F_loop) _ hTotLe
  rw [runProg]
  have hPairRun : ∃ rP qsP, runProg A (.pair (.prim (.expPad cM dM)) pI) x ((F_exp + F_init + F_pair) + F_loop) =
      (some (pairWord (List.replicate M true) (init x)), rP, qsP) ∧ F_loop ≤ rP := by
    rw [runProg]
    have hexpCost : primCost (.expPad cM dM) x ≤ F_exp := by
      simp only [primCost, evalPrim, List.length_replicate, F_exp, M]; omega
    set rem1 := ((F_exp + F_init + F_pair) + F_loop) - primCost (.expPad cM dM) x
    have hr1 : runProg A (.prim (.expPad cM dM)) x ((F_exp + F_init + F_pair) + F_loop) =
        (some (List.replicate M true), rem1, []) := by
      rw [runProg]
      have hle : primCost (.expPad cM dM) x ≤ (F_exp + F_init + F_pair) + F_loop := by omega
      simp [hle, evalPrim, M, rem1]
    rw [hr1]
    have hrem1 : rem1 ≤ (F_exp + F_init + F_pair) + F_loop := Nat.sub_le _ _
    simp only [hrem1, ↓reduceDIte]
    have hrem1ge : F_init + (F_pair + F_loop) ≤ rem1 := by unfold rem1; omega
    obtain ⟨r2, qs2, h2, hrem2⟩ := runProg_halts_with_slack (Δ := rem1 - F_init) (hpI x)
    have hreq : F_init + (rem1 - F_init) = rem1 := by omega
    rw [hreq] at h2; rw [h2]; dsimp only
    have hcostP : (List.replicate M true).length + (init x).length + 1 ≤ r2 := by
      simp only [List.length_replicate]; omega
    simp only [hcostP, ↓reduceIte, List.nil_append]
    exact ⟨r2 - ((List.replicate M true).length + (init x).length + 1), qs2, rfl, by
      simp only [List.length_replicate]; omega⟩
  rcases hPairRun with ⟨rP, qsP, hP, hFlP⟩
  rw [hP]
  have hrPle : rP ≤ (F_exp + F_init + F_pair) + F_loop := by
    have := (runProg_invariants A ((F_exp + F_init + F_pair) + F_loop)
      (.pair (.prim (.expPad cM dM)) pI) x).1
    rw [hP] at this; exact this
  simp only [hrPle, ↓reduceDIte]
  exact runProg_fst_mono hloop hFlP

-- Rank of `List.replicate K true` is `2^(K+1) - 2`.
private theorem wordRank_replicate_true (K : Nat) :
    wordRank (List.replicate K true) = 2 ^ (K + 1) - 2 := by
  have h1 : bitsToNat (List.replicate K true).reverse = 2 ^ K - 1 := by
    rw [List.reverse_replicate]
    induction K with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, bitsToNat, ↓reduceIte, ih, Nat.pow_succ]
      have := Nat.one_le_pow m 2 (by omega); omega
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
  simp only [wordRank, List.length_replicate, h1, Nat.pow_succ]; omega

-- General downward `wordRank` scan lemma for any Boolean predicate `P : Word → Word → Bool`:
-- scanning `M ≥ wordRank (replicate K true) + 1` steps with `step(pairWord _ (pairWord x (pairWord u acc)))`
-- computes `decide (∃ u, |u| ≤ B → ...)` or `decide (∀ u, |u| ≤ B → ...)`.
private theorem iterCountdown_append_ignore {body : Word → Word} (a b st : Word) :
    iterCountdown (fun z => body (evalPrim .snd z)) (a ++ b) st =
      iterCountdown (fun z => body (evalPrim .snd z)) b
        (iterCountdown (fun z => body (evalPrim .snd z)) a st) := by
  induction a generalizing st with
  | nil => rfl
  | cons _ as ih => simp only [List.cons_append, iterCountdown, evalPrim, unpairWord_pairWord]; exact ih _

private theorem prevLenLex_length_le (w : Word) : (prevLenLex w).length ≤ w.length := by
  unfold prevLenLex
  cases hr : wordRank w with
  | zero => simp
  | succ r =>
    exact len_le_of_wordRank_le (by rw [wordRank_rankToWord, hr]; omega)

/-- `prevLenLex` is computable in `FP^A`. -/
theorem inFP_prevLenLex (A : Oracle) : InFP A prevLenLex :=
  inFP_prim_linear A .prevLenLexOp (fun x => le_trans (prevLenLex_length_le x) (by omega))

-- Generic `∀`-quantifier over `v` of length `≤ B` in `InFExp A` (used for `Σ_2^{P,A} ⊆ EXP^A`).
open Classical in
private theorem inFExp_forall_bounded {A : Oracle} {P : Word → Word → Bool}
    (cB dB : Nat) (hP : InFExp A (fun z => boolToWord (P (evalPrim .fst z) (evalPrim .snd z)))) :
    InFExp A (fun x => boolToWord (decide (∀ v : Word, v.length ≤ polyBound cB dB x.length → P x v = true))) := by
  let body : Word → Word := fun st =>
    let x := evalPrim .fst st; let r := evalPrim .snd st
    let v := evalPrim .fst r; let acc := evalPrim .snd r
    let ok := if v.length ≤ polyBound cB dB x.length then if P x v then acc else [] else acc
    pairWord x (pairWord (prevLenLex v) ok)
  have hbody : InFExp A body := by
    have hx := inFP_fst A
    have hv := inFP_comp (inFP_snd A) (inFP_fst A)
    have hacc := inFP_comp (inFP_snd A) (inFP_snd A)
    have hlen : InFP A (fun st => boolToWord (decide ((evalPrim .fst (evalPrim .snd st)).length ≤
        polyBound cB dB (evalPrim .fst st).length))) :=
      inFP_of_eq (inFP_leLen hv (inFP_comp hx (inFP_polyPad A cB dB))) (fun _ => by simp)
    have hPxv : InFExp A (fun st => boolToWord (P (evalPrim .fst st) (evalPrim .fst (evalPrim .snd st)))) :=
      inFExp_of_eq (inFExp_comp_polyLen (inFExp_of_inFP (inFP_pair hx hv))
        (inFP_output_len_le (inFP_pair hx hv)) hP) (fun _ => by simp [evalPrim])
    let okFn : Word → Word := fun st =>
      if (evalPrim .fst (evalPrim .snd st)).length ≤ polyBound cB dB (evalPrim .fst st).length then
        if P (evalPrim .fst st) (evalPrim .fst (evalPrim .snd st)) then
          evalPrim .snd (evalPrim .snd st) else []
      else evalPrim .snd (evalPrim .snd st)
    have hok : InFExp A okFn := by
      refine inFExp_of_eq (inFExp_if (inFExp_of_inFP hlen)
        (inFExp_if hPxv (inFExp_of_inFP hacc) (inFExp_of_inFP (inFP_const A [])))
        (inFExp_of_inFP hacc)) fun st => ?_
      dsimp only [okFn]
      by_cases h1 : (evalPrim .fst (evalPrim .snd st)).length ≤ polyBound cB dB (evalPrim .fst st).length
      · cases P (evalPrim .fst st) (evalPrim .fst (evalPrim .snd st)) <;> simp [boolToWord, h1]
      · simp [boolToWord, h1]
    have hokLen : ∃ c d, ∀ st, (okFn st).length ≤ polyBound c d st.length := by
      rcases inFP_output_len_le hacc with ⟨c, d, hc⟩
      exact ⟨c, d, fun st => by dsimp only [okFn]; split_ifs <;> [exact hc st; simp; exact hc st]⟩
    have hpv := inFP_comp hv (inFP_prevLenLex A)
    have hr := inFExp_pair (inFExp_of_inFP hpv) (inFP_output_len_le hpv) hok hokLen
    have hrLen : ∃ c d, ∀ st, (pairWord (prevLenLex (evalPrim .fst (evalPrim .snd st))) (okFn st)).length ≤
        polyBound c d st.length := by
      rcases inFP_output_len_le hpv with ⟨c1, d1, h1⟩; rcases hokLen with ⟨c2, d2, h2⟩
      refine ⟨2 * c1 + c2 + 4, max d1 d2, fun st => ?_⟩
      rw [pairWord_length]
      have ha := le_trans (h1 st) (polyBound_mono_cd (le_refl _) (le_max_left d1 d2))
      have hb := le_trans (h2 st) (polyBound_mono_cd (le_refl _) (le_max_right d1 d2))
      have hpos : 1 ≤ (st.length + 2) ^ max d1 d2 := Nat.one_le_pow _ _ (by omega)
      unfold polyBound at ha hb ⊢; nlinarith
    exact inFExp_pair (inFExp_of_inFP hx) (inFP_output_len_le hx) hr hrLen
  let init : Word → Word := fun x => pairWord x (pairWord (List.replicate (polyBound (cB + 1) dB x.length) true) [true])
  have hinit : InFP A init :=
    inFP_pair (inFP_id A) (inFP_pair (inFP_polyPad A (cB + 1) dB) (inFP_const A [true]))
  have hScan : ∀ (x : Word) (k : Nat) (acc : Bool),
      iterCountdown (fun z => body (evalPrim .snd z)) (List.replicate (k + 1) true)
        (pairWord x (pairWord (rankToWord k) (boolToWord acc))) =
      pairWord x (pairWord [] (boolToWord (acc && decide (∀ r ≤ k, (rankToWord r).length ≤
        polyBound cB dB x.length → P x (rankToWord r) = true)))) := by
    intro x k; induction k with
    | zero =>
      intro acc
      simp only [List.replicate_succ, List.replicate_zero, iterCountdown, body, evalPrim,
        unpairWord_pairWord, prevLenLex, wordRank_rankToWord]
      have h0 : rankToWord 0 = [] := by decide
      rw [h0]
      cases acc <;> cases hP0 : P x [] <;> simp [boolToWord, hP0, h0]
    | succ k ih =>
      intro acc
      rw [List.replicate_succ, iterCountdown]
      have hs : body (evalPrim .snd (pairWord (true :: List.replicate (k + 1) true)
          (pairWord x (pairWord (rankToWord (k + 1)) (boolToWord acc))))) =
          pairWord x (pairWord (rankToWord k) (boolToWord
            (acc && (if (rankToWord (k + 1)).length ≤ polyBound cB dB x.length then
              P x (rankToWord (k + 1)) else true)))) := by
        simp only [body, evalPrim, unpairWord_pairWord, prevLenLex, wordRank_rankToWord]
        by_cases h1 : (rankToWord (k + 1)).length ≤ polyBound cB dB x.length
        · cases P x (rankToWord (k + 1)) <;> cases acc <;> simp [boolToWord, h1]
        · cases acc <;> simp [boolToWord, h1]
      rw [hs, ih]
      congr 1; congr 1; congr 1; apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ha, hk⟩, hall⟩; refine ⟨ha, fun r hr hrl => ?_⟩
        cases eq_or_lt_of_le hr with
        | inl hreq =>
          subst hreq
          by_cases hle : (rankToWord (k + 1)).length ≤ polyBound cB dB x.length
          · simp only [hle, ↓reduceIte] at hk; exact hk
          · exact absurd hrl hle
        | inr hlt => exact hall r (Nat.lt_succ_iff.mp hlt) hrl
      · rintro ⟨ha, hall⟩
        refine ⟨⟨ha, ?_⟩, fun r hr hrl => hall r (Nat.le_succ_of_le hr) hrl⟩
        by_cases hlen : (rankToWord (k + 1)).length ≤ polyBound cB dB x.length
        · simp only [hlen, ↓reduceIte]; exact hall (k + 1) (le_refl _) hlen
        · simp only [hlen, ↓reduceIte]
  have hExtra : ∀ (x : Word) (m : Nat) (acc : Bool),
      iterCountdown (fun z => body (evalPrim .snd z)) (List.replicate m true)
        (pairWord x (pairWord [] (boolToWord acc))) =
      pairWord x (pairWord [] (boolToWord (if m = 0 then acc else acc && P x []))) := by
    intro x m; induction m with
    | zero => intro acc; simp [iterCountdown]
    | succ m ih =>
      intro acc
      rw [List.replicate_succ, iterCountdown]
      have h0 : ([] : Word).length ≤ polyBound cB dB x.length := Nat.zero_le _
      have hp0 : prevLenLex [] = [] := by decide
      have hs : body (evalPrim .snd (pairWord (true :: List.replicate m true)
          (pairWord x (pairWord [] (boolToWord acc))))) =
          pairWord x (pairWord [] (boolToWord (acc && P x []))) := by
        simp only [body, evalPrim, unpairWord_pairWord, h0, ↓reduceIte, hp0]
        cases acc <;> cases P x [] <;> simp [boolToWord]
      rw [hs, ih]; cases m with
      | zero => simp
      | succ m' => simp only [Nat.succ_ne_zero, ↓reduceIte]; cases acc <;> cases P x [] <;> rfl
  have hState : ∀ x, IterStateBound (fun z => body (evalPrim .snd z))
      (polyBound (4 * cB + 12) (max dB 1) x.length)
      (List.replicate (2 ^ polyBound (cB + 2) dB x.length) true) (init x) := by
    intro x
    set K := polyBound (cB + 1) dB x.length
    set S := polyBound (4 * cB + 12) (max dB 1) x.length
    have hK_S : 2 * x.length + 2 * K + 4 ≤ S := by
      have hK1 : K ≤ polyBound (cB + 1) (max dB 1) x.length := polyBound_mono_cd (le_refl _) (le_max_left _ _)
      have hx1 : x.length + 2 ≤ (x.length + 2) ^ max dB 1 := by
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ max dB 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpos : 1 ≤ (x.length + 2) ^ max dB 1 := Nat.one_le_pow _ _ (by omega)
      unfold S polyBound at hK1 ⊢; nlinarith
    have hgen : ∀ (m : Nat) (v : Word) (acc : Bool), v.length ≤ K →
        IterStateBound (fun z => body (evalPrim .snd z)) S
          (List.replicate m true) (pairWord x (pairWord v (boolToWord acc))) := by
      intro m; induction m with
      | zero => intro _ _ _; trivial
      | succ m ih =>
        intro v acc hv
        refine ⟨by have := boolToWord_length_le acc; simp only [pairWord_length]; omega, ?_⟩
        have hs : body (evalPrim .snd (pairWord (true :: List.replicate m true)
            (pairWord x (pairWord v (boolToWord acc))))) =
            pairWord x (pairWord (prevLenLex v) (boolToWord
              (if v.length ≤ polyBound cB dB x.length then (if P x v then acc else false) else acc))) := by
          simp only [body, evalPrim, unpairWord_pairWord]; split_ifs <;> cases acc <;> rfl
        rw [show (fun z => body (evalPrim .snd z)) (pairWord (true :: List.replicate m true)
            (pairWord x (pairWord v (boolToWord acc)))) = _ from hs]
        exact ih _ _ (le_trans (prevLenLex_length_le v) hv)
    exact hgen _ (List.replicate K true) true (by simp)
  have hFinal : ∀ x, iterCountdown (fun z => body (evalPrim .snd z))
      (List.replicate (2 ^ polyBound (cB + 2) dB x.length) true) (init x) =
      pairWord x (pairWord [] (boolToWord
        (decide (∀ v : Word, v.length ≤ polyBound cB dB x.length → P x v = true)))) := by
    intro x
    set K := polyBound (cB + 1) dB x.length
    set M := 2 ^ polyBound (cB + 2) dB x.length
    set R := wordRank (List.replicate K true)
    have hKgt : polyBound cB dB x.length < K := by
      have hpos : 1 ≤ (x.length + 2) ^ dB := Nat.one_le_pow _ _ (by omega)
      unfold K polyBound; nlinarith
    have hMge : R + 1 ≤ M := by
      rw [show R = 2 ^ (K + 1) - 2 from wordRank_replicate_true K]
      have hle : K + 1 ≤ polyBound (cB + 2) dB x.length := by
        have hpos : 1 ≤ (x.length + 2) ^ dB := Nat.one_le_pow _ _ (by omega)
        unfold K polyBound; nlinarith
      have hpow : 2 ^ (K + 1) ≤ M := Nat.pow_le_pow_right (by omega) hle
      have h2 : 2 ≤ 2 ^ (K + 1) := by have := Nat.one_le_pow K 2 (by omega); rw [Nat.pow_succ]; omega
      omega
    have hsp : List.replicate M true = List.replicate (R + 1) true ++ List.replicate (M - (R + 1)) true := by
      rw [← List.replicate_add]; congr 1; omega
    simp only [init]
    rw [hsp, iterCountdown_append_ignore]
    have hrt : rankToWord R = List.replicate K true := rankToWord_wordRank _
    have h1 := hScan x R true
    rw [hrt] at h1
    change iterCountdown (fun z => body (evalPrim .snd z)) (List.replicate (M - (R + 1)) true)
      (iterCountdown (fun z => body (evalPrim .snd z)) (List.replicate (R + 1) true)
        (pairWord x (pairWord (List.replicate K true) (boolToWord true)))) = _
    rw [h1, hExtra]
    congr 1; congr 1; congr 1; apply Bool.eq_iff_iff.mpr
    have hallIff : (∀ r ≤ R, (rankToWord r).length ≤ polyBound cB dB x.length → P x (rankToWord r) = true) ↔
        (∀ v : Word, v.length ≤ polyBound cB dB x.length → P x v = true) := by
      constructor
      · intro h v hv
        have hrle : wordRank v ≤ R := by
          have := wordRank_lt_of_len_lt (x := v) (y := List.replicate K true) (by simp; omega); omega
        simpa [rankToWord_wordRank] using h (wordRank v) hrle (by simpa using hv)
      · intro h r _ hr; exact h (rankToWord r) hr
    by_cases hm0 : M - (R + 1) = 0
    · simp only [hm0, ↓reduceIte, Bool.true_and, decide_eq_true_eq]; exact hallIff
    · simp only [hm0, ↓reduceIte, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => hallIff.mp h.1, fun h => ⟨hallIff.mpr h, h [] (Nat.zero_le _)⟩⟩
  have hLoop := inFExp_iterCountdown_body (cB + 2) dB (4 * cB + 12) (max dB 1) hbody hinit hState
  have hOut := inFExp_comp_polyLen hLoop
    (⟨4 * cB + 12, max dB 1, fun x => by
      rw [hFinal x]
      have hb := boolToWord_length_le (decide (∀ v : Word, v.length ≤ polyBound cB dB x.length → P x v = true))
      simp only [pairWord_length, List.length_nil]
      have hx1 : x.length + 2 ≤ (x.length + 2) ^ max dB 1 := by
        calc x.length + 2 = (x.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (x.length + 2) ^ max dB 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpos : 1 ≤ (x.length + 2) ^ max dB 1 := Nat.one_le_pow _ _ (by omega)
      have hpb : 2 * x.length + 3 ≤ polyBound (4 * cB + 12) (max dB 1) x.length := by
        unfold polyBound; nlinarith
      omega⟩)
    (inFExp_of_inFP (inFP_comp (inFP_snd A) (inFP_snd A)))
  exact inFExp_of_eq hOut (fun x => by rw [hFinal x]; simp [evalPrim])

/-- Negation closure of `InFExp` Boolean predicates. -/
theorem inEXP_compl {A : Oracle} {L : Word → Bool} (hL : InEXP A L) :
    InEXP A (fun x => !L x) :=
  inFExp_of_eq (inFExp_if hL (inFExp_of_inFP (inFP_const A [])) (inFExp_of_inFP (inFP_const A [true])))
    (fun x => by cases h : L x <;> simp [boolToWord, h])

open Classical in
/-- Every `Σ_2^{P,A}` language lies in `EXP^A`. -/
theorem inSigma2_subset_inEXP {A : Oracle} {L : Word → Bool} (hL : InSigma2 A L) :
    InEXP A L := by
  rcases hL with ⟨V, c1, d1, c2, d2, hV, hiff⟩
  have hInner' : InFExp A (fun p => boolToWord (decide (∀ v : Word,
      v.length ≤ polyBound c2 d2 (evalPrim .fst p).length →
        V (pairWord (evalPrim .fst p) (pairWord (evalPrim .snd p) v)) = true))) := by
    let P' : Word → Word → Bool := fun p v =>
      if v.length ≤ polyBound c2 d2 (evalPrim .fst p).length then
        V (pairWord (evalPrim .fst p) (pairWord (evalPrim .snd p) v))
      else true
    have hP' : InFP A (fun z => boolToWord (P' (evalPrim .fst z) (evalPrim .snd z))) := by
      have hp := inFP_fst A; have hv := inFP_snd A
      have hx := inFP_comp hp (inFP_fst A); have hu := inFP_comp hp (inFP_snd A)
      have hlen := inFP_leLen hv (inFP_comp hx (inFP_polyPad A c2 d2))
      have hVz := inFP_comp (inFP_pair hx (inFP_pair hu hv)) hV
      refine inFP_of_eq (inFP_if hlen hVz (inFP_const A [true])) fun z => ?_
      by_cases h1 : (evalPrim .snd z).length ≤ polyBound c2 d2 (evalPrim .fst (evalPrim .fst z)).length
      · simp [P', boolToWord, h1]
      · simp [P', boolToWord, h1]
    refine inFExp_of_eq (inFExp_forall_bounded c2 d2 (inFExp_of_inFP hP')) fun p => ?_
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    have hfle : (evalPrim .fst p).length ≤ p.length := by
      cases hu : unpairWord p with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    constructor
    · intro h v hv
      have hv2 : v.length ≤ polyBound c2 d2 p.length := le_trans hv (polyBound_mono_n hfle)
      have := h v hv2; simp only [P', hv, ↓reduceIte] at this; exact this
    · intro h v _
      simp only [P']; by_cases hv : v.length ≤ polyBound c2 d2 (evalPrim .fst p).length
      · simp only [hv, ↓reduceIte]; exact h v hv
      · simp only [hv, ↓reduceIte]
  have hNotInner : InFExp A (fun z => boolToWord (!(decide (∀ v : Word,
      v.length ≤ polyBound c2 d2 (evalPrim .fst z).length →
        V (pairWord (evalPrim .fst z) (pairWord (evalPrim .snd z) v)) = true)))) :=
    inEXP_compl hInner'
  have hForallNot := inFExp_forall_bounded (P := fun x u => !(decide (∀ v : Word,
      v.length ≤ polyBound c2 d2 x.length → V (pairWord x (pairWord u v)) = true))) c1 d1
    (inFExp_of_eq (inFExp_comp_polyLen (inFExp_of_inFP (inFP_pair (inFP_fst A) (inFP_snd A)))
      (inFP_output_len_le (inFP_pair (inFP_fst A) (inFP_snd A))) hNotInner)
      (fun z => by
        have hf : evalPrim .fst (pairWord (evalPrim .fst z) (evalPrim .snd z)) = evalPrim .fst z := by
          simp [evalPrim]
        have hs : evalPrim .snd (pairWord (evalPrim .fst z) (evalPrim .snd z)) = evalPrim .snd z := by
          simp [evalPrim]
        rw [hf, hs]))
  refine inFExp_of_eq (inEXP_compl hForallNot) fun x => ?_
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [hiff x]
  constructor
  · intro h
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    by_contra hno
    apply h; intro u hu
    rw [Bool.not_eq_true', decide_eq_false_iff_not]; intro hv
    exact hno ⟨u, hu, hv⟩
  · rintro ⟨u, hu, hv⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not]; intro hall
    have h1 := hall u hu
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1 hv

/-- `InEXP A` is closed under polynomial-time many-one reductions. -/
theorem inEXP_closed_under_polyRed {A : Oracle} {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : InFP A f) (hred : ∀ x, L₁ x = L₂ (f x)) (h₂ : InEXP A L₂) : InEXP A L₁ :=
  inFExp_of_eq (inFExp_comp_polyLen (inFExp_of_inFP hf) (inFP_output_len_le hf) h₂) (fun x => by rw [hred x])

/-- `InP A` is closed under polynomial-time many-one reductions. -/
theorem inP_closed_under_polyRed {A : Oracle} {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : InFP A f) (hred : ∀ x, L₁ x = L₂ (f x)) (h₂ : InP A L₂) : InP A L₁ :=
  inFP_of_eq (inFP_comp hf h₂) (fun x => by rw [hred x])

/-- `InNP A` is closed under polynomial-time many-one reductions. -/
theorem inNP_closed_under_polyRed {A : Oracle} {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : InFP A f) (hred : ∀ x, L₁ x = L₂ (f x)) (h₂ : InNP A L₂) : InNP A L₁ := by
  rcases h₂ with ⟨V, c, d, hV, hiff⟩
  rcases inFP_output_len_le hf with ⟨cf, df, hfl⟩
  let C := (c + 1) * (cf + 3) ^ d
  let D := d * df
  let V' : Word → Bool := fun z =>
    let x := evalPrim .fst z; let w := evalPrim .snd z
    decide (w.length ≤ polyBound c d (f x).length) && V (pairWord (f x) w)
  have hV' : InP A V' := by
    have hx := inFP_fst A; have hw := inFP_snd A
    have hfx := inFP_comp hx hf
    have hlen := inFP_leLen hw (inFP_comp hfx (inFP_polyPad A c d))
    have hVz := inFP_comp (inFP_pair hfx hw) hV
    exact inP_of_eq (inP_and hlen hVz) (fun z => by simp [V'])
  refine ⟨V', C, D, hV', fun x => ?_⟩
  rw [hred x, hiff (f x)]
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, le_trans hw (le_trans (polyBound_mono_n (hfl x)) (polyBound_comp_le c d cf df x.length)),
      by simp [V', evalPrim, hw, hv]⟩
  · rintro ⟨w, _, hv⟩
    simp only [V', evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨w, hv.1, hv.2⟩

/-- `InSigma2 A` is closed under polynomial-time many-one reductions. -/
theorem inSigma2_closed_under_polyRed {A : Oracle} {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : InFP A f) (hred : ∀ x, L₁ x = L₂ (f x)) (h₂ : InSigma2 A L₂) : InSigma2 A L₁ := by
  rcases h₂ with ⟨V, c1, d1, c2, d2, hV, hiff⟩
  rcases inFP_output_len_le hf with ⟨cf, df, hfl⟩
  let C1 := (c1 + 1) * (cf + 3) ^ d1; let D1 := d1 * df
  let C2 := (c2 + 1) * (cf + 3) ^ d2; let D2 := d2 * df
  let V' : Word → Bool := fun z =>
    let x := evalPrim .fst z; let r := evalPrim .snd z
    let u := evalPrim .fst r; let v := evalPrim .snd r
    decide (u.length ≤ polyBound c1 d1 (f x).length) &&
      (if v.length ≤ polyBound c2 d2 (f x).length then V (pairWord (f x) (pairWord u v)) else true)
  have hV' : InP A V' := by
    have hx := inFP_fst A
    have hu := inFP_comp (inFP_snd A) (inFP_fst A)
    have hv := inFP_comp (inFP_snd A) (inFP_snd A)
    have hfx := inFP_comp hx hf
    have hlu := inFP_leLen hu (inFP_comp hfx (inFP_polyPad A c1 d1))
    have hlv := inFP_leLen hv (inFP_comp hfx (inFP_polyPad A c2 d2))
    have hVz := inFP_comp (inFP_pair hfx (inFP_pair hu hv)) hV
    have himp : InP A (fun z => if (evalPrim .snd (evalPrim .snd z)).length ≤
        polyBound c2 d2 (f (evalPrim .fst z)).length then
        V (pairWord (f (evalPrim .fst z)) (pairWord (evalPrim .fst (evalPrim .snd z))
          (evalPrim .snd (evalPrim .snd z)))) else true) := by
      refine inFP_of_eq (inFP_if hlv hVz (inFP_const A [true])) fun z => ?_
      by_cases h1 : (evalPrim .snd (evalPrim .snd z)).length ≤ polyBound c2 d2 (f (evalPrim .fst z)).length
      · simp [boolToWord, h1]
      · simp [boolToWord, h1]
    exact inP_of_eq (inP_and hlu himp) (fun z => by simp [V'])
  refine ⟨V', C1, D1, C2, D2, hV', fun x => ?_⟩
  rw [hred x, hiff (f x)]
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, le_trans hu (le_trans (polyBound_mono_n (hfl x)) (polyBound_comp_le c1 d1 cf df x.length)),
      fun v _ => ?_⟩
    simp only [V', evalPrim, unpairWord_pairWord, hu, decide_true, Bool.true_and]
    split_ifs with hv; exact hall v hv; rfl
  · rintro ⟨u, _, hall⟩
    have h0 := hall [] (Nat.zero_le _)
    simp only [V', evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨u, h0.1, fun v hv => ?_⟩
    have hv' := hall v (le_trans hv (le_trans (polyBound_mono_n (hfl x)) (polyBound_comp_le c2 d2 cf df x.length)))
    simp only [V', evalPrim, unpairWord_pairWord, h0.1, decide_true, Bool.true_and, hv, ↓reduceIte] at hv'
    exact hv'

/-- Padding equivalence: `E^A ⊆ Σ_2^{P,A}` if and only if `EXP^A ⊆ Σ_2^{P,A}`. -/
theorem inE_subset_inSigma2_iff_inEXP_subset_inSigma2 (A : Oracle) :
    (∀ L, InE A L → InSigma2 A L) ↔ (∀ L, InEXP A L → InSigma2 A L) := by
  constructor
  · intro hE L hL
    rcases hL with ⟨p, c, d, hp⟩
    let Lpad : Word → Bool := fun z =>
      if polyBound c d (evalPrim .fst z).length ≤ (evalPrim .snd z).length then L (evalPrim .fst z) else false
    have hChkP : InP A (fun z => decide (polyBound c d (evalPrim .fst z).length ≤ (evalPrim .snd z).length)) :=
      inP_of_eq (inFP_leLen (inFP_comp (inFP_fst A) (inFP_polyPad A c d)) (inFP_snd A)) (fun _ => by simp)
    rcases hChkP with ⟨pChk, cc, dc, hpChk⟩
    have hPadE : InE A Lpad := by
      let cE := cc + dc + 4
      refine ⟨.ifNonEmpty pChk (.seq (.prim .fst) p) (.const []), cE, fun z => ?_⟩
      have hxle : (evalPrim .fst z).length ≤ z.length := by
        cases hu : unpairWord z with
        | none => simp [evalPrim, hu]
        | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
      have hsle : (evalPrim .snd z).length ≤ z.length := by
        cases hu : unpairWord z with
        | none => simp [evalPrim, hu]
        | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
      have hpolyExp : polyBound cc dc z.length ≤ 2 ^ ((cc + dc + 2) * (z.length + 2)) := by
        have h1 : cc + 1 ≤ 2 ^ (cc + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : (z.length + 2) ^ dc ≤ (2 ^ (z.length + 2)) ^ dc :=
          Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) dc
        rw [← Nat.pow_mul] at h2
        have h3 : (cc + 1) * (z.length + 2) ^ dc ≤ 2 ^ (cc + 1) * 2 ^ ((z.length + 2) * dc) :=
          Nat.mul_le_mul h1 h2
        rw [← Nat.pow_add] at h3
        refine le_trans h3 (Nat.pow_le_pow_right (by omega) ?_)
        nlinarith
      set S := z.length + 2 + 2 ^ z.length
      have hS_le : S ≤ 2 ^ (z.length + 2) := by
        have h1 : z.length + 2 ≤ 2 ^ (z.length + 1) := by
          have := Nat.lt_two_pow_self (n := z.length + 1); omega
        have h2 : 2 ^ z.length ≤ 2 ^ (z.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hsp : 2 ^ (z.length + 2) = 2 ^ (z.length + 1) + 2 ^ (z.length + 1) := by
          rw [Nat.pow_succ]; omega
        unfold S; omega
      have hTot : polyBound cc dc z.length + S ≤ 2 ^ ((cE + 1) * (z.length + 2)) := by
        have ha0 : (cc + dc + 2) * (z.length + 2) + 1 ≤ (cE + 1) * (z.length + 2) := by
          unfold cE; nlinarith
        have hb0 : z.length + 2 + 1 ≤ (cE + 1) * (z.length + 2) := by unfold cE; nlinarith
        have hpa : 2 ^ ((cc + dc + 2) * (z.length + 2)) ≤ 2 ^ ((cE + 1) * (z.length + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpb : 2 ^ (z.length + 2) ≤ 2 ^ ((cE + 1) * (z.length + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hsp : 2 ^ ((cE + 1) * (z.length + 2)) =
            2 ^ ((cE + 1) * (z.length + 2) - 1) + 2 ^ ((cE + 1) * (z.length + 2) - 1) := by
          conv_lhs => rw [show (cE + 1) * (z.length + 2) = ((cE + 1) * (z.length + 2) - 1) + 1 by omega]
          rw [Nat.pow_succ]; omega
        omega
      apply runProg_fst_mono (fuel₁ := polyBound cc dc z.length + S) _ hTot
      obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := S) (hpChk z)
      rw [runProg, h1]
      have hr1le : r1 ≤ polyBound cc dc z.length + S := by
        have := (runProg_invariants A (polyBound cc dc z.length + S) pChk z).1
        rw [h1] at this; exact this
      simp only [hr1le, ↓reduceDIte]
      by_cases hcond : polyBound c d (evalPrim .fst z).length ≤ (evalPrim .snd z).length
      · simp only [Lpad, hcond, decide_true, boolToWord, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
        have hcostF : primCost .fst z ≤ z.length + 2 := by unfold primCost; omega
        have hpowF : 2 ^ polyBound c d (evalPrim .fst z).length ≤ 2 ^ z.length :=
          Nat.pow_le_pow_right (by omega) (le_trans hcond hsle)
        apply runProg_fst_mono (fuel₁ := primCost .fst z + 2 ^ polyBound c d (evalPrim .fst z).length) _
          (by unfold S at hrem1; omega)
        rw [runProg]
        have hf : runProg A (.prim .fst) z (primCost .fst z + 2 ^ polyBound c d (evalPrim .fst z).length) =
            (some (evalPrim .fst z), 2 ^ polyBound c d (evalPrim .fst z).length, []) := by
          rw [runProg]
          have hle : primCost .fst z ≤ primCost .fst z + 2 ^ polyBound c d (evalPrim .fst z).length :=
            Nat.le_add_right _ _
          simp [hle]
        rw [hf]
        have hrf : 2 ^ polyBound c d (evalPrim .fst z).length ≤
            primCost .fst z + 2 ^ polyBound c d (evalPrim .fst z).length := Nat.le_add_left _ _
        simp only [hrf, ↓reduceDIte]
        exact hp (evalPrim .fst z)
      · simp only [Lpad, hcond, decide_false, boolToWord, ↓reduceIte]
        rw [runProg]
        have h1r : 1 ≤ r1 := by
          have := Nat.one_le_pow z.length 2 (by omega)
          unfold S at hrem1; omega
        simp [h1r]
    exact inSigma2_closed_under_polyRed (inFP_pair (inFP_id A) (inFP_polyPad A c d))
      (fun x => by simp [Lpad, evalPrim]) (hE Lpad hPadE)
  · intro hEXP L hL; exact hEXP L (inE_subset_inEXP hL)

/-! ## Section 4: Reductions, Padding & Relativized Berman–Hartmanis Cantor–Bernstein -/

/-- Relativized polynomial-time many-one reduction `L₁ ≤_m^{P,A} L₂`. -/
def PolyManyOneRed (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, InFP A f ∧ ∀ x, L₁ x = L₂ (f x)

/-- Strict length-increasing property `|x| < |f(x)|`. -/
def IsLengthIncreasing (f : Word → Word) : Prop :=
  ∀ x : Word, x.length < (f x).length

/-- Injectivity (one-to-one property) of a word function. -/
def IsOneOne (f : Word → Word) : Prop :=
  Function.Injective f

/-- Relativized `P^A`-invertibility: an `InFPOpt A` partial inverse recovering the unique preimage. -/
def IsPInvertible (A : Oracle) (f : Word → Word) : Prop :=
  ∃ g : Word → Option Word, InFPOpt A g ∧ (∀ x, g (f x) = some x) ∧ (∀ y x, g y = some x → f x = y)

/-- Relativized `1-1`, length-increasing, `P^A`-invertible many-one reduction. -/
def Poly1LiInvRed (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, InFP A f ∧ IsOneOne f ∧ IsLengthIncreasing f ∧ IsPInvertible A f ∧
    ∀ x, L₁ x = L₂ (f x)

/-- Relativized polynomial-time isomorphism `L₁ ≅^{P,A} L₂`. -/
def PIsomorphic (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ h hinv : Word → Word, InFP A h ∧ InFP A hinv ∧
    (∀ x, hinv (h x) = x) ∧ (∀ y, h (hinv y) = y) ∧ ∀ x, L₁ x = L₂ (h x)

/-- `NP^A`-completeness under polynomial-time many-one reductions. -/
def IsNPComplete (A : Oracle) (L : Word → Bool) : Prop :=
  InNP A L ∧ ∀ M, InNP A M → PolyManyOneRed A M L

/-- `Σ_2^{P,A}`-completeness under polynomial-time many-one reductions. -/
def IsSigma2Complete (A : Oracle) (L : Word → Bool) : Prop :=
  InSigma2 A L ∧ ∀ M, InSigma2 A M → PolyManyOneRed A M L

/-- Relativized Berman–Hartmanis paddability: a `P^A`-computable, `P^A`-invertible, length-increasing
padding function `pad(pairWord x y)` preserving membership in `L`. -/
def IsPaddable (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ pad dec : Word → Word, InFP A pad ∧ InFP A dec ∧
    (∀ x y, dec (pad (pairWord x y)) = pairWord x y) ∧
    (∀ x y, x.length + y.length < (pad (pairWord x y)).length) ∧
    (∀ x y, L (pad (pairWord x y)) = L x)

/-- Reflexivity of `PIsomorphic A`. -/
theorem pIsomorphic_refl (A : Oracle) (L : Word → Bool) : PIsomorphic A L L :=
  ⟨id, id, inFP_id A, inFP_id A, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Symmetry of `PIsomorphic A`. -/
theorem pIsomorphic_symm {A : Oracle} {L₁ L₂ : Word → Bool} (h : PIsomorphic A L₁ L₂) :
    PIsomorphic A L₂ L₁ := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  exact ⟨g, f, hg, hf, hfg, hgf, fun y => by rw [hred (g y), hfg y]⟩

/-- Transitivity of `PIsomorphic A`. -/
theorem pIsomorphic_trans {A : Oracle} {L₁ L₂ L₃ : Word → Bool}
    (h1 : PIsomorphic A L₁ L₂) (h2 : PIsomorphic A L₂ L₃) : PIsomorphic A L₁ L₃ := by
  rcases h1 with ⟨f1, g1, hf1, hg1, hgf1, hfg1, hr1⟩
  rcases h2 with ⟨f2, g2, hf2, hg2, hgf2, hfg2, hr2⟩
  exact ⟨fun x => f2 (f1 x), fun z => g1 (g2 z), inFP_comp hf1 hf2, inFP_comp hg2 hg1,
    fun x => by dsimp only; rw [hgf2, hgf1], fun z => by dsimp only; rw [hfg1, hfg2],
    fun x => by dsimp only; rw [hr1, hr2]⟩

/-- **Relativized Berman–Hartmanis Cantor–Bernstein Isomorphism Theorem:**
Any two languages inter-reducible via `1-1`, strictly length-increasing, `P^A`-invertible
polynomial-time reductions are `P^A`-isomorphic via bounded alternating-chain parity unwinding. -/
theorem berman_hartmanis_cantor_bernstein_iso {A : Oracle} {L₁ L₂ : Word → Bool}
    (h12 : Poly1LiInvRed A L₁ L₂) (h21 : Poly1LiInvRed A L₂ L₁) : PIsomorphic A L₁ L₂ := by
  rcases h12 with ⟨f, hf, _, hliF, ⟨finv, hfinv, hfinv_l, hfinv_s⟩, hredF⟩
  rcases h21 with ⟨g, hg, _, hliG, ⟨ginv, hginv, hginv_l, hginv_s⟩, hredG⟩
  -- Unwinding step on `st = pairWord flag cur`:
  -- `flag = []` (side 1): apply `ginv`; `flag = [true]` (side 2): apply `finv`; else stopped.
  let stepBody : Word → Word := fun st =>
    let fl := evalPrim .fst st; let cur := evalPrim .snd st
    if fl == [] then
      match ginv cur with | some prev => pairWord [true] prev | none => pairWord [false, false] []
    else if fl == [true] then
      match finv cur with | some prev => pairWord [] prev | none => pairWord [false, true] []
    else st
  let stepFn : Word → Word := fun z => stepBody (evalPrim .snd z)
  have hStepFP : InFP A stepFn := by
    have hst := inFP_snd A
    have hfl := inFP_comp hst (inFP_fst A); have hcur := inFP_comp hst (inFP_snd A)
    have hG := inFP_comp hcur hginv; have hF := inFP_comp hcur hfinv
    have hbr1 : InFP A (fun z => match ginv (evalPrim .snd (evalPrim .snd z)) with
        | some prev => pairWord [true] prev | none => pairWord [false, false] []) := by
      refine inFP_of_eq (inFP_if hG (inFP_pair (inFP_const A [true]) (inFP_comp hG (inFP_tail A)))
        (inFP_const A (pairWord [false, false] []))) fun z => ?_
      cases ginv (evalPrim .snd (evalPrim .snd z)) <;> simp [encodeOptWord]
    have hbr2 : InFP A (fun z => match finv (evalPrim .snd (evalPrim .snd z)) with
        | some prev => pairWord [] prev | none => pairWord [false, true] []) := by
      refine inFP_of_eq (inFP_if hF (inFP_pair (inFP_const A []) (inFP_comp hF (inFP_tail A)))
        (inFP_const A (pairWord [false, true] []))) fun z => ?_
      cases finv (evalPrim .snd (evalPrim .snd z)) <;> simp [encodeOptWord]
    refine inFP_of_eq (inFP_if (inFP_eq hfl (inFP_const A [])) hbr1
      (inFP_if (inFP_eq hfl (inFP_const A [true])) hbr2 hst)) fun z => ?_
    dsimp only [stepFn, stepBody]
    by_cases h1 : evalPrim .fst (evalPrim .snd z) = []
    · simp [boolToWord, h1]
    · by_cases h2 : evalPrim .fst (evalPrim .snd z) = [true]
      · simp [boolToWord, h2]
      · simp [boolToWord, h1, h2]
  -- Stopped states are fixed points of `iterCountdown stepFn`.
  have hStopFix : ∀ (m : Nat) (fl : Word), fl ≠ [] → fl ≠ [true] →
      iterCountdown stepFn (List.replicate m true) (pairWord fl []) = pairWord fl [] := by
    intro m fl h1 h2; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, iterCountdown]
      have hst : stepFn (pairWord (true :: List.replicate m true) (pairWord fl [])) = pairWord fl [] := by
        simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord,
          beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]
      rw [hst]; exact ih
  -- Strict length decrease guarantees stabilization in `cur.length + 1` steps:
  have hStab : ∀ (n : Nat) (side : Bool) (cur : Word) (m₁ m₂ : Nat),
      cur.length ≤ n → cur.length < m₁ → cur.length < m₂ →
      iterCountdown stepFn (List.replicate m₁ true) (pairWord (if side then [true] else []) cur) =
      iterCountdown stepFn (List.replicate m₂ true) (pairWord (if side then [true] else []) cur) := by
    intro n; induction n with
    | zero =>
      intro side cur m₁ m₂ hlen hm1 hm2
      have hnil : cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      obtain ⟨k1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
      obtain ⟨k2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      cases side with
      | false =>
        have hgn : ginv [] = none := by
          cases hg0 : ginv [] with | none => rfl | some y => have := hliG y; rw [hginv_s [] y hg0] at this; simp at this
        have hstep : ∀ k, stepFn (pairWord (true :: List.replicate k true) (pairWord [] [])) =
            pairWord [false, false] [] := fun k => by
          simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord, beq_self_eq_true, ↓reduceIte, hgn]
        simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ, iterCountdown, hstep]
        rw [hStopFix k1 [false, false] (by decide) (by decide), hStopFix k2 [false, false] (by decide) (by decide)]
      | true =>
        have hfn : finv [] = none := by
          cases hf0 : finv [] with | none => rfl | some x => have := hliF x; rw [hfinv_s [] x hf0] at this; simp at this
        have hstep : ∀ k, stepFn (pairWord (true :: List.replicate k true) (pairWord [true] [])) =
            pairWord [false, true] [] := fun k => by
          simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord,
            show ([true] == []) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hfn]
        simp only [↓reduceIte, List.replicate_succ, iterCountdown, hstep]
        rw [hStopFix k1 [false, true] (by decide) (by decide), hStopFix k2 [false, true] (by decide) (by decide)]
    | succ n ih =>
      intro side cur m₁ m₂ hlen hm1 hm2
      obtain ⟨k1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
      obtain ⟨k2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      cases side with
      | false =>
        have hstep : ∀ k, stepFn (pairWord (true :: List.replicate k true) (pairWord [] cur)) =
            match ginv cur with | some prev => pairWord [true] prev | none => pairWord [false, false] [] := fun k => by
          simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord, beq_self_eq_true, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ, iterCountdown, hstep]
        cases hgy : ginv cur with
        | none =>
          rw [hStopFix k1 [false, false] (by decide) (by decide), hStopFix k2 [false, false] (by decide) (by decide)]
        | some y =>
          have hylt : y.length < cur.length := by have := hliG y; rw [hginv_s cur y hgy] at this; exact this
          exact ih true y k1 k2 (by omega) (by omega) (by omega)
      | true =>
        have hstep : ∀ k, stepFn (pairWord (true :: List.replicate k true) (pairWord [true] cur)) =
            match finv cur with | some prev => pairWord [] prev | none => pairWord [false, true] [] := fun k => by
          simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord,
            show ([true] == []) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        simp only [↓reduceIte, List.replicate_succ, iterCountdown, hstep]
        cases hfx : finv cur with
        | none =>
          rw [hStopFix k1 [false, true] (by decide) (by decide), hStopFix k2 [false, true] (by decide) (by decide)]
        | some x =>
          have hxlt : x.length < cur.length := by have := hliF x; rw [hfinv_s cur x hfx] at this; exact this
          exact ih false x k1 k2 (by omega) (by omega) (by omega)
  -- State-length bound along unwinding: every intermediate state has length `≤ 2 * 2 + cur.length + 1`.
  have hStateBd : ∀ (m : Nat) (fl cur : Word) (B : Nat), fl.length ≤ 2 → cur.length ≤ B →
      IterStateBound stepFn (B + 6) (List.replicate m true) (pairWord fl cur) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; trivial
    | succ m ih =>
      intro fl cur B hfl hcur
      refine ⟨by rw [pairWord_length]; omega, ?_⟩
      simp only [stepFn, stepBody, evalPrim, unpairWord_pairWord]
      split_ifs with h1 h2
      · cases hgy : ginv cur with
        | none => exact ih [false, false] [] B (by simp) (by simp)
        | some y =>
          have hylt : y.length < cur.length := by have := hliG y; rw [hginv_s cur y hgy] at this; exact this
          exact ih [true] y B (by simp) (by omega)
      · cases hfx : finv cur with
        | none => exact ih [false, true] [] B (by simp) (by simp)
        | some x =>
          have hxlt : x.length < cur.length := by have := hliF x; rw [hfinv_s cur x hfx] at this; exact this
          exact ih [] x B (by simp) (by omega)
      · exact ih fl cur B hfl hcur
  let inR1 : Word → Bool := fun x =>
    evalPrim .fst (iterCountdown stepFn (List.replicate (x.length + 1) true) (pairWord [] x)) == [false, false]
  let inS2 : Word → Bool := fun y =>
    evalPrim .fst (iterCountdown stepFn (List.replicate (y.length + 1) true) (pairWord [true] y)) == [false, false]
  have hInR1P : InP A inR1 := by
    have hcnt : InFP A (fun x => List.replicate (x.length + 1) true) :=
      inFP_of_eq (inFP_comp (inFP_unaryOfLen A) (inFP_consBit A true)) (fun x => by simp [List.replicate_succ])
    have hiter := inFP_iterCountdown (cb := 6) (db := 1) hcnt (inFP_pair (inFP_const A []) (inFP_id A)) hStepFP
      (fun x => by
        have h := hStateBd (x.length + 1) [] x x.length (by simp) (le_refl _)
        have hbd : x.length + 6 ≤ polyBound 6 1 x.length := by unfold polyBound; simp; omega
        generalize List.replicate (x.length + 1) true = cnt at h ⊢
        generalize pairWord [] x = st at h ⊢
        induction cnt generalizing st with
        | nil => trivial
        | cons _ tl ih => exact ⟨le_trans h.1 hbd, ih (stepFn (pairWord (true :: tl) st)) h.2⟩)
    exact inFP_eq (inFP_comp hiter (inFP_fst A)) (inFP_const A [false, false])
  have hInS2P : InP A inS2 := by
    have hcnt : InFP A (fun y => List.replicate (y.length + 1) true) :=
      inFP_of_eq (inFP_comp (inFP_unaryOfLen A) (inFP_consBit A true)) (fun y => by simp [List.replicate_succ])
    have hiter := inFP_iterCountdown (cb := 6) (db := 1) hcnt (inFP_pair (inFP_const A [true]) (inFP_id A)) hStepFP
      (fun y => by
        have h := hStateBd (y.length + 1) [true] y y.length (by simp) (le_refl _)
        have hbd : y.length + 6 ≤ polyBound 6 1 y.length := by unfold polyBound; simp; omega
        generalize List.replicate (y.length + 1) true = cnt at h ⊢
        generalize pairWord [true] y = st at h ⊢
        induction cnt generalizing st with
        | nil => trivial
        | cons _ tl ih => exact ⟨le_trans h.1 hbd, ih (stepFn (pairWord (true :: tl) st)) h.2⟩)
    exact inFP_eq (inFP_comp hiter (inFP_fst A)) (inFP_const A [false, false])
  -- 1-step shift identities:
  have hShiftF : ∀ x, inS2 (f x) = inR1 x := by
    intro x
    have h1 : iterCountdown stepFn (List.replicate ((f x).length + 1) true) (pairWord [true] (f x)) =
        iterCountdown stepFn (List.replicate (f x).length true) (pairWord [] x) := by
      simp only [List.replicate_succ, iterCountdown, stepFn, stepBody, evalPrim, unpairWord_pairWord,
        show ([true] == []) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hfinv_l]
    have h2 := hStab x.length false x (f x).length (x.length + 1) (le_refl _) (hliF x) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    simp only [inS2, inR1, h1, h2]
  have hShiftG : ∀ y, inR1 (g y) = inS2 y := by
    intro y
    have h1 : iterCountdown stepFn (List.replicate ((g y).length + 1) true) (pairWord [] (g y)) =
        iterCountdown stepFn (List.replicate (g y).length true) (pairWord [true] y) := by
      simp only [List.replicate_succ, iterCountdown, stepFn, stepBody, evalPrim, unpairWord_pairWord,
        beq_self_eq_true, ↓reduceIte, hginv_l]
    have h2 := hStab y.length true y (g y).length (y.length + 1) (le_refl _) (hliG y) (by omega)
    simp only [↓reduceIte] at h2
    simp only [inR1, inS2, h1, h2]
  have hNotR1 : ∀ x, inR1 x = false → ∃ y, ginv x = some y ∧ g y = x := by
    intro x hx
    cases hgy : ginv x with
    | some y => exact ⟨y, rfl, hginv_s x y hgy⟩
    | none =>
      exfalso
      have h1 : iterCountdown stepFn (List.replicate (x.length + 1) true) (pairWord [] x) =
          pairWord [false, false] [] := by
        simp only [List.replicate_succ, iterCountdown, stepFn, stepBody, evalPrim, unpairWord_pairWord,
          beq_self_eq_true, ↓reduceIte, hgy]
        exact hStopFix x.length _ (by decide) (by decide)
      simp only [inR1, h1, evalPrim, unpairWord_pairWord, beq_self_eq_true] at hx; cases hx
  have hYesS2 : ∀ y, inS2 y = true → ∃ x, finv y = some x ∧ f x = y := by
    intro y hy
    cases hfx : finv y with
    | some x => exact ⟨x, rfl, hfinv_s y x hfx⟩
    | none =>
      exfalso
      have h1 : iterCountdown stepFn (List.replicate (y.length + 1) true) (pairWord [true] y) =
          pairWord [false, true] [] := by
        simp only [List.replicate_succ, iterCountdown, stepFn, stepBody, evalPrim, unpairWord_pairWord,
          show ([true] == []) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hfx]
        exact hStopFix y.length _ (by decide) (by decide)
      simp only [inS2, h1, evalPrim, unpairWord_pairWord] at hy; simp at hy
  let h : Word → Word := fun x => if inR1 x then f x else (ginv x).getD []
  let hinv : Word → Word := fun y => if inS2 y then (finv y).getD [] else g y
  refine ⟨h, hinv, ?_, ?_, ?_, ?_, ?_⟩
  · refine inFP_of_eq (inFP_if hInR1P hf (inFP_comp hginv (inFP_tail A))) fun x => ?_
    dsimp only [h]
    cases hr : inR1 x with
    | true => simp [boolToWord]
    | false => cases ginv x <;> simp [boolToWord, encodeOptWord]
  · refine inFP_of_eq (inFP_if hInS2P (inFP_comp hfinv (inFP_tail A)) hg) fun y => ?_
    dsimp only [hinv]
    cases hs : inS2 y with
    | false => simp [boolToWord]
    | true => cases finv y <;> simp [boolToWord, encodeOptWord]
  · intro x
    cases hr : inR1 x with
    | true => simp [h, hinv, hr, hShiftF, hfinv_l]
    | false =>
      obtain ⟨y, hgy, hg⟩ := hNotR1 x hr
      have hs : inS2 y = false := by rw [← hShiftG y, hg, hr]
      simp [h, hinv, hr, hgy, hs, hg]
  · intro y
    cases hs : inS2 y with
    | true =>
      obtain ⟨x, hfx, hf'⟩ := hYesS2 y hs
      have hr : inR1 x = true := by rw [← hShiftF x, hf', hs]
      simp [h, hinv, hs, hfx, hr, hf']
    | false => simp [h, hinv, hs, hShiftG, hginv_l]
  · intro x
    cases hr : inR1 x with
    | true => simp [h, hr, hredF]
    | false =>
      obtain ⟨y, hgy, hg⟩ := hNotR1 x hr
      simp only [h, hr, Bool.false_eq_true, ↓reduceIte, hgy, Option.getD_some]
      rw [← hg, hredG y]

/-- Any paddable target upgrades any `PolyManyOneRed A` into a `Poly1LiInvRed A`. -/
theorem poly1LiInvRed_of_paddable {A : Oracle} {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRed A L₁ L₂) (hpad : IsPaddable A L₂) : Poly1LiInvRed A L₁ L₂ := by
  rcases hred with ⟨f, hf, hrf⟩
  rcases hpad with ⟨pad, dec, hpadFP, hdecFP, hdec_pad, hli, hpres⟩
  let f' : Word → Word := fun x => pad (pairWord (f x) x)
  let g : Word → Option Word := fun z =>
    let x := evalPrim .snd (dec z)
    if f' x == z then some x else none
  refine ⟨f', inFP_comp (inFP_pair hf (inFP_id A)) hpadFP, ?_, ?_, ⟨g, ?_, ?_, ?_⟩, ?_⟩
  · intro x₁ x₂ heq
    have := congrArg (fun w => evalPrim .snd (dec w)) heq
    simpa [f', hdec_pad, evalPrim] using this
  · intro x; have := hli (f x) x; simp only [f']; omega
  · have hx := inFP_comp hdecFP (inFP_snd A)
    have hf'x := inFP_comp hx (inFP_comp (inFP_pair hf (inFP_id A)) hpadFP)
    refine inFP_of_eq (inFP_if (inFP_eq hf'x (inFP_id A)) (inFP_comp hx (inFP_consBit A true)) (inFP_const A []))
      fun z => ?_
    dsimp only [g]
    by_cases h1 : f' (evalPrim .snd (dec z)) = z
    · simp [f', boolToWord, encodeOptWord, h1]
    · simp [f', boolToWord, encodeOptWord, h1]
  · intro x; simp [g, f', hdec_pad, evalPrim]
  · intro y x hgx
    dsimp only [g] at hgx
    by_cases heq : f' (evalPrim .snd (dec y)) = y
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hgx; subst hgx; exact heq
    · simp [heq] at hgx
  · intro x; rw [hrf x]; exact (hpres (f x) x).symm

/-- **Relativized Berman–Hartmanis Padding Isomorphism Theorem:**
Two inter-reducible paddable sets are `P^A`-isomorphic. -/
theorem paddable_interRed_implies_pIsomorphic {A : Oracle} {L₁ L₂ : Word → Bool}
    (h12 : PolyManyOneRed A L₁ L₂) (h21 : PolyManyOneRed A L₂ L₁)
    (hp1 : IsPaddable A L₁) (hp2 : IsPaddable A L₂) : PIsomorphic A L₁ L₂ :=
  berman_hartmanis_cantor_bernstein_iso (poly1LiInvRed_of_paddable h12 hp2) (poly1LiInvRed_of_paddable h21 hp1)

/-! ## Section 5: Disjoint `NP^A` Pairs, `P^A`-Separability & Disjoint-Union Closure -/

/-- A pair `(L₁, L₂)` of disjoint `NP^A` languages. -/
def DisjointNPPair (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  InNP A L₁ ∧ InNP A L₂ ∧ ∀ x, ¬ (L₁ x = true ∧ L₂ x = true)

/-- A deterministic `P^A` separator for `(L₁, L₂)`: accepts `L₁` and rejects `L₂`. -/
def IsPSeparator (A : Oracle) (L₁ L₂ S : Word → Bool) : Prop :=
  InP A S ∧ (∀ x, L₁ x = true → S x = true) ∧ (∀ x, L₂ x = true → S x = false)

/-- `(L₁, L₂)` is `P^A`-separable. -/
def IsPSeparable (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ S, IsPSeparator A L₁ L₂ S

/-- Hypothesis that no `P^A`-inseparable disjoint `NP^A` pairs exist relative to `A`. -/
def NoPInseparableDisjointNPPairs (A : Oracle) : Prop :=
  ∀ L₁ L₂, DisjointNPPair A L₁ L₂ → IsPSeparable A L₁ L₂

/-- If no `P^A`-inseparable disjoint `NP^A` pairs exist, then `NP^A ∩ coNP^A = P^A`. -/
theorem noInsep_implies_np_inter_conp_eq_p {A : Oracle} (hNo : NoPInseparableDisjointNPPairs A)
    {L : Word → Bool} (hNP : InNP A L) (hCoNP : InCoNP A L) : InP A L := by
  obtain ⟨S, hSP, h1, h2⟩ := hNo L (fun x => !L x) ⟨hNP, hCoNP, fun x ⟨ha, hb⟩ => by simp [ha] at hb⟩
  exact inP_of_eq hSP fun x => by cases hx : L x <;> [exact h2 x (by simp [hx]); exact h1 x hx]

/-- Unified unique-witness reconstruction from `NoPInseparableDisjointNPPairs A`: if `V ∈ P^A`
verifies unique witnesses of length `≤ polyBound cw dw |x|`, then witness finding lies in `InFPOpt A`. -/
theorem noInsep_implies_unique_witness_inFPOpt {A : Oracle} (hNo : NoPInseparableDisjointNPPairs A)
    {V : Word → Bool} {cw dw : Nat} (hV : InP A V)
    (huniq : ∀ x w₁ w₂, w₁.length ≤ polyBound cw dw x.length → w₂.length ≤ polyBound cw dw x.length →
      V (pairWord x w₁) = true → V (pairWord x w₂) = true → w₁ = w₂) :
    ∃ find : Word → Option Word, InFPOpt A find ∧
      (∀ x w, w.length ≤ polyBound cw dw x.length → V (pairWord x w) = true → find x = some w) ∧
      (∀ x w, find x = some w → w.length ≤ polyBound cw dw x.length ∧ V (pairWord x w) = true) := by
  -- Helper building a disjoint `NP^A` pair from any `P^A` witness property `Q : Word → Word → Bool` on `(z, w)`:
  let mkNP (Q : Word → Word → Bool) : Word → Bool := fun z =>
    @decide (∃ w, w.length ≤ polyBound cw dw (evalPrim .fst z).length ∧
      V (pairWord (evalPrim .fst z) w) = true ∧ Q z w = true) (Classical.propDecidable _)
  have hmkNP : ∀ (Q : Word → Word → Bool),
      InP A (fun p => Q (evalPrim .fst p) (evalPrim .snd p)) → InNP A (mkNP Q) := by
    intro Q hQ
    let Vq : Word → Bool := fun p =>
      let z := evalPrim .fst p; let w := evalPrim .snd p
      decide (w.length ≤ polyBound cw dw (evalPrim .fst z).length) &&
        (V (pairWord (evalPrim .fst z) w) && Q z w)
    have hVq : InP A Vq := by
      have hz := inFP_fst A; have hw := inFP_snd A; have hx := inFP_comp hz (inFP_fst A)
      have hlen := inFP_leLen hw (inFP_comp hx (inFP_polyPad A cw dw))
      have hVzw := inFP_comp (inFP_pair hx hw) hV
      exact inP_of_eq (inP_and hlen (inP_and hVzw hQ)) (fun p => by simp [Vq])
    refine ⟨Vq, cw, dw, hVq, fun z => ?_⟩
    have hxle : (evalPrim .fst z).length ≤ z.length := by
      cases hu : unpairWord z with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    simp only [mkNP, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hv, hq⟩
      refine ⟨w, le_trans hw (polyBound_mono_n hxle), ?_⟩
      have hf : evalPrim .fst (pairWord z w) = z := by simp [evalPrim]
      have hs : evalPrim .snd (pairWord z w) = w := by simp [evalPrim]
      dsimp only [Vq]; rw [hf, hs]; simp [hw, hv, hq]
    · rintro ⟨w, _, hvq⟩
      simp only [Vq, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hvq
      exact ⟨w, hvq.1, hvq.2.1, hvq.2.2⟩
  -- Pair 1: length threshold `(x, idx)` with `|w| > |idx|` vs `|w| ≤ |idx|`.
  let Qlen1 : Word → Word → Bool := fun z w => !(decide (w.length ≤ (evalPrim .snd z).length))
  let Qlen0 : Word → Word → Bool := fun z w => decide (w.length ≤ (evalPrim .snd z).length)
  have hQlen0 : InP A (fun p => Qlen0 (evalPrim .fst p) (evalPrim .snd p)) :=
    inP_of_eq (inFP_leLen (inFP_snd A) (inFP_comp (inFP_fst A) (inFP_snd A))) (fun _ => rfl)
  obtain ⟨Slen, hSlenP, hSlen1, hSlen0⟩ := hNo (mkNP Qlen1) (mkNP Qlen0)
    ⟨hmkNP Qlen1 (inP_compl hQlen0), hmkNP Qlen0 hQlen0, fun z ⟨h1, h0⟩ => by
      simp only [mkNP, Qlen1, Qlen0, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1 h0
      rcases h1 with ⟨w1, hw1, hv1, hq1⟩; rcases h0 with ⟨w0, hw0, hv0, hq0⟩
      rw [huniq _ w1 w0 hw1 hw0 hv1 hv0] at hq1; exact hq1 hq0⟩
  -- Pair 2: bit value `(x, idx)` with `w.getD |idx| false = true` vs `false`.
  let Qbit1 : Word → Word → Bool := fun z w => w.getD (evalPrim .snd z).length false
  let Qbit0 : Word → Word → Bool := fun z w => !(w.getD (evalPrim .snd z).length false)
  have hQbit1 : InP A (fun p => Qbit1 (evalPrim .fst p) (evalPrim .snd p)) :=
    inFP_of_eq (inFP_comp (inFP_pair (inFP_snd A) (inFP_comp (inFP_fst A) (inFP_snd A))) (inFP_getBitPair A))
      (fun p => by simp [Qbit1, evalPrim])
  obtain ⟨Sbit, hSbitP, hSbit1, hSbit0⟩ := hNo (mkNP Qbit1) (mkNP Qbit0)
    ⟨hmkNP Qbit1 hQbit1, hmkNP Qbit0 (inP_compl hQbit1), fun z ⟨h1, h0⟩ => by
      simp only [mkNP, Qbit1, Qbit0, decide_eq_true_eq, Bool.not_eq_true'] at h1 h0
      rcases h1 with ⟨w1, hw1, hv1, hq1⟩; rcases h0 with ⟨w0, hw0, hv0, hq0⟩
      rw [huniq _ w1 w0 hw1 hw0 hv1 hv0] at hq1; rw [hq1] at hq0; cases hq0⟩
  -- Single descending loop from `i = B - 1` down to `0` builds `cand` bit-by-bit!
  let stepRec : Word → Word := fun z =>
    let rest := (evalPrim .fst z).tail
    let st := evalPrim .snd z
    let x := evalPrim .fst st; let acc := evalPrim .snd st
    let acc' := if Slen (pairWord x rest) then (Sbit (pairWord x rest)) :: acc else acc
    pairWord x acc'
  have hStepFP : InFP A stepRec := by
    have hrest := inFP_comp (inFP_fst A) (inFP_tail A)
    have hx := inFP_comp (inFP_snd A) (inFP_fst A); have hacc := inFP_comp (inFP_snd A) (inFP_snd A)
    have hxr := inFP_pair hx hrest
    have hacc' := inFP_if (inFP_comp hxr hSlenP)
      (inFP_if (inFP_comp hxr hSbitP) (inFP_comp hacc (inFP_consBit A true)) (inFP_comp hacc (inFP_consBit A false)))
      hacc
    refine inFP_of_eq (inFP_pair hx hacc') fun z => ?_
    simp only [stepRec]
    cases Slen (pairWord (evalPrim .fst (evalPrim .snd z)) (evalPrim .fst z).tail) with
    | false => simp [boolToWord]
    | true =>
      cases Sbit (pairWord (evalPrim .fst (evalPrim .snd z)) (evalPrim .fst z).tail) <;>
        simp [boolToWord]
  -- Reconstructed candidate word `cand x`:
  let cand : Word → Word := fun x =>
    evalPrim .snd (iterCountdown stepRec (List.replicate (polyBound cw dw x.length) true) (pairWord x []))
  have hCandFP : InFP A cand := by
    have hiter := inFP_iterCountdown (cb := cw + 4) (db := max dw 1)
      (inFP_polyPad A cw dw) (inFP_pair (inFP_id A) (inFP_const A [])) hStepFP (fun x => by
        have hbd : ∀ m (acc : Word), m + acc.length ≤ polyBound cw dw x.length →
            IterStateBound stepRec (polyBound (cw + 4) (max dw 1) x.length)
              (List.replicate m true) (pairWord x acc) := by
          intro m; induction m with
          | zero => intro _ _; trivial
          | succ m ih =>
            intro acc hm
            have hle : (pairWord x acc).length ≤ polyBound (cw + 4) (max dw 1) x.length := by
              rw [pairWord_length]
              have h1 : polyBound cw dw x.length ≤ polyBound cw (max dw 1) x.length :=
                polyBound_mono_cd (le_refl _) (le_max_left _ _)
              have h2 : x.length + 1 ≤ polyBound 0 (max dw 1) x.length :=
                le_trans (add_one_le_polyBound_succ 0 0 x.length) (polyBound_mono_cd (le_refl _) (le_max_right _ _))
              have hpos : 1 ≤ (x.length + 2) ^ max dw 1 := Nat.one_le_pow _ _ (by omega)
              unfold polyBound at hm h1 h2 ⊢; nlinarith
            refine ⟨hle, ?_⟩
            simp only [stepRec, evalPrim, unpairWord_pairWord, List.tail_cons]
            split_ifs
            · exact ih _ (by simp; omega)
            · exact ih _ (by omega)
        exact hbd _ [] (by simp))
    exact inFP_comp hiter (inFP_snd A)
  -- Correctness of `cand x` whenever a valid witness `w` exists:
  have hCandEq : ∀ x w, w.length ≤ polyBound cw dw x.length → V (pairWord x w) = true → cand x = w := by
    intro x w hw hv
    have hgen : ∀ m, m ≤ polyBound cw dw x.length →
        iterCountdown stepRec (List.replicate m true) (pairWord x (w.drop m)) = pairWord x w := by
      intro m; induction m with
      | zero => intro _; simp [iterCountdown]
      | succ m ih =>
        intro hm
        simp only [List.replicate_succ, iterCountdown, stepRec, evalPrim, unpairWord_pairWord, List.tail_cons]
        by_cases hmlt : m < w.length
        · have hsl : Slen (pairWord x (List.replicate m true)) = true :=
            hSlen1 _ (@decide_eq_true _ (Classical.propDecidable _)
              ⟨w, by simpa [evalPrim] using hw, by simpa [evalPrim] using hv, by simp [Qlen1, evalPrim]; omega⟩)
          have hsb : Sbit (pairWord x (List.replicate m true)) = w.getD m false := by
            cases hbit : w.getD m false with
            | true => exact hSbit1 _ (@decide_eq_true _ (Classical.propDecidable _)
                ⟨w, by simpa [evalPrim] using hw, by simpa [evalPrim] using hv, by
                  simpa [Qbit1, evalPrim] using hbit⟩)
            | false => exact hSbit0 _ (@decide_eq_true _ (Classical.propDecidable _)
                ⟨w, by simpa [evalPrim] using hw, by simpa [evalPrim] using hv, by
                  simpa [Qbit0, evalPrim] using hbit⟩)
          have hcons : w.getD m false :: w.drop (m + 1) = w.drop m := by
            have hget : w.getD m false = w[m] := by simp [List.getD, hmlt]
            rw [hget]; exact (List.cons_getElem_drop_succ (h := hmlt))
          simp only [hsl, hsb, ↓reduceIte, hcons]; exact ih (by omega)
        · have hsl : Slen (pairWord x (List.replicate m true)) = false :=
            hSlen0 _ (@decide_eq_true _ (Classical.propDecidable _)
              ⟨w, by simpa [evalPrim] using hw, by simpa [evalPrim] using hv, by simp [Qlen0, evalPrim]; omega⟩)
          have hdrop : w.drop (m + 1) = w.drop m := by
            rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
          simp only [hsl, Bool.false_eq_true, ↓reduceIte, hdrop]; exact ih (by omega)
    have h0 := hgen (polyBound cw dw x.length) (le_refl _)
    rw [List.drop_eq_nil_of_le hw] at h0
    simp only [cand, h0, evalPrim, unpairWord_pairWord]
  let find : Word → Option Word := fun x =>
    if (cand x).length ≤ polyBound cw dw x.length && V (pairWord x (cand x)) then some (cand x) else none
  refine ⟨find, ?_, ?_, ?_⟩
  · have hok : InP A (fun x => decide ((cand x).length ≤ polyBound cw dw x.length) && V (pairWord x (cand x))) :=
      inP_and (inP_of_eq (inFP_leLen hCandFP (inFP_polyPad A cw dw)) (fun _ => by simp))
        (inFP_comp (inFP_pair (inFP_id A) hCandFP) hV)
    refine inFP_of_eq (inFP_if hok (inFP_comp hCandFP (inFP_consBit A true)) (inFP_const A [])) fun x => ?_
    simp only [find]
    by_cases hc : (decide ((cand x).length ≤ polyBound cw dw x.length) && V (pairWord x (cand x))) = true
    · simp [boolToWord, encodeOptWord, hc]
    · simp [boolToWord, encodeOptWord, hc]
  · intro x w hw hv; simp [find, hCandEq x w hw hv, hw, hv]
  · intro x w hfx
    dsimp only [find] at hfx
    by_cases hok : (decide ((cand x).length ≤ polyBound cw dw x.length) && V (pairWord x (cand x))) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hfx; subst hfx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok
    · simp [hok] at hfx

/-- If no `P^A`-inseparable disjoint `NP^A` pairs exist, then `UP^A = P^A`. -/
theorem noInsep_implies_up_eq_p {A : Oracle} (hNo : NoPInseparableDisjointNPPairs A)
    {L : Word → Bool} (hUP : InUP A L) : InP A L := by
  rcases hUP with ⟨V, cw, dw, hV, hiff, huniq⟩
  obtain ⟨find, hfindFP, hfind_some, hfind_sound⟩ := noInsep_implies_unique_witness_inFPOpt hNo hV huniq
  refine inFP_of_eq (inFP_comp hfindFP (inFP_isNonEmpty A)) fun x => ?_
  cases hx : L x with
  | true =>
    obtain ⟨w, hw, hv⟩ := (hiff x).mp hx
    rw [hfind_some x w hw hv]; rfl
  | false =>
    cases hf : find x with
    | none => rfl
    | some w =>
      obtain ⟨hw, hv⟩ := hfind_sound x w hf
      have := (hiff x).mpr ⟨w, hw, hv⟩; rw [hx] at this; cases this

/-- If no `P^A`-inseparable disjoint `NP^A` pairs exist, then every `1-1`, length-increasing
`FP^A` function is `P^A`-invertible. -/
theorem noInsep_implies_oneOne_li_pInvertible {A : Oracle} (hNo : NoPInseparableDisjointNPPairs A)
    {f : Word → Word} (hf : InFP A f) (h11 : IsOneOne f) (hli : IsLengthIncreasing f) :
    IsPInvertible A f := by
  let V : Word → Bool := fun z =>
    let y := evalPrim .fst z; let x := evalPrim .snd z
    decide (x.length ≤ y.length) && (f x == y)
  have hV : InP A V := inP_and (inFP_leLen (inFP_snd A) (inFP_fst A)) (inFP_eq (inFP_comp (inFP_snd A) hf) (inFP_fst A))
  obtain ⟨find, hfindFP, hfind_some, hfind_sound⟩ :=
    noInsep_implies_unique_witness_inFPOpt (cw := 0) (dw := 1) hNo hV (fun y x₁ x₂ _ _ h1 h2 => by
      simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact h11 (h1.2.trans h2.2.symm))
  refine ⟨find, hfindFP, ?_, ?_⟩
  · intro x
    have hle : x.length ≤ polyBound 0 1 (f x).length := by have := hli x; unfold polyBound; simp; omega
    exact hfind_some (f x) x hle (by have := hli x; simp [V, evalPrim]; omega)
  · intro y x hfx
    have := (hfind_sound y x hfx).2
    simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq] at this; exact this.2

/-- **Homer–Selman Theorem 4 (Disjoint-Union Closure of `NP^A`-Complete Sets):**
If `P^A ≠ NP^A` and no `P^A`-inseparable disjoint `NP^A` pairs exist, then for any disjoint
`NP^A` languages `A₁, A₂` with `A₁` `NP^A`-complete, their union `A₁ ∪ A₂` is `NP^A`-complete. -/
theorem noInsep_implies_npComplete_disjoint_union_closed {A : Oracle}
    (hSep : ∃ L, InNP A L ∧ ¬ InP A L) (hNo : NoPInseparableDisjointNPPairs A)
    {A₁ A₂ : Word → Bool} (hDisj : DisjointNPPair A A₁ A₂) (hComp : IsNPComplete A A₁) :
    IsNPComplete A (fun x => A₁ x || A₂ x) := by
  obtain ⟨S, hSP, hS1, hS2⟩ := hNo A₁ A₂ hDisj
  refine ⟨inNP_union hDisj.1 hDisj.2.1, fun M hM => ?_⟩
  -- First show `∃ y₀, A₁ y₀ = false ∧ A₂ y₀ = false` (otherwise `A₁ = S ∈ P^A`, collapsing `NP^A = P^A`!).
  have hy0 : ∃ y₀ : Word, A₁ y₀ = false ∧ A₂ y₀ = false := by
    by_contra hnone; push Not at hnone
    have hA1P : InP A A₁ := inP_of_eq hSP fun x => by
      cases h1 : A₁ x with
      | true => exact hS1 x h1
      | false =>
        have h2 : A₂ x = true := by cases h2' : A₂ x; exact absurd h2' (hnone x h1); rfl
        exact hS2 x h2
    rcases hSep with ⟨L, hLNP, hLnotP⟩
    obtain ⟨f, hf, hrf⟩ := hComp.2 L hLNP
    exact hLnotP (inP_closed_under_polyRed hf hrf hA1P)
  rcases hy0 with ⟨y₀, hy1, hy2⟩
  obtain ⟨f, hf, hrf⟩ := hComp.2 M hM
  let g : Word → Word := fun x => if S (f x) then f x else y₀
  refine ⟨g, inFP_of_eq (inFP_if (inFP_comp hf hSP) hf (inFP_const A y₀))
    (fun x => by cases hs : S (f x) <;> simp [g, boolToWord, hs]), fun x => ?_⟩
  rw [hrf x]; simp only [g]
  cases h1 : A₁ (f x) with
  | true => simp [hS1 _ h1, h1]
  | false =>
    cases h2 : A₂ (f x) with
    | true => simp [hS2 _ h2, hy1, hy2]
    | false => cases S (f x) <;> simp [h1, h2, hy1, hy2]

/-- Tagged disjoint union of two languages `false :: x ↦ A₁ x`, `true :: x ↦ A₂ x`. -/
def taggedDisjointUnion (A₁ A₂ : Word → Bool) : Word → Bool
  | [] => false
  | false :: x => A₁ x
  | true :: x => A₂ x

/-- The tagged disjoint union of two `NP^A` languages preserves `NP^A`-completeness of the first. -/
theorem npComplete_taggedDisjointUnion {A : Oracle} {A₁ A₂ : Word → Bool}
    (h1 : IsNPComplete A A₁) (h2 : InNP A A₂) : IsNPComplete A (taggedDisjointUnion A₁ A₂) := by
  let L₁' : Word → Bool := fun z => match z with | false :: x => A₁ x | _ => false
  let L₂' : Word → Bool := fun z => match z with | true :: x => A₂ x | _ => false
  have hNP1' : InNP A L₁' := by
    have hred : InNP A (fun z => A₁ z.tail) := inNP_closed_under_polyRed (inFP_tail A) (fun _ => rfl) h1.1
    rcases hred with ⟨V, c, d, hV, hiff⟩
    have htag : InP A (fun z => !z.isEmpty && !(z.headD true)) := by
      have hhd : InFP A (fun z => boolToWord (z.headD false)) :=
        inFP_of_eq (inFP_comp (inFP_pair (inFP_id A) (inFP_const A [])) (inFP_getBitPair A))
          (fun z => by cases z <;> simp [evalPrim])
      exact inP_of_eq (inP_and (inFP_isNonEmpty A) (inP_compl hhd))
        (fun z => by cases z with | nil => rfl | cons b tl => cases b <;> rfl)
    refine ⟨fun p => (!((evalPrim .fst p).isEmpty) && !((evalPrim .fst p).headD true)) && V p, c, d,
      inP_and (inFP_comp (inFP_fst A) htag) hV, fun z => ?_⟩
    cases z with
    | nil => simp [L₁', evalPrim]
    | cons b tl =>
      cases b with
      | true => simp [L₁', evalPrim]
      | false =>
        simp only [L₁']
        simpa [evalPrim] using hiff (false :: tl)
  have hNP2' : InNP A L₂' := by
    have hred : InNP A (fun z => A₂ z.tail) := inNP_closed_under_polyRed (inFP_tail A) (fun _ => rfl) h2
    rcases hred with ⟨V, c, d, hV, hiff⟩
    have htag : InP A (fun z => !z.isEmpty && z.headD false) := by
      have hhd : InFP A (fun z => boolToWord (z.headD false)) :=
        inFP_of_eq (inFP_comp (inFP_pair (inFP_id A) (inFP_const A [])) (inFP_getBitPair A))
          (fun z => by cases z <;> simp [evalPrim])
      exact inP_and (inFP_isNonEmpty A) hhd
    refine ⟨fun p => (!((evalPrim .fst p).isEmpty) && (evalPrim .fst p).headD false) && V p, c, d,
      inP_and (inFP_comp (inFP_fst A) htag) hV, fun z => ?_⟩
    cases z with
    | nil => simp [L₂', evalPrim]
    | cons b tl =>
      cases b with
      | false => simp [L₂', evalPrim]
      | true =>
        simp only [L₂']
        simpa [evalPrim] using hiff (true :: tl)
  refine ⟨?_, fun M hM => ?_⟩
  · have hu := inNP_union hNP1' hNP2'
    have heq : ∀ z, taggedDisjointUnion A₁ A₂ z = (L₁' z || L₂' z) := fun z => by
      cases z with | nil => rfl | cons b _ => cases b <;> simp [taggedDisjointUnion, L₁', L₂']
    exact inNP_closed_under_polyRed (inFP_id A) heq hu
  · obtain ⟨f, hf, hrf⟩ := h1.2 M hM
    exact ⟨fun x => false :: f x, inFP_comp hf (inFP_consBit A false), fun x => hrf x⟩

end PNP.HS92


