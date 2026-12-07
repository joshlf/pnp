/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Isomorphisms, Honest Reducibilities, Cantor–Bernstein, and Padding (Mahaney–Young 1985)

This module establishes the concrete clocked polynomial-time computational model, reducibility
hierarchy, Berman–Hartmanis Cantor–Bernstein isomorphism theorem, and invertible-padding collapse
for the formalization of Stephen R. Mahaney and Paul Young, *"Reductions among polynomial
isomorphism types"*, *Theoretical Computer Science* **39**:207–224, 1985
(`doi:10.1016/0304-3975(85)90139-2`).

## Main Components

1. **Binary Words, Self-Delimiting Pairing, Binary Naturals, and Length-Lexicographic Order (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, self-delimiting `unary`/`parseUnary`, injective
     pairing `pairWord`/`unpairWord`/`fstWord`/`sndWord`, canonical LSB-first `natToBits`/`bitsToNat`
     with exact power-of-two predicate `isPow2Bits`, and bijective `lexIndex`/`lexNext`/`lexPrev`.
   - Exact finite word slices `wordsOfLen` and `wordsOfLenLE` with reusable injection/surjection
     counting lemmas (`countP_le_countP_of_inj`, `countP_ge_of_inj_fin`, `countP_le_of_surj_fin`).
2. **Concrete Bit-Charged Clocked Machine (`WordProg`) and Complexity Classes (`Section 2`):**
   - Concrete 7-constructor program syntax `WordProg` with fuel-charged operational semantics
     `evalProg` obeying fuel-shift monotonicity (`evalProg_add_fuel`), determinism (`evalProg_det`),
     and exact output-length accounting (`evalProg_out_length_le`).
   - Concrete complexity classes `InFP`, `InP`, `InUP`, `InNP`, and `InEXP` together with full
     compositional `InFP` combinators (including polynomial-invariant bounded iteration
     `InFP.boundedLoop`) and the concrete class inclusions `InP ⊆ InUP ⊆ InNP ⊆ InEXP`.
3. **Reducibility Hierarchy, `IsPolyIso`, Cantor–Bernstein, and Invertible Padding (`Section 3`):**
   - `PolyManyOneRed` (`≤_m^p`), `EquivM`, `IsOneOnePolyRed` (`≤_{1-1}^p`),
     `IsLengthIncPolyRed` (`≤_{1-li}^p`), `IsHonestPolyRed`, `IsPolyInvertibleRed` (`≤_{1-inv}^p`),
     `IsOneOneLenIncInvRed` (`≤_{1-li-inv}^p`), `IsPolyIso` (`≅_p`), and `IsPaddable`.
   - Equivalence-relation proofs (`isPolyIso_equivalence`, `equivM_equivalence`) and refinement
     `IsPolyIso.to_equivM`.
   - **Berman–Hartmanis Cantor–Bernstein Theorem (`my85_cantor_bernstein_poly_iso`):**
     two `≤_{1-li-inv}^p` reductions between `A` and `B` yield an explicit `P`-isomorphism
     `IsPolyIso A B` via a polynomial-time alternating backward-chain parity bijection.
   - **Invertible-Padding Collapse (`my85_paddable_equivalences`) and Cylinder Theorem
     (`isPaddable_iff_polyIso_cyl`):** every `P`-paddable set `A` upgrades any `B ≤_m^p A` to
     `B ≤_{1-li-inv}^p A`, collapsing all `P`-paddable sets in any `≤_m^p`-degree into a single
     `P`-isomorphism type; `A` is `P`-paddable iff `A ≅_p cyl A`.
-/

set_option autoImplicit false

namespace PNP.MY85PolyIsoAndHonestRedCore

/-! ## Section 1: Binary Words, Pairing, Binary Naturals, Lex Order, and Word Slices -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Leading-bit truthiness convention for Boolean results encoded as words. -/
def isTrueHead : Word → Bool
  | true :: _ => true
  | _ => false

/-- `isTrueHead` on a single-bit word `[b]` equals `b`. -/
@[simp] theorem isTrueHead_singleton (b : Bool) : isTrueHead [b] = b := by
  cases b <;> rfl

/-- `isTrueHead` on `true :: w` is `true`. -/
@[simp] theorem isTrueHead_cons_true (w : Word) : isTrueHead (true :: w) = true := rfl

/-- `isTrueHead` on `false :: w` is `false`. -/
@[simp] theorem isTrueHead_cons_false (w : Word) : isTrueHead (false :: w) = false := rfl

/-- `isTrueHead` on `[]` is `false`. -/
@[simp] theorem isTrueHead_nil : isTrueHead [] = false := rfl

/-- Self-delimiting unary prefix `1^n 0` of length `n + 1`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading `unary n` prefix, returning `some (n, rest)` or `none` if malformed. -/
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

/-- `parseUnary` recovers `(n, [])` from `unary n`. -/
@[simp] theorem parseUnary_unary (n : Nat) : parseUnary (unary n) = some (n, []) := by
  simpa using parseUnary_append n []

/-- Soundness of `parseUnary`: returning `some (n, rest)` forces `xs = unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting injective pairing of binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Length of `pairWord x y` is `2 * x.length + 1 + y.length`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp only [pairWord, List.length_append, unary_length]
  omega

/-- Decode a binary word into a pair `(x, y)` using `parseUnary`. -/
def unpairWord (w : Word) : Word × Word :=
  match parseUnary w with
  | none => ([], w)
  | some (n, rest) => (rest.take n, rest.drop n)

/-- First projection of `unpairWord`. -/
def fstWord (w : Word) : Word := (unpairWord w).1

/-- Second projection of `unpairWord`. -/
def sndWord (w : Word) : Word := (unpairWord w).2

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  simp

/-- `fstWord` recovers `x` from `pairWord x y`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord` recovers `y` from `pairWord x y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg unpairWord h
  simpa using h1

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord unpairWord
  cases hp : parseUnary w with
  | none => simp
  | some p =>
      rcases p with ⟨n, rest⟩
      have hs := parseUnary_sound hp
      have hrl : rest.length ≤ w.length := by
        rw [hs, List.length_append, unary_length]
        omega
      simp only [List.length_take]
      omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord unpairWord
  cases hp : parseUnary w with
  | none => simp
  | some p =>
      rcases p with ⟨n, rest⟩
      have hs := parseUnary_sound hp
      have hrl : rest.length ≤ w.length := by
        rw [hs, List.length_append, unary_length]
        omega
      simp only [List.length_drop]
      omega

/-- Canonical least-significant-bit-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Value of a least-significant-bit-first binary word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` inverts `natToBits`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          unfold natToBits
          simp only [bitsToNat]
          rw [ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm <;> simp [hm] <;> omega

/-- Every binary word `w` encodes a natural number strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Length of `natToBits n` is at most `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          unfold natToBits
          simp only [List.length_cons]
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
          have hle := ih ((m + 1) / 2) hlt
          omega

/-- Length of `natToBits n` is at most `k` whenever `n < 2 ^ k`. -/
theorem natToBits_length_le_of_lt {n k : Nat} (h : n < 2 ^ k) : (natToBits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by simp at h; omega
      subst this; simp [natToBits]
  | succ k ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          unfold natToBits
          simp only [List.length_cons]
          have hdiv : (m + 1) / 2 < 2 ^ k := by
            rw [Nat.pow_succ] at h
            omega
          exact Nat.succ_le_succ (ih hdiv)

/-- Exact binary encoding of powers of two: `natToBits (2 ^ k) = 0^k 1`. -/
theorem natToBits_two_pow (k : Nat) : natToBits (2 ^ k) = List.replicate k false ++ [true] := by
  induction k with
  | zero =>
      change natToBits 1 = [true]
      unfold natToBits
      simp [natToBits]
  | succ k ih =>
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hm' : 2 ^ (k + 1) = m + 1 := hm
      rw [hm']
      unfold natToBits
      rw [← hm', Nat.pow_succ]
      have hmod : (2 ^ k * 2) % 2 = 0 := Nat.mul_mod_left (2 ^ k) 2
      have hdiv : (2 ^ k * 2) / 2 = 2 ^ k := Nat.mul_div_cancel (2 ^ k) (by decide)
      simp [hmod, hdiv, ih, List.replicate_succ]

/-- Executable check that a canonical LSB-first bit-word represents a power of two (`0^k 1`). -/
def isPow2Bits (w : Word) : Bool :=
  !w.isEmpty && w.dropLast.all (fun b => !b) && (w.getLast? == some true)

/-- Helper: `isPow2Bits w = true` iff `w = List.replicate k false ++ [true]` for some `k`. -/
theorem isPow2Bits_iff (w : Word) :
    isPow2Bits w = true ↔ ∃ k : Nat, w = List.replicate k false ++ [true] := by
  constructor
  · intro h
    simp only [isPow2Bits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hne, hall⟩, hlast⟩
    have hsplit : w = w.dropLast ++ [true] := by
      have hgl : w.getLast hne = true := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [hgl]
    have hrep : w.dropLast = List.replicate w.dropLast.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun b hb => ?_⟩
      simpa using hall b hb
    refine ⟨w.dropLast.length, ?_⟩
    conv_lhs => rw [hsplit, hrep]
  · rintro ⟨k, rfl⟩
    simp [isPow2Bits, List.dropLast_append_of_ne_nil]

/-- `isPow2Bits (natToBits n) = true` iff `n = 2 ^ k` for some `k`. -/
theorem isPow2Bits_natToBits_iff (n : Nat) :
    isPow2Bits (natToBits n) = true ↔ ∃ k : Nat, n = 2 ^ k := by
  rw [isPow2Bits_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 := congrArg bitsToNat hk
    rw [bitsToNat_natToBits] at h1
    rw [h1]
    clear h1 hk
    induction k with
    | zero => decide
    | succ k ih =>
        simp [List.replicate_succ, bitsToNat, ih, Nat.pow_succ]
        omega
  · rintro ⟨k, rfl⟩
    exact ⟨k, natToBits_two_pow k⟩

/-- Fixed-width LSB-first binary increment returning `(nextWord, overflow)`. -/
def incBitsFixed : Word → Word × Bool
  | [] => ([], true)
  | false :: bs => (true :: bs, false)
  | true :: bs =>
      let p := incBitsFixed bs
      (false :: p.1, p.2)

/-- Fixed-width LSB-first binary decrement returning `(prevWord, underflow)`. -/
def decBitsFixed : Word → Word × Bool
  | [] => ([], true)
  | true :: bs => (false :: bs, false)
  | false :: bs =>
      let p := decBitsFixed bs
      (true :: p.1, p.2)

/-- Length-preserving property of `incBitsFixed`. -/
theorem incBitsFixed_length (w : Word) : (incBitsFixed w).1.length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incBitsFixed, ih]

/-- Length-preserving property of `decBitsFixed`. -/
theorem decBitsFixed_length (w : Word) : (decBitsFixed w).1.length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decBitsFixed, ih]

/-- Arithmetic specification of `incBitsFixed`. -/
theorem incBitsFixed_spec (w : Word) :
    bitsToNat (incBitsFixed w).1 + (if (incBitsFixed w).2 then 2 ^ w.length else 0) =
      bitsToNat w + 1 ∧ ((incBitsFixed w).2 = true → (incBitsFixed w).1 = List.replicate w.length false) := by
  induction w with
  | nil => simp [incBitsFixed, bitsToNat]
  | cons b bs ih =>
      cases b with
      | false =>
          simp [incBitsFixed, bitsToNat]
          omega
      | true =>
          rcases ih with ⟨hsum, hzero⟩
          simp only [incBitsFixed, bitsToNat, List.length_cons, Nat.pow_succ, List.replicate_succ,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hov : (incBitsFixed bs).2 = true
          · simp only [hov, ↓reduceIte] at hsum hzero ⊢
            exact ⟨by omega, fun _ => congrArg (List.cons false) (hzero trivial)⟩
          · have hovF : (incBitsFixed bs).2 = false := Bool.eq_false_iff.mpr hov
            simp only [hovF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum ⊢
            exact ⟨by omega, fun h => False.elim h⟩

/-- Arithmetic specification of `decBitsFixed`. -/
theorem decBitsFixed_spec (w : Word) :
    (if (decBitsFixed w).2 then bitsToNat w = 0 ∧ (decBitsFixed w).1 = List.replicate w.length true
     else bitsToNat (decBitsFixed w).1 + 1 = bitsToNat w) := by
  induction w with
  | nil => simp [decBitsFixed, bitsToNat]
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [decBitsFixed, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          omega
      | false =>
          simp only [decBitsFixed, bitsToNat, List.length_cons, List.replicate_succ,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hun : (decBitsFixed bs).2 = true
          · simp only [hun, ↓reduceIte] at ih ⊢
            exact ⟨by omega, congrArg (List.cons true) ih.2⟩
          · have hunF : (decBitsFixed bs).2 = false := Bool.eq_false_iff.mpr hun
            simp only [hunF, Bool.false_eq_true, ↓reduceIte] at ih ⊢
            omega

/-- Standard bijective length-lexicographic index of a binary word (`[] ↦ 0`). -/
def lexIndex (w : Word) : Nat := (2 ^ w.length - 1) + bitsToNat w

/-- `bitsToNat` of `List.replicate n false` is `0`. -/
@[simp] theorem bitsToNat_replicate_false (n : Nat) : bitsToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNat, ih]

/-- `bitsToNat` of `List.replicate n true` is `2 ^ n - 1`. -/
@[simp] theorem bitsToNat_replicate_true (n : Nat) :
    bitsToNat (List.replicate n true) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, bitsToNat, ↓reduceIte, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- Exact `lexIndex` of the all-`true` word of length `n`: `2 ^ (n + 1) - 2`. -/
theorem lexIndex_replicate_true (n : Nat) :
    lexIndex (List.replicate n true) = 2 ^ (n + 1) - 2 := by
  simp only [lexIndex, List.length_replicate, bitsToNat_replicate_true, Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Length-lexicographic successor on binary words. -/
def lexNext (w : Word) : Word :=
  let p := incBitsFixed w
  if p.2 then List.replicate (w.length + 1) false else p.1

/-- Length-lexicographic predecessor on binary words (`[] ↦ []`). -/
def lexPrev (w : Word) : Word :=
  match w with
  | [] => []
  | _ :: _ =>
      let p := decBitsFixed w
      if p.2 then List.replicate (w.length - 1) true else p.1

/-- `lexNext` increases `lexIndex` by exactly `1`. -/
theorem lexIndex_lexNext (w : Word) : lexIndex (lexNext w) = lexIndex w + 1 := by
  unfold lexNext lexIndex
  have hspec := incBitsFixed_spec w
  have hlen := incBitsFixed_length w
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  cases hov : (incBitsFixed w).2 with
  | false =>
      simp only [hov, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hspec ⊢
      rw [hlen, hspec.1]
      omega
  | true =>
      simp only [hov, ↓reduceIte, List.length_replicate, bitsToNat_replicate_false,
        Nat.add_zero] at hspec ⊢
      have hzero : bitsToNat (incBitsFixed w).1 = 0 := by
        rw [hspec.2 trivial, bitsToNat_replicate_false]
      rw [Nat.pow_succ]
      omega

/-- `lexPrev` decreases `lexIndex` by `1` on every nonempty word. -/
theorem lexIndex_lexPrev_of_ne_nil {w : Word} (h : w ≠ []) :
    lexIndex (lexPrev w) + 1 = lexIndex w := by
  cases w with
  | nil => exact absurd rfl h
  | cons b bs =>
      unfold lexPrev lexIndex
      have hspec := decBitsFixed_spec (b :: bs)
      have hlen := decBitsFixed_length (b :: bs)
      have hpos : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
      cases hun : (decBitsFixed (b :: bs)).2 with
      | false =>
          simp only [hun, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
          rw [hlen]
          omega
      | true =>
          simp only [hun, ↓reduceIte, List.length_cons, Nat.add_sub_cancel,
            List.length_replicate, bitsToNat_replicate_true, Nat.pow_succ] at hspec ⊢
          rw [hspec.1]
          omega

/-- Length bounds for `lexNext`: `w.length ≤ (lexNext w).length ≤ w.length + 1`. -/
theorem lexNext_length_bounds (w : Word) :
    w.length ≤ (lexNext w).length ∧ (lexNext w).length ≤ w.length + 1 := by
  unfold lexNext
  dsimp only
  split
  · simp
  · rw [incBitsFixed_length]; omega

/-- Length bound for `lexPrev`: `(lexPrev w).length ≤ w.length`. -/
theorem lexPrev_length_le (w : Word) : (lexPrev w).length ≤ w.length := by
  cases w with
  | nil => simp [lexPrev]
  | cons b bs =>
      unfold lexPrev
      dsimp only
      split
      · simp
      · rw [decBitsFixed_length]

/-- `lexIndex` is injective on binary words. -/
theorem lexIndex_injective {w₁ w₂ : Word} (h : lexIndex w₁ = lexIndex w₂) : w₁ = w₂ := by
  have hlt₁ := bitsToNat_lt_two_pow w₁
  have hlt₂ := bitsToNat_lt_two_pow w₂
  have hpos₁ : 1 ≤ 2 ^ w₁.length := Nat.one_le_two_pow
  have hpos₂ : 1 ≤ 2 ^ w₂.length := Nat.one_le_two_pow
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length :=
        Nat.pow_le_pow_right (by decide) hlt
      simp only [lexIndex] at h
      rw [Nat.pow_succ] at hpow
      omega
    · have hpow : 2 ^ (w₂.length + 1) ≤ 2 ^ w₁.length :=
        Nat.pow_le_pow_right (by decide) hgt
      simp only [lexIndex] at h
      rw [Nat.pow_succ] at hpow
      omega
  have hval : bitsToNat w₁ = bitsToNat w₂ := by
    simp only [lexIndex, hlen] at h
    omega
  clear h hlt₁ hlt₂ hpos₁ hpos₂
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
      cases w₂ with
      | nil => simp at hlen
      | cons b₂ t₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [bitsToNat] at hval
          have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
          subst hb
          have ht : bitsToNat t₁ = bitsToNat t₂ := by cases b₁ <;> simp at hval <;> omega
          exact congrArg (List.cons b₁) (ih hlen ht)

/-- `lexPrev` is a left inverse to `lexNext`. -/
@[simp] theorem lexPrev_lexNext (w : Word) : lexPrev (lexNext w) = w := by
  have hne : lexNext w ≠ [] := by
    intro h0
    have h1 := lexIndex_lexNext w
    rw [h0] at h1
    simp [lexIndex, bitsToNat] at h1
  apply lexIndex_injective
  have h1 := lexIndex_lexPrev_of_ne_nil hne
  have h2 := lexIndex_lexNext w
  omega

/-- Exhaustive duplicate-free list of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Exhaustive duplicate-free list of all binary words of length at most `n`. -/
def wordsOfLenLE : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsOfLenLE n ++ wordsOfLen (n + 1)

/-- Number of words in `wordsOfLen n` is `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Membership in `wordsOfLen n` characterizes exact length `n`. -/
@[simp] theorem mem_wordsOfLen_iff (n : Nat) (w : Word) :
    w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b bs =>
            have hbs : bs ∈ wordsOfLen n := (ih bs).mpr (by simpa using hlen)
            cases b
            · exact Or.inl ⟨bs, hbs, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl⟩

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      rw [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      simp

/-- Membership in `wordsOfLenLE n` characterizes length `≤ n`. -/
@[simp] theorem mem_wordsOfLenLE_iff (n : Nat) (w : Word) :
    w ∈ wordsOfLenLE n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [wordsOfLenLE]
  | succ n ih =>
      simp only [wordsOfLenLE, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- `wordsOfLenLE n` has no duplicate entries. -/
theorem wordsOfLenLE_nodup (n : Nat) : (wordsOfLenLE n).Nodup := by
  induction n with
  | zero => exact wordsOfLen_nodup 0
  | succ n ih =>
      rw [wordsOfLenLE, List.nodup_append]
      refine ⟨ih, wordsOfLen_nodup (n + 1), ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := (mem_wordsOfLenLE_iff n x).mp hx
      have h2 := (mem_wordsOfLen_iff (n + 1) x).mp hy
      omega

/-- Census count over `wordsOfLenLE m` equals cardinality of the filtered `Finset`. -/
theorem countP_wordsOfLenLE_eq_card (A : Lang) (m : Nat) :
    (wordsOfLenLE m).countP A = ((wordsOfLenLE m).filter A).toFinset.card := by
  rw [List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup ((wordsOfLenLE_nodup m).filter A)).symm

/-- Injection counting lemma: if `f` maps `A^{≤ m}` injectively into `B^{≤ M}`, then
`(wordsOfLenLE m).countP A ≤ (wordsOfLenLE M).countP B`. -/
theorem countP_le_countP_of_inj {A B : Lang} {f : Word → Word} {m M : Nat}
    (hmap : ∀ x, x.length ≤ m → A x = true → (f x).length ≤ M ∧ B (f x) = true)
    (hinj : ∀ x₁ x₂, x₁.length ≤ m → x₂.length ≤ m → A x₁ = true → A x₂ = true →
      f x₁ = f x₂ → x₁ = x₂) :
    (wordsOfLenLE m).countP A ≤ (wordsOfLenLE M).countP B := by
  rw [countP_wordsOfLenLE_eq_card, countP_wordsOfLenLE_eq_card]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    have hx' : x.length ≤ m ∧ A x = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using
      hmap x hx'.1 hx'.2
  · intro x₁ hx₁ x₂ hx₂ hf
    have hx₁' : x₁.length ≤ m ∧ A x₁ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx₁
    have hx₂' : x₂.length ≤ m ∧ A x₂ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx₂
    exact hinj x₁ x₂ hx₁'.1 hx₂'.1 hx₁'.2 hx₂'.2 hf

/-- Lower-bound counting lemma from an injection `g : Fin k → Word` into `A^{≤ m}`. -/
theorem countP_ge_of_inj_fin {A : Lang} {k m : Nat} (g : Fin k → Word)
    (hmap : ∀ i : Fin k, (g i).length ≤ m ∧ A (g i) = true)
    (hinj : Function.Injective g) :
    k ≤ (wordsOfLenLE m).countP A := by
  rw [countP_wordsOfLenLE_eq_card]
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ ((wordsOfLenLE m).filter A).toFinset.card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro i _
          simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hmap i
        · intro i _ j _ hij
          exact hinj hij

/-- Upper-bound counting lemma when every element of `A^{≤ m}` lies in the range of `g : Fin k → Word`. -/
theorem countP_le_of_surj_fin {A : Lang} {k m : Nat} (g : Fin k → Word)
    (hsurj : ∀ w : Word, w.length ≤ m → A w = true → ∃ i : Fin k, g i = w) :
    (wordsOfLenLE m).countP A ≤ k := by
  rw [countP_wordsOfLenLE_eq_card]
  have hsub : ((wordsOfLenLE m).filter A).toFinset ⊆ Finset.univ.image g := by
    intro w hw
    have hw' : w.length ≤ m ∧ A w = true := by
      simpa only [List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hw
    obtain ⟨i, rfl⟩ := hsurj w hw'.1 hw'.2
    exact Finset.mem_image_of_mem g (Finset.mem_univ i)
  calc
    ((wordsOfLenLE m).filter A).toFinset.card ≤ (Finset.univ.image g).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-! ## Section 2: Concrete Bit-Charged Clocked Machine (`WordProg`) and Complexity Classes -/

/-- Unary bit-word primitive operations of `WordProg`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | fstW
  | sndW
  | lenBits
  | isAllTrue
  | isPow2Bits
  | lexNextW
  | lexPrevW
  | parseUnaryRest
  | parseUnaryCount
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
  | .lenBits, v => natToBits v.length
  | .isAllTrue, v => [v.all id]
  | .isPow2Bits, v => [isPow2Bits v]
  | .lexNextW, v => lexNext v
  | .lexPrevW, v => lexPrev v
  | .parseUnaryRest, v =>
      match parseUnary v with
      | none => []
      | some (_, r) => true :: r
  | .parseUnaryCount, v =>
      match parseUnary v with
      | none => []
      | some (n, _) => List.replicate n true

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
  | lenBits => have := natToBits_length_le v.length; simp [evalUnaryOp]; omega
  | isAllTrue => simp [evalUnaryOp]
  | isPow2Bits => simp [evalUnaryOp]
  | lexNextW => exact (lexNext_length_bounds v).2
  | lexPrevW => have := lexPrev_length_le v; simp [evalUnaryOp]; omega
  | parseUnaryRest =>
      simp only [evalUnaryOp]
      cases hp : parseUnary v with
      | none => simp
      | some p =>
          rcases p with ⟨n, r⟩
          have hs := parseUnary_sound hp
          rw [hs]
          simp only [List.length_cons, List.length_append, unary_length]
          omega
  | parseUnaryCount =>
      simp only [evalUnaryOp]
      cases hp : parseUnary v with
      | none => simp
      | some p =>
          rcases p with ⟨n, r⟩
          have hs := parseUnary_sound hp
          rw [hs]
          simp only [List.length_replicate, List.length_append, unary_length]
          omega

/-- Binary bit-word primitive operations of `WordProg`. -/
inductive BinOp : Type where
  | eqWord
  | appendW
  | pairW
  | repTrueMul
  | lenLe
  | lenLt
  | takeLen
  | dropLen
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .repTrueMul, v₁, v₂ => List.replicate (v₁.length * v₂.length) true
  | .lenLe, v₁, v₂ => [decide (v₁.length ≤ v₂.length)]
  | .lenLt, v₁, v₂ => [decide (v₁.length < v₂.length)]
  | .takeLen, v₁, v₂ => v₁.take v₂.length
  | .dropLen, v₁, v₂ => v₁.drop v₂.length

/-- Explicit bit-level step cost of binary primitives. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length + 1
  | .appendW, v₁, v₂ => v₁.length + v₂.length + 1
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length + 1
  | .repTrueMul, v₁, v₂ => v₁.length * v₂.length + 1
  | .lenLe, v₁, v₂ => v₁.length + v₂.length + 1
  | .lenLt, v₁, v₂ => v₁.length + v₂.length + 1
  | .takeLen, v₁, v₂ => v₁.length + v₂.length + 1
  | .dropLen, v₁, v₂ => v₁.length + v₂.length + 1

/-- Output length of any binary primitive is bounded by its step cost. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ := by
  cases op <;> simp [evalBinOp, binOpCost] <;> omega

/-- Concrete syntactic clocked word-machine program over binary strings. -/
inductive WordProg : Type where
  | id
  | const (w : Word)
  | unary (op : UnaryOp) (p : WordProg)
  | bin (op : BinOp) (p q : WordProg)
  | comp (p q : WordProg)
  | ite (c t e : WordProg)
  | loop (bound init step : WordProg)
  deriving DecidableEq, Repr

mutual
/-- Fuel-charged operational semantics of `WordProg`, returning `some (output, remainingFuel)`
when halting within the allotted fuel budget, or `none` on timeout. -/
def evalProg : Nat → WordProg → Word → Option (Word × Nat)
  | 0, _, _ => none
  | fuel + 1, .id, x => some (x, fuel)
  | fuel + 1, .const w, _ =>
      if w.length ≤ fuel then some (w, fuel - w.length) else none
  | fuel + 1, .unary op p, x =>
      match evalProg fuel p x with
      | none => none
      | some (v, rem) =>
          let cost := v.length + 1
          if cost ≤ rem then some (evalUnaryOp op v, rem - cost) else none
  | fuel + 1, .bin op p q, x =>
      match evalProg fuel p x with
      | none => none
      | some (v₁, rem₁) =>
          match evalProg (min rem₁ fuel) q x with
          | none => none
          | some (v₂, rem₂) =>
              let cost := binOpCost op v₁ v₂
              if cost ≤ rem₂ then some (evalBinOp op v₁ v₂, rem₂ - cost) else none
  | fuel + 1, .comp p q, x =>
      match evalProg fuel q x with
      | none => none
      | some (v, rem) => evalProg (min rem fuel) p v
  | fuel + 1, .ite c t e, x =>
      match evalProg fuel c x with
      | none => none
      | some (vc, rem) =>
          if isTrueHead vc then evalProg (min rem fuel) t x else evalProg (min rem fuel) e x
  | fuel + 1, .loop bound init step, x =>
      match evalProg fuel bound x with
      | none => none
      | some (vb, rem₁) =>
          match evalProg (min rem₁ fuel) init x with
          | none => none
          | some (acc, rem₂) => evalLoop (min rem₂ fuel) step x vb.length acc
termination_by fuel _ _ => fuel

/-- Fuel-charged bounded loop helper executing `k` iterations of `acc ↦ step (pairWord x acc)`. -/
def evalLoop : Nat → WordProg → Word → Nat → Word → Option (Word × Nat)
  | rem, _, _, 0, acc => some (acc, rem)
  | 0, _, _, _ + 1, _ => none
  | rem + 1, step, x, k + 1, acc =>
      let pairCost := 2 * x.length + acc.length + 1
      if pairCost ≤ rem then
        match evalProg (rem - pairCost) step (pairWord x acc) with
        | none => none
        | some (acc', rem') => evalLoop (min rem' rem) step x k acc'
      else none
termination_by rem _ _ _ _ => rem
end

/-- Remaining fuel never exceeds initial fuel for both `evalProg` and `evalLoop`. -/
theorem evalProg_evalLoop_rem_le :
    (∀ fuel p x v rem, evalProg fuel p x = some (v, rem) → rem ≤ fuel) ∧
    (∀ fuel step x k acc v rem, evalLoop fuel step x k acc = some (v, rem) → rem ≤ fuel) := by
  suffices h : ∀ N : Nat,
      (∀ fuel ≤ N, ∀ p x v rem, evalProg fuel p x = some (v, rem) → rem ≤ fuel) ∧
      (∀ fuel ≤ N, ∀ step x k acc v rem, evalLoop fuel step x k acc = some (v, rem) → rem ≤ fuel) by
    exact ⟨fun fuel => (h fuel).1 fuel (le_refl _), fun fuel => (h fuel).2 fuel (le_refl _)⟩
  intro N
  induction N with
  | zero =>
      refine ⟨fun fuel hf p x v rem hev => ?_, fun fuel hf step x k acc v rem hev => ?_⟩
      · obtain rfl : fuel = 0 := by omega
        simp [evalProg] at hev
      · obtain rfl : fuel = 0 := by omega
        cases k with
        | zero => simp [evalLoop] at hev; omega
        | succ _ => simp [evalLoop] at hev
  | succ N ih =>
      refine ⟨fun fuel hf p x v rem hev => ?_, fun fuel hf step x k acc v rem hev => ?_⟩
      · cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have hfN : f ≤ N := by omega
            cases p with
            | id => simp [evalProg] at hev; omega
            | const w =>
                simp only [evalProg] at hev
                split at hev <;> simp at hev
                omega
            | unary op p =>
                simp only [evalProg] at hev
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res =>
                    rcases res with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    split at hev <;> simp at hev
                    have hr1 := ih.1 f hfN p x v₁ r₁ hp
                    omega
            | bin op p q =>
                simp only [evalProg] at hev
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    cases hq : evalProg (min r₁ f) q x with
                    | none => simp [hq] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨v₂, r₂⟩
                        simp only [hq] at hev
                        split at hev <;> simp at hev
                        have hr2 := ih.1 (min r₁ f) (by omega) q x v₂ r₂ hq
                        omega
            | comp p q =>
                simp only [evalProg] at hev
                cases hq : evalProg f q x with
                | none => simp [hq] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hq] at hev
                    have hr2 := ih.1 (min r₁ f) (by omega) p v₁ v rem hev
                    omega
            | ite c t e =>
                simp only [evalProg] at hev
                cases hc : evalProg f c x with
                | none => simp [hc] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vc, rc⟩
                    simp only [hc] at hev
                    split at hev
                    · have hr2 := ih.1 (min rc f) (by omega) t x v rem hev; omega
                    · have hr2 := ih.1 (min rc f) (by omega) e x v rem hev; omega
            | loop bound init step =>
                simp only [evalProg] at hev
                cases hb : evalProg f bound x with
                | none => simp [hb] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vb, r₁⟩
                    simp only [hb] at hev
                    cases hi : evalProg (min r₁ f) init x with
                    | none => simp [hi] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨acc, r₂⟩
                        simp only [hi] at hev
                        have hr3 := ih.2 (min r₂ f) (by omega) step x vb.length acc v rem hev
                        omega
      · cases k with
        | zero => simp [evalLoop] at hev; omega
        | succ k =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ f =>
                simp only [evalLoop] at hev
                split at hev
                · cases hs : evalProg (f - (2 * x.length + acc.length + 1)) step (pairWord x acc) with
                  | none => simp [hs] at hev
                  | some res =>
                      rcases res with ⟨acc', r'⟩
                      simp only [hs] at hev
                      have hr := ih.2 (min r' f) (by omega) step x k acc' v rem hev
                      omega
                · simp at hev

/-- Remaining fuel never exceeds initial fuel in `evalProg`. -/
theorem evalProg_rem_le {fuel : Nat} {p : WordProg} {x v : Word} {rem : Nat}
    (h : evalProg fuel p x = some (v, rem)) : rem ≤ fuel :=
  evalProg_evalLoop_rem_le.1 fuel p x v rem h

/-- Remaining fuel never exceeds initial fuel in `evalLoop`. -/
theorem evalLoop_rem_le {fuel : Nat} {step : WordProg} {x acc v : Word} {k rem : Nat}
    (h : evalLoop fuel step x k acc = some (v, rem)) : rem ≤ fuel :=
  evalProg_evalLoop_rem_le.2 fuel step x k acc v rem h

/-- Exact fuel-shift monotonicity for `evalProg` and `evalLoop`. -/
theorem evalProg_evalLoop_add_fuel :
    (∀ fuel p x v rem d, evalProg fuel p x = some (v, rem) →
      evalProg (fuel + d) p x = some (v, rem + d)) ∧
    (∀ fuel step x k acc v rem d, evalLoop fuel step x k acc = some (v, rem) →
      evalLoop (fuel + d) step x k acc = some (v, rem + d)) := by
  suffices h : ∀ N : Nat,
      (∀ fuel ≤ N, ∀ p x v rem d, evalProg fuel p x = some (v, rem) →
        evalProg (fuel + d) p x = some (v, rem + d)) ∧
      (∀ fuel ≤ N, ∀ step x k acc v rem d, evalLoop fuel step x k acc = some (v, rem) →
        evalLoop (fuel + d) step x k acc = some (v, rem + d)) by
    exact ⟨fun fuel => (h fuel).1 fuel (le_refl _), fun fuel => (h fuel).2 fuel (le_refl _)⟩
  intro N
  induction N with
  | zero =>
      refine ⟨fun fuel hf p x v rem d hev => ?_, fun fuel hf step x k acc v rem d hev => ?_⟩
      · obtain rfl : fuel = 0 := by omega
        simp [evalProg] at hev
      · obtain rfl : fuel = 0 := by omega
        cases k with
        | zero => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl⟩; simp [evalLoop]
        | succ _ => simp [evalLoop] at hev
  | succ N ih =>
      refine ⟨fun fuel hf p x v rem d hev => ?_, fun fuel hf step x k acc v rem d hev => ?_⟩
      · cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have hfN : f ≤ N := by omega
            rw [show f + 1 + d = (f + d) + 1 by omega]
            cases p with
            | id =>
                simp [evalProg] at hev ⊢
                exact ⟨hev.1, by omega⟩
            | const w =>
                simp only [evalProg] at hev ⊢
                split at hev
                · next hle =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    have hle' : w.length ≤ f + d := by omega
                    simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
                    exact ⟨hev.1, by omega⟩
                · simp at hev
            | unary op p =>
                simp only [evalProg] at hev ⊢
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res =>
                    rcases res with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    rw [ih.1 f hfN p x v₁ r₁ d hp]
                    dsimp only
                    split at hev
                    · next hle =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        have hle' : v₁.length + 1 ≤ r₁ + d := by omega
                        simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
                        exact ⟨hev.1, by omega⟩
                    · simp at hev
            | bin op p q =>
                simp only [evalProg] at hev ⊢
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    have hr1 := evalProg_rem_le hp
                    rw [ih.1 f hfN p x v₁ r₁ d hp]
                    dsimp only
                    rw [Nat.min_eq_left hr1] at hev
                    rw [show min (r₁ + d) (f + d) = r₁ + d by omega]
                    cases hq : evalProg r₁ q x with
                    | none => simp [hq] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨v₂, r₂⟩
                        simp only [hq] at hev
                        rw [ih.1 r₁ (by omega) q x v₂ r₂ d hq]
                        dsimp only
                        split at hev
                        · next hle =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            have hle' : binOpCost op v₁ v₂ ≤ r₂ + d := by omega
                            simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
                            exact ⟨hev.1, by omega⟩
                        · simp at hev
            | comp p q =>
                simp only [evalProg] at hev ⊢
                cases hq : evalProg f q x with
                | none => simp [hq] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hq] at hev
                    have hr1 := evalProg_rem_le hq
                    rw [ih.1 f hfN q x v₁ r₁ d hq]
                    dsimp only
                    rw [Nat.min_eq_left hr1] at hev
                    rw [show min (r₁ + d) (f + d) = r₁ + d by omega]
                    exact ih.1 r₁ (by omega) p v₁ v rem d hev
            | ite c t e =>
                simp only [evalProg] at hev ⊢
                cases hc : evalProg f c x with
                | none => simp [hc] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vc, rc⟩
                    simp only [hc] at hev
                    have hrc := evalProg_rem_le hc
                    rw [ih.1 f hfN c x vc rc d hc]
                    dsimp only
                    rw [Nat.min_eq_left hrc] at hev
                    rw [show min (rc + d) (f + d) = rc + d by omega]
                    split at hev <;> simp only [*, ↓reduceIte]
                    · exact ih.1 rc (by omega) t x v rem d hev
                    · exact ih.1 rc (by omega) e x v rem d hev
            | loop bound init step =>
                simp only [evalProg] at hev ⊢
                cases hb : evalProg f bound x with
                | none => simp [hb] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vb, r₁⟩
                    simp only [hb] at hev
                    have hr1 := evalProg_rem_le hb
                    rw [ih.1 f hfN bound x vb r₁ d hb]
                    dsimp only
                    rw [Nat.min_eq_left hr1] at hev
                    rw [show min (r₁ + d) (f + d) = r₁ + d by omega]
                    cases hi : evalProg r₁ init x with
                    | none => simp [hi] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨acc, r₂⟩
                        simp only [hi] at hev
                        have hr2 := evalProg_rem_le hi
                        rw [ih.1 r₁ (by omega) init x acc r₂ d hi]
                        dsimp only
                        rw [show min r₂ f = r₂ by omega] at hev
                        rw [show min (r₂ + d) (f + d) = r₂ + d by omega]
                        exact ih.2 r₂ (by omega) step x vb.length acc v rem d hev
      · cases k with
        | zero =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev ⊢
            exact ⟨hev.1, by omega⟩
        | succ k =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ f =>
                have hfN : f ≤ N := by omega
                rw [show f + 1 + d = (f + d) + 1 by omega]
                simp only [evalLoop] at hev ⊢
                split at hev
                · next hle =>
                    have hle' : 2 * x.length + acc.length + 1 ≤ f + d := by omega
                    simp only [hle', ↓reduceIte]
                    rw [show f + d - (2 * x.length + acc.length + 1) =
                      (f - (2 * x.length + acc.length + 1)) + d by omega]
                    cases hs : evalProg (f - (2 * x.length + acc.length + 1)) step (pairWord x acc) with
                    | none => simp [hs] at hev
                    | some res =>
                        rcases res with ⟨acc', r'⟩
                        simp only [hs] at hev
                        have hr' := evalProg_rem_le hs
                        rw [ih.1 _ (by omega) step (pairWord x acc) acc' r' d hs]
                        dsimp only
                        rw [show min r' f = r' by omega] at hev
                        rw [show min (r' + d) (f + d) = r' + d by omega]
                        exact ih.2 r' (by omega) step x k acc' v rem d hev
                · simp at hev

/-- Fuel-shift monotonicity for `evalProg`. -/
theorem evalProg_add_fuel {fuel : Nat} {p : WordProg} {x v : Word} {rem : Nat} (d : Nat)
    (h : evalProg fuel p x = some (v, rem)) :
    evalProg (fuel + d) p x = some (v, rem + d) :=
  evalProg_evalLoop_add_fuel.1 fuel p x v rem d h

/-- Fuel monotonicity for `evalProg` (`f₁ ≤ f₂`). -/
theorem evalProg_mono {f₁ f₂ : Nat} {p : WordProg} {x v : Word} {rem : Nat}
    (hle : f₁ ≤ f₂) (h : evalProg f₁ p x = some (v, rem)) :
    ∃ rem', evalProg f₂ p x = some (v, rem') := by
  refine ⟨rem + (f₂ - f₁), ?_⟩
  have h1 := evalProg_add_fuel (f₂ - f₁) h
  rwa [Nat.add_sub_cancel' hle] at h1

/-- Determinism of `evalProg`: any two halting evaluations of `p` on `x` yield the same word. -/
theorem evalProg_det {f₁ f₂ : Nat} {p : WordProg} {x v₁ v₂ : Word} {r₁ r₂ : Nat}
    (h₁ : evalProg f₁ p x = some (v₁, r₁)) (h₂ : evalProg f₂ p x = some (v₂, r₂)) :
    v₁ = v₂ := by
  have ha := evalProg_add_fuel f₂ h₁
  have hb := evalProg_add_fuel f₁ h₂
  rw [Nat.add_comm f₂ f₁] at hb
  rw [ha] at hb
  injection hb with hpair
  exact (Prod.mk.inj hpair).1

/-- Exact output-length accounting for `evalProg` and `evalLoop`: output length never exceeds
input length plus fuel consumed. -/
theorem evalProg_evalLoop_out_length_le :
    (∀ fuel p x v rem, evalProg fuel p x = some (v, rem) → v.length ≤ x.length + (fuel - rem)) ∧
    (∀ fuel step x k acc v rem, evalLoop fuel step x k acc = some (v, rem) →
      v.length ≤ acc.length + (fuel - rem)) := by
  suffices h : ∀ N : Nat,
      (∀ fuel ≤ N, ∀ p x v rem, evalProg fuel p x = some (v, rem) →
        v.length ≤ x.length + (fuel - rem)) ∧
      (∀ fuel ≤ N, ∀ step x k acc v rem, evalLoop fuel step x k acc = some (v, rem) →
        v.length ≤ acc.length + (fuel - rem)) by
    exact ⟨fun fuel => (h fuel).1 fuel (le_refl _), fun fuel => (h fuel).2 fuel (le_refl _)⟩
  intro N
  induction N with
  | zero =>
      refine ⟨fun fuel hf p x v rem hev => ?_, fun fuel hf step x k acc v rem hev => ?_⟩
      · obtain rfl : fuel = 0 := by omega
        simp [evalProg] at hev
      · obtain rfl : fuel = 0 := by omega
        cases k with
        | zero => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl⟩; omega
        | succ _ => simp [evalLoop] at hev
  | succ N ih =>
      refine ⟨fun fuel hf p x v rem hev => ?_, fun fuel hf step x k acc v rem hev => ?_⟩
      · cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have hfN : f ≤ N := by omega
            cases p with
            | id => simp [evalProg] at hev; rcases hev with ⟨rfl, rfl⟩; omega
            | const w =>
                simp only [evalProg] at hev
                split at hev
                · next hle =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl⟩
                    omega
                · simp at hev
            | unary op p =>
                simp only [evalProg] at hev
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res =>
                    rcases res with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    split at hev
                    · next hle =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl⟩
                        have hr1 := evalProg_rem_le hp
                        have hu := evalUnaryOp_length_le op v₁
                        omega
                    · simp at hev
            | bin op p q =>
                simp only [evalProg] at hev
                cases hp : evalProg f p x with
                | none => simp [hp] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hp] at hev
                    have hr1 := evalProg_rem_le hp
                    rw [Nat.min_eq_left hr1] at hev
                    cases hq : evalProg r₁ q x with
                    | none => simp [hq] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨v₂, r₂⟩
                        simp only [hq] at hev
                        split at hev
                        · next hle =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl⟩
                            have hr2 := evalProg_rem_le hq
                            have hb := evalBinOp_length_le op v₁ v₂
                            omega
                        · simp at hev
            | comp p q =>
                simp only [evalProg] at hev
                cases hq : evalProg f q x with
                | none => simp [hq] at hev
                | some res₁ =>
                    rcases res₁ with ⟨v₁, r₁⟩
                    simp only [hq] at hev
                    have hr1 := evalProg_rem_le hq
                    rw [Nat.min_eq_left hr1] at hev
                    have hr2 := evalProg_rem_le hev
                    have h1 := ih.1 f hfN q x v₁ r₁ hq
                    have h2 := ih.1 r₁ (by omega) p v₁ v rem hev
                    omega
            | ite c t e =>
                simp only [evalProg] at hev
                cases hc : evalProg f c x with
                | none => simp [hc] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vc, rc⟩
                    simp only [hc] at hev
                    have hrc := evalProg_rem_le hc
                    rw [Nat.min_eq_left hrc] at hev
                    split at hev
                    · have hr2 := evalProg_rem_le hev
                      have h2 := ih.1 rc (by omega) t x v rem hev
                      omega
                    · have hr2 := evalProg_rem_le hev
                      have h2 := ih.1 rc (by omega) e x v rem hev
                      omega
            | loop bound init step =>
                simp only [evalProg] at hev
                cases hb : evalProg f bound x with
                | none => simp [hb] at hev
                | some res₁ =>
                    rcases res₁ with ⟨vb, r₁⟩
                    simp only [hb] at hev
                    have hr1 := evalProg_rem_le hb
                    rw [Nat.min_eq_left hr1] at hev
                    cases hi : evalProg r₁ init x with
                    | none => simp [hi] at hev
                    | some res₂ =>
                        rcases res₂ with ⟨acc, r₂⟩
                        simp only [hi] at hev
                        have hr2 := evalProg_rem_le hi
                        rw [show min r₂ f = r₂ by omega] at hev
                        have hr3 := evalLoop_rem_le hev
                        have h2 := ih.1 r₁ (by omega) init x acc r₂ hi
                        have h3 := ih.2 r₂ (by omega) step x vb.length acc v rem hev
                        omega
      · cases k with
        | zero => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl⟩; omega
        | succ k =>
            cases fuel with
            | zero => simp [evalLoop] at hev
            | succ f =>
                simp only [evalLoop] at hev
                split at hev
                · next hle =>
                    cases hs : evalProg (f - (2 * x.length + acc.length + 1)) step (pairWord x acc) with
                    | none => simp [hs] at hev
                    | some res =>
                        rcases res with ⟨acc', r'⟩
                        simp only [hs] at hev
                        have hr' := evalProg_rem_le hs
                        rw [show min r' f = r' by omega] at hev
                        have hrf := evalLoop_rem_le hev
                        have h1 := ih.1 _ (by omega) step (pairWord x acc) acc' r' hs
                        have h2 := ih.2 r' (by omega) step x k acc' v rem hev
                        rw [pairWord_length] at h1
                        omega
                · simp at hev

/-- Output-length bound for `evalProg`: output length is at most input length plus steps used. -/
theorem evalProg_out_length_le {fuel : Nat} {p : WordProg} {x v : Word} {rem : Nat}
    (h : evalProg fuel p x = some (v, rem)) : v.length ≤ x.length + (fuel - rem) :=
  evalProg_evalLoop_out_length_le.1 fuel p x v rem h

/-- Standard polynomial clock bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- `polyBound` is monotone in `n`. -/
theorem polyBound_mono {c k m n : Nat} (h : m ≤ n) : polyBound c k m ≤ polyBound c k n :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ h) k)

/-- Sum of two polynomial bounds is dominated by a single polynomial bound. -/
theorem polyBound_add_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n + polyBound c₂ k₂ n ≤ polyBound (c₁ + c₂) (max k₁ k₂) n := by
  unfold polyBound
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left k₁ k₂)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right k₁ k₂)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)

/-- Product of two polynomial bounds is a polynomial bound. -/
theorem polyBound_mul_eq (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n * polyBound c₂ k₂ n = polyBound (c₁ * c₂) (k₁ + k₂) n := by
  unfold polyBound
  rw [Nat.pow_add]
  ring

/-- Polynomial composition bound: `polyBound c₁ k₁ (polyBound c₂ k₂ n)` is polynomially bounded. -/
theorem polyBound_comp_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ (polyBound c₂ k₂ n) ≤
      polyBound (c₁ * (c₂ + 1) ^ k₁) (k₁ * k₂) n := by
  unfold polyBound
  have hbase : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    have hpos : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow k₂ (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁
        ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
          Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = c₁ * ((c₂ + 1) ^ k₁ * ((n + 1) ^ k₂) ^ k₁) := by rw [Nat.mul_pow]
    _ = (c₁ * (c₂ + 1) ^ k₁) * (n + 1) ^ (k₁ * k₂) := by
          rw [← Nat.pow_mul, Nat.mul_comm k₂ k₁, Nat.mul_assoc]

/-- Concrete polynomial-time computable functions `FP` via `WordProg`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : Nat), ∀ x : Word, ∃ rem : Nat,
    evalProg (polyBound c k x.length) p x = some (f x, rem)

/-- Every `FP` function has polynomially bounded output length. -/
theorem InFP.length_bound {f : Word → Word} (hf : InFP f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ polyBound c k x.length := by
  rcases hf with ⟨p, c, k, hp⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  rcases hp x with ⟨rem, hrem⟩
  have hout := evalProg_out_length_le hrem
  have h1 : x.length ≤ polyBound 1 1 x.length := by simp [polyBound]
  have h2 := polyBound_add_le c k 1 1 x.length
  omega

/-- Concrete polynomial-time decidable languages `P` via `WordProg`. -/
def InP (L : Lang) : Prop := InFP (fun x => [L x])

/-- Concrete unambiguous nondeterministic polynomial-time languages `UP`. -/
def InUP (L : Lang) : Prop :=
  ∃ (V : Lang) (c k : Nat), InP V ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c k x.length ∧ V (pairWord x w) = true) ∧
    (∀ x w₁ w₂ : Word,
      w₁.length ≤ polyBound c k x.length → w₂.length ≤ polyBound c k x.length →
      V (pairWord x w₁) = true → V (pairWord x w₂) = true → w₁ = w₂)

/-- Concrete nondeterministic polynomial-time languages `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (c k : Nat), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c k x.length ∧ V (pairWord x w) = true

/-- Concrete deterministic exponential-time languages `EXP` (`2^{poly(n)}` fuel). -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : Nat), ∀ x : Word, ∃ rem : Nat,
    evalProg (2 ^ polyBound c k x.length) p x = some ([L x], rem)

/-- Extensional congruence for `InFP`. -/
theorem InFP.congr {f g : Word → Word} (hf : InFP f) (h : ∀ x, f x = g x) : InFP g := by
  rcases hf with ⟨p, c, k, hp⟩
  exact ⟨p, c, k, fun x => h x ▸ hp x⟩

/-- Extensional congruence for `InP`. -/
theorem InP.congr {A B : Lang} (hA : InP A) (h : ∀ x, A x = B x) : InP B :=
  InFP.congr hA fun x => by rw [h x]

/-- Identity function is in `InFP`. -/
theorem InFP.id : InFP (fun x : Word => x) :=
  ⟨.id, 1, 0, fun x => ⟨0, by simp [polyBound, evalProg]⟩⟩

/-- Every constant word function is in `InFP`. -/
theorem InFP.const (w : Word) : InFP (fun _ : Word => w) :=
  ⟨.const w, w.length + 1, 0, fun _ => ⟨0, by simp [polyBound, evalProg]⟩⟩

/-- Closure of `InFP` under any unary primitive `op`. -/
theorem InFP.unary (op : UnaryOp) {f : Word → Word} (hf : InFP f) :
    InFP (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨p, c, k, hp⟩
  refine ⟨.unary op p, 2 * c + 2, max k 1, fun x => ?_⟩
  rcases hp x with ⟨rem, hrem⟩
  have hout := evalProg_out_length_le hrem
  have hle1 : polyBound c k x.length ≤ polyBound c (max k 1) x.length :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left k 1))
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    calc
      x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ max k 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right k 1)
  have hfuel : polyBound c k x.length + ((f x).length + 1) + 1 ≤
      polyBound (2 * c + 2) (max k 1) x.length := by
    have hrem_le : polyBound c k x.length - rem ≤ polyBound c k x.length := Nat.sub_le _ _
    simp only [polyBound] at hle1 hout hrem_le ⊢
    nlinarith
  have hstep := evalProg_add_fuel ((f x).length + 1) hrem
  have hev : evalProg (polyBound c k x.length + ((f x).length + 1) + 1) (.unary op p) x =
      some (evalUnaryOp op (f x), rem) := by
    simp [evalProg, hstep]
  exact evalProg_mono hfuel hev

/-- Closure of `InFP` under any binary primitive `op`. -/
theorem InFP.bin (op : BinOp) {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨p, c₁, k₁, hp⟩
  rcases hg with ⟨q, c₂, k₂, hq⟩
  let K := max k₁ k₂
  let M := max K 1
  let B₁ := c₁ + 1
  let B₂ := c₂ + 1
  refine ⟨.bin op p q, c₁ + c₂ + 2 * B₁ + B₂ + B₁ * B₂ + 3, 2 * M, fun x => ?_⟩
  rcases hp x with ⟨r₁, hr₁⟩
  rcases hq x with ⟨r₂, hr₂⟩
  have ho₁ := evalProg_out_length_le hr₁
  have ho₂ := evalProg_out_length_le hr₂
  have hp₁ : polyBound c₁ k₁ x.length ≤ polyBound c₁ M x.length :=
    Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hp₂ : polyBound c₂ k₂ x.length ≤ polyBound c₂ M x.length :=
    Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hxM : x.length + 1 ≤ (x.length + 1) ^ M := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
  have hf_le : (f x).length ≤ B₁ * (x.length + 1) ^ M := by
    have hsub := Nat.sub_le (polyBound c₁ k₁ x.length) r₁
    simp only [polyBound] at hp₁ ho₁ hsub; dsimp only [B₁]; nlinarith
  have hg_le : (g x).length ≤ B₂ * (x.length + 1) ^ M := by
    have hsub := Nat.sub_le (polyBound c₂ k₂ x.length) r₂
    simp only [polyBound] at hp₂ ho₂ hsub; dsimp only [B₂]; nlinarith
  have hcost_le : binOpCost op (f x) (g x) ≤
      (2 * B₁ + B₂ + B₁ * B₂ + 1) * (x.length + 1) ^ (2 * M) := by
    have hpow1 : (x.length + 1) ^ M ≤ (x.length + 1) ^ (2 * M) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpos : 1 ≤ (x.length + 1) ^ (2 * M) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul : (f x).length * (g x).length ≤ B₁ * B₂ * (x.length + 1) ^ (2 * M) := by
      calc
        (f x).length * (g x).length
            ≤ (B₁ * (x.length + 1) ^ M) * (B₂ * (x.length + 1) ^ M) := Nat.mul_le_mul hf_le hg_le
        _ = B₁ * B₂ * ((x.length + 1) ^ M * (x.length + 1) ^ M) := by ring
        _ = B₁ * B₂ * (x.length + 1) ^ (2 * M) := by rw [← Nat.pow_add, two_mul]
    have hfl' : (f x).length ≤ B₁ * (x.length + 1) ^ (2 * M) :=
      le_trans hf_le (Nat.mul_le_mul_left B₁ hpow1)
    have hgl' : (g x).length ≤ B₂ * (x.length + 1) ^ (2 * M) :=
      le_trans hg_le (Nat.mul_le_mul_left B₂ hpow1)
    cases op <;> simp only [binOpCost] <;> nlinarith
  let F := polyBound c₁ k₁ x.length + polyBound c₂ k₂ x.length + binOpCost op (f x) (g x)
  have hr₁' : evalProg F p x = some (f x, r₁ + (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x))) := by
    have := evalProg_add_fuel (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x)) hr₁
    simpa only [F, Nat.add_assoc] using this
  have hmin : min (r₁ + (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x))) F =
      r₁ + (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x)) := by
    have := evalProg_rem_le hr₁; dsimp only [F]; omega
  have hr₂' : evalProg (r₁ + (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x))) q x =
      some (g x, r₂ + (r₁ + binOpCost op (f x) (g x))) := by
    have := evalProg_add_fuel (r₁ + binOpCost op (f x) (g x)) hr₂
    rwa [show polyBound c₂ k₂ x.length + (r₁ + binOpCost op (f x) (g x)) =
      r₁ + (polyBound c₂ k₂ x.length + binOpCost op (f x) (g x)) by omega] at this
  have hev : evalProg (F + 1) (.bin op p q) x = some (evalBinOp op (f x) (g x), r₂ + r₁) := by
    simp only [evalProg, hr₁', hmin, hr₂']
    have hle : binOpCost op (f x) (g x) ≤ r₂ + (r₁ + binOpCost op (f x) (g x)) := by omega
    simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  have hF_le : F + 1 ≤ polyBound (c₁ + c₂ + 2 * B₁ + B₂ + B₁ * B₂ + 3) (2 * M) x.length := by
    have hpow1 : (x.length + 1) ^ M ≤ (x.length + 1) ^ (2 * M) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpos : 1 ≤ (x.length + 1) ^ (2 * M) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [F, polyBound] at hp₁ hp₂ ⊢
    have h1' : c₁ * (x.length + 1) ^ k₁ ≤ c₁ * (x.length + 1) ^ (2 * M) :=
      le_trans hp₁ (Nat.mul_le_mul_left c₁ hpow1)
    have h2' : c₂ * (x.length + 1) ^ k₂ ≤ c₂ * (x.length + 1) ^ (2 * M) :=
      le_trans hp₂ (Nat.mul_le_mul_left c₂ hpow1)
    nlinarith
  exact evalProg_mono hF_le hev

/-- Closure of `InFP` under function composition. -/
theorem InFP.comp {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => f (g x)) := by
  rcases hf with ⟨p, c₁, k₁, hp⟩
  rcases hg with ⟨q, c₂, k₂, hq⟩
  let M := max k₂ 1
  let B₂ := c₂ + 1
  refine ⟨.comp p q, c₂ + c₁ * (B₂ + 1) ^ k₁ + 1, max M (k₁ * M), fun x => ?_⟩
  rcases hq x with ⟨rq, hrq⟩
  rcases hp (g x) with ⟨rp, hrp⟩
  have ho := evalProg_out_length_le hrq
  have hp₂ : polyBound c₂ k₂ x.length ≤ polyBound c₂ M x.length :=
    Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
  have hxM : x.length + 1 ≤ (x.length + 1) ^ M := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
  have hgx_le : (g x).length ≤ polyBound B₂ M x.length := by
    have hsub := Nat.sub_le (polyBound c₂ k₂ x.length) rq
    simp only [polyBound] at hp₂ ho hsub ⊢; dsimp only [B₂]; nlinarith
  have hcomp_le : polyBound c₁ k₁ (g x).length ≤
      polyBound (c₁ * (B₂ + 1) ^ k₁) (k₁ * M) x.length :=
    le_trans (polyBound_mono hgx_le) (polyBound_comp_le c₁ k₁ B₂ M x.length)
  let F := polyBound c₂ k₂ x.length + polyBound c₁ k₁ (g x).length
  have hrq' : evalProg F q x = some (g x, rq + polyBound c₁ k₁ (g x).length) :=
    evalProg_add_fuel (polyBound c₁ k₁ (g x).length) hrq
  have hmin : min (rq + polyBound c₁ k₁ (g x).length) F =
      rq + polyBound c₁ k₁ (g x).length := by
    have := evalProg_rem_le hrq; dsimp only [F]; omega
  have hrp' : evalProg (rq + polyBound c₁ k₁ (g x).length) p (g x) = some (f (g x), rp + rq) := by
    have := evalProg_add_fuel rq hrp
    rwa [Nat.add_comm] at this
  have hev : evalProg (F + 1) (.comp p q) x = some (f (g x), rp + rq) := by
    simp only [evalProg, hrq', hmin, hrp']
  have hF_le : F + 1 ≤ polyBound (c₂ + c₁ * (B₂ + 1) ^ k₁ + 1) (max M (k₁ * M)) x.length := by
    have hpowA : (x.length + 1) ^ M ≤ (x.length + 1) ^ max M (k₁ * M) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
    have hpowB : (x.length + 1) ^ (k₁ * M) ≤ (x.length + 1) ^ max M (k₁ * M) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
    have hpos : 1 ≤ (x.length + 1) ^ max M (k₁ * M) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [F, polyBound] at hp₂ hcomp_le ⊢
    have h1' : c₂ * (x.length + 1) ^ k₂ ≤ c₂ * (x.length + 1) ^ max M (k₁ * M) :=
      le_trans hp₂ (Nat.mul_le_mul_left c₂ hpowA)
    have h2' : c₁ * ((g x).length + 1) ^ k₁ ≤
        c₁ * (B₂ + 1) ^ k₁ * (x.length + 1) ^ max M (k₁ * M) :=
      le_trans hcomp_le (Nat.mul_le_mul_left _ hpowB)
    nlinarith
  exact evalProg_mono hF_le hev

/-- Closure of `InFP` under conditional branching on `isTrueHead (cond x)`. -/
theorem InFP.ite {cond t e : Word → Word} (hc : InFP cond) (ht : InFP t) (he : InFP e) :
    InFP (fun x => if isTrueHead (cond x) then t x else e x) := by
  rcases hc with ⟨pc, cc, kc, hpc⟩
  rcases ht with ⟨pt, ct, kt, hpt⟩
  rcases he with ⟨pe, ce, ke, hpe⟩
  let K := max kc (max kt ke)
  refine ⟨.ite pc pt pe, cc + ct + ce + 1, K, fun x => ?_⟩
  rcases hpc x with ⟨rc, hrc⟩
  have hc_le : polyBound cc kc x.length ≤ polyBound cc K x.length :=
    Nat.mul_le_mul_left cc (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
  have ht_le : polyBound ct kt x.length ≤ polyBound ct K x.length :=
    Nat.mul_le_mul_left ct (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have he_le : polyBound ce ke x.length ≤ polyBound ce K x.length :=
    Nat.mul_le_mul_left ce (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  by_cases hcond : isTrueHead (cond x) = true
  · rcases hpt x with ⟨rt, hrt⟩
    let F := polyBound cc kc x.length + polyBound ct kt x.length
    have hrc' : evalProg F pc x = some (cond x, rc + polyBound ct kt x.length) :=
      evalProg_add_fuel (polyBound ct kt x.length) hrc
    have hmin : min (rc + polyBound ct kt x.length) F = rc + polyBound ct kt x.length := by
      have := evalProg_rem_le hrc; dsimp only [F]; omega
    have hrt' : evalProg (rc + polyBound ct kt x.length) pt x = some (t x, rt + rc) := by
      have := evalProg_add_fuel rc hrt; rwa [Nat.add_comm] at this
    have hev : evalProg (F + 1) (.ite pc pt pe) x = some (t x, rt + rc) := by
      simp only [evalProg, hrc', hmin, hcond, ↓reduceIte, hrt']
    have hF_le : F + 1 ≤ polyBound (cc + ct + ce + 1) K x.length := by
      simp only [F, polyBound] at hc_le ht_le ⊢; nlinarith
    simpa [hcond] using evalProg_mono hF_le hev
  · rcases hpe x with ⟨re, hre⟩
    let F := polyBound cc kc x.length + polyBound ce ke x.length
    have hrc' : evalProg F pc x = some (cond x, rc + polyBound ce ke x.length) :=
      evalProg_add_fuel (polyBound ce ke x.length) hrc
    have hmin : min (rc + polyBound ce ke x.length) F = rc + polyBound ce ke x.length := by
      have := evalProg_rem_le hrc; dsimp only [F]; omega
    have hre' : evalProg (rc + polyBound ce ke x.length) pe x = some (e x, re + rc) := by
      have := evalProg_add_fuel rc hre; rwa [Nat.add_comm] at this
    have hev : evalProg (F + 1) (.ite pc pt pe) x = some (e x, re + rc) := by
      have hcondF : isTrueHead (cond x) = false := Bool.eq_false_iff.mpr hcond
      simp only [evalProg, hrc', hmin, hcondF, Bool.false_eq_true, ↓reduceIte, hre']
    have hF_le : F + 1 ≤ polyBound (cc + ct + ce + 1) K x.length := by
      simp only [F, polyBound] at hc_le he_le ⊢; nlinarith
    simpa [hcond] using evalProg_mono hF_le hev

/-- Iterate `step` `n` times starting from `acc`. -/
def iterN : Nat → (Word → Word) → Word → Word
  | 0, _, acc => acc
  | n + 1, step, acc => iterN n step (step acc)

/-- Helper bounding fuel for `evalLoop` when every intermediate accumulator length is bounded by `M`. -/
private theorem evalLoop_of_step_bound {stepProg : WordProg} {stepFn : Word → Word}
    {x : Word} {M Fstep : Nat}
    (hstep : ∀ acc : Word, acc.length ≤ M →
      ∃ rem, evalProg Fstep stepProg (pairWord x acc) = some (stepFn (pairWord x acc), rem)) :
    ∀ (k : Nat) (acc : Word),
      (∀ t ≤ k, (iterN t (fun a => stepFn (pairWord x a)) acc).length ≤ M) →
      ∃ rem, evalLoop (k * (2 * x.length + M + 2 + Fstep)) stepProg x k acc =
        some (iterN k (fun a => stepFn (pairWord x a)) acc, rem) := by
  intro k
  induction k with
  | zero =>
      intro acc _
      exact ⟨0, by simp [evalLoop, iterN]⟩
  | succ k ih =>
      intro acc hinv
      have hacc0 : acc.length ≤ M := hinv 0 (Nat.zero_le _)
      rcases hstep acc hacc0 with ⟨rstep, hrstep⟩
      have hinv' : ∀ t ≤ k,
          (iterN t (fun a => stepFn (pairWord x a)) (stepFn (pairWord x acc))).length ≤ M :=
        fun t ht => hinv (t + 1) (Nat.succ_le_succ ht)
      rcases ih (stepFn (pairWord x acc)) hinv' with ⟨rloop, hrloop⟩
      let S := 2 * x.length + M + 2 + Fstep
      let remBase := k * S + (2 * x.length + M + 1 + Fstep)
      have hfuel_eq : (k + 1) * S = remBase + 1 := by
        dsimp only [S, remBase]; rw [Nat.succ_mul]; omega
      have hpair_le : 2 * x.length + acc.length + 1 ≤ remBase := by dsimp only [remBase]; omega
      let extra := (M - acc.length) + k * S
      have hsub_eq : remBase - (2 * x.length + acc.length + 1) = Fstep + extra := by
        dsimp only [remBase, extra]; omega
      have hstep' : evalProg (remBase - (2 * x.length + acc.length + 1)) stepProg (pairWord x acc) =
          some (stepFn (pairWord x acc), rstep + extra) := by
        rw [hsub_eq]; exact evalProg_add_fuel extra hrstep
      have hmin : min (rstep + extra) remBase = rstep + extra := by
        have := evalProg_rem_le hrstep; dsimp only [remBase, extra]; omega
      have hloop_d : evalLoop (rstep + extra) stepProg x k (stepFn (pairWord x acc)) =
          some (iterN k (fun a => stepFn (pairWord x a)) (stepFn (pairWord x acc)),
            rloop + (rstep + (M - acc.length))) := by
        have h1 := evalProg_evalLoop_add_fuel.2 (k * S) stepProg x k
          (stepFn (pairWord x acc)) _ rloop (rstep + (M - acc.length)) hrloop
        rwa [show k * S + (rstep + (M - acc.length)) = rstep + extra by dsimp only [extra]; omega] at h1
      refine ⟨rloop + (rstep + (M - acc.length)), ?_⟩
      change evalLoop ((k + 1) * S) stepProg x (k + 1) acc = _
      rw [hfuel_eq]
      simp only [evalLoop, hpair_le, ↓reduceIte, hstep', hmin, iterN]
      exact hloop_d

/-- Polynomial-invariant bounded iteration combinator for `InFP`: if `bound`, `init`, and `step`
are in `InFP` and every intermediate accumulator along the `(bound x).length` iterations has
polynomially bounded length, then the resulting iterated function is in `InFP`. -/
theorem InFP.boundedLoop {bound init step : Word → Word}
    (hb : InFP bound) (hi : InFP init) (hs : InFP step)
    (cm km : Nat)
    (hinv : ∀ (x : Word) (t : Nat), t ≤ (bound x).length →
      (iterN t (fun acc => step (pairWord x acc)) (init x)).length ≤ polyBound cm km x.length) :
    InFP (fun x => iterN (bound x).length (fun acc => step (pairWord x acc)) (init x)) := by
  rcases hb with ⟨pb, cb, kb, hpb⟩
  rcases hi with ⟨pi, ci, ki, hpi⟩
  rcases hs with ⟨ps, cs, ks, hps⟩
  let K0 := max (max kb ki) (max km 1)
  let Bbound := cb + 1
  let Bpair := cm + 3
  let Kstep := ks * K0
  let Cstep := cs * (Bpair + 1) ^ ks
  let Kloop := max K0 Kstep
  let Cloop := 2 + cm + 2 + Cstep
  refine ⟨.loop pb pi ps, cb + ci + Bbound * Cloop + 1, K0 + Kloop, fun x => ?_⟩
  rcases hpb x with ⟨rb, hrb⟩
  rcases hpi x with ⟨ri, hri⟩
  have hbo := evalProg_out_length_le hrb
  have hxK0 : x.length + 1 ≤ (x.length + 1) ^ K0 := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ K0 := Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hkb : polyBound cb kb x.length ≤ polyBound cb K0 x.length :=
    Nat.mul_le_mul_left cb (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hki : polyBound ci ki x.length ≤ polyBound ci K0 x.length :=
    Nat.mul_le_mul_left ci (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hkm : polyBound cm km x.length ≤ polyBound cm K0 x.length :=
    Nat.mul_le_mul_left cm (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have hblen : (bound x).length ≤ Bbound * (x.length + 1) ^ K0 := by
    have hsub := Nat.sub_le (polyBound cb kb x.length) rb
    simp only [polyBound] at hkb hbo hsub; dsimp only [Bbound]; nlinarith
  let M := polyBound cm km x.length
  let Fstep := polyBound Cstep Kstep x.length
  have hstep_ok : ∀ acc : Word, acc.length ≤ M →
      ∃ rem, evalProg Fstep ps (pairWord x acc) = some (step (pairWord x acc), rem) := by
    intro acc hacc
    rcases hps (pairWord x acc) with ⟨rs, hrs⟩
    have hplen : (pairWord x acc).length ≤ polyBound Bpair K0 x.length := by
      rw [pairWord_length]
      have hacc' : acc.length ≤ polyBound cm K0 x.length := le_trans hacc hkm
      simp only [polyBound] at hacc' ⊢
      dsimp only [Bpair]
      have hpos : 1 ≤ (x.length + 1) ^ K0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hle : polyBound cs ks (pairWord x acc).length ≤ Fstep :=
      le_trans (polyBound_mono hplen) (polyBound_comp_le cs ks Bpair K0 x.length)
    exact evalProg_mono hle hrs
  rcases evalLoop_of_step_bound hstep_ok (bound x).length (init x) (hinv x) with ⟨rl, hrl⟩
  let Lfuel := (bound x).length * (2 * x.length + M + 2 + Fstep)
  let F := polyBound cb kb x.length + polyBound ci ki x.length + Lfuel
  have hrb' : evalProg F pb x = some (bound x, rb + (polyBound ci ki x.length + Lfuel)) := by
    have := evalProg_add_fuel (polyBound ci ki x.length + Lfuel) hrb
    simpa only [F, Nat.add_assoc] using this
  have hmin1 : min (rb + (polyBound ci ki x.length + Lfuel)) F =
      rb + (polyBound ci ki x.length + Lfuel) := by
    have := evalProg_rem_le hrb; dsimp only [F]; omega
  have hri' : evalProg (rb + (polyBound ci ki x.length + Lfuel)) pi x =
      some (init x, ri + (rb + Lfuel)) := by
    have := evalProg_add_fuel (rb + Lfuel) hri
    rwa [show polyBound ci ki x.length + (rb + Lfuel) =
      rb + (polyBound ci ki x.length + Lfuel) by omega] at this
  have hmin2 : min (ri + (rb + Lfuel)) F = ri + (rb + Lfuel) := by
    have := evalProg_rem_le hri
    have := evalProg_rem_le hrb
    dsimp only [F]; omega
  have hrl' : evalLoop (ri + (rb + Lfuel)) ps x (bound x).length (init x) =
      some (iterN (bound x).length (fun acc => step (pairWord x acc)) (init x), rl + (ri + rb)) := by
    have h1 := evalProg_evalLoop_add_fuel.2 Lfuel ps x (bound x).length (init x) _ rl (ri + rb) hrl
    rwa [show Lfuel + (ri + rb) = ri + (rb + Lfuel) by omega] at h1
  have hev : evalProg (F + 1) (.loop pb pi ps) x =
      some (iterN (bound x).length (fun acc => step (pairWord x acc)) (init x), rl + (ri + rb)) := by
    simp only [evalProg, hrb', hmin1, hri', hmin2, hrl']
  have hLfuel_le : Lfuel ≤ Bbound * Cloop * (x.length + 1) ^ (K0 + Kloop) := by
    have hpowA : (x.length + 1) ^ K0 ≤ (x.length + 1) ^ Kloop :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
    have hpowB : (x.length + 1) ^ Kstep ≤ (x.length + 1) ^ Kloop :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
    have hpos : 1 ≤ (x.length + 1) ^ Kloop := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hinner : 2 * x.length + M + 2 + Fstep ≤ Cloop * (x.length + 1) ^ Kloop := by
      simp only [M, Fstep, Cloop, polyBound] at hkm ⊢
      have hM' : cm * (x.length + 1) ^ km ≤ cm * (x.length + 1) ^ Kloop :=
        le_trans hkm (Nat.mul_le_mul_left cm hpowA)
      have hF' : Cstep * (x.length + 1) ^ Kstep ≤ Cstep * (x.length + 1) ^ Kloop :=
        Nat.mul_le_mul_left Cstep hpowB
      have hx' : x.length + 1 ≤ (x.length + 1) ^ Kloop := le_trans hxK0 hpowA
      nlinarith
    calc
      Lfuel = (bound x).length * (2 * x.length + M + 2 + Fstep) := rfl
      _ ≤ (Bbound * (x.length + 1) ^ K0) * (Cloop * (x.length + 1) ^ Kloop) :=
        Nat.mul_le_mul hblen hinner
      _ = Bbound * Cloop * ((x.length + 1) ^ K0 * (x.length + 1) ^ Kloop) := by ring
      _ = Bbound * Cloop * (x.length + 1) ^ (K0 + Kloop) := by rw [← Nat.pow_add]
  have hF_le : F + 1 ≤ polyBound (cb + ci + Bbound * Cloop + 1) (K0 + Kloop) x.length := by
    have hpow : (x.length + 1) ^ K0 ≤ (x.length + 1) ^ (K0 + Kloop) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
    have hpos : 1 ≤ (x.length + 1) ^ (K0 + Kloop) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [F, polyBound] at hkb hki ⊢
    have h1' : cb * (x.length + 1) ^ kb ≤ cb * (x.length + 1) ^ (K0 + Kloop) :=
      le_trans hkb (Nat.mul_le_mul_left cb hpow)
    have h2' : ci * (x.length + 1) ^ ki ≤ ci * (x.length + 1) ^ (K0 + Kloop) :=
      le_trans hki (Nat.mul_le_mul_left ci hpow)
    nlinarith
  exact evalProg_mono hF_le hev

/-- Convenience combinator: `pairWord (f x) (g x)` is in `InFP`. -/
theorem InFP.pair {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => pairWord (f x) (g x)) :=
  InFP.bin .pairW hf hg

/-- Convenience combinator: `fstWord (f x)` is in `InFP`. -/
theorem InFP.fst {f : Word → Word} (hf : InFP f) : InFP (fun x => fstWord (f x)) :=
  InFP.unary .fstW hf

/-- Convenience combinator: `sndWord (f x)` is in `InFP`. -/
theorem InFP.snd {f : Word → Word} (hf : InFP f) : InFP (fun x => sndWord (f x)) :=
  InFP.unary .sndW hf

/-- Convenience combinator: `f x ++ g x` is in `InFP`. -/
theorem InFP.append {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => f x ++ g x) :=
  InFP.bin .appendW hf hg

/-- Convenience combinator: `[f x == g x]` is in `InFP`. -/
theorem InFP.eqWord {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => [f x == g x]) :=
  InFP.bin .eqWord hf hg

/-- Convenience combinator: `b :: f x` is in `InFP`. -/
theorem InFP.consBit (b : Bool) {f : Word → Word} (hf : InFP f) :
    InFP (fun x => b :: f x) :=
  InFP.unary (.consBit b) hf

/-- Convenience combinator: `(f x).tail` is in `InFP`. -/
theorem InFP.tail {f : Word → Word} (hf : InFP f) : InFP (fun x => (f x).tail) :=
  InFP.unary .tailW hf

/-- Convenience combinator: `[(f x).isEmpty]` is in `InFP`. -/
theorem InFP.isNil {f : Word → Word} (hf : InFP f) : InFP (fun x => [(f x).isEmpty]) :=
  InFP.unary .isNil hf

/-- Convenience combinator: `[decide ((f x).length ≤ (g x).length)]` is in `InFP`. -/
theorem InFP.lenLe {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => [decide ((f x).length ≤ (g x).length)]) :=
  InFP.bin .lenLe hf hg

/-- Convenience combinator: `[decide ((f x).length < (g x).length)]` is in `InFP`. -/
theorem InFP.lenLt {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => [decide ((f x).length < (g x).length)]) :=
  InFP.bin .lenLt hf hg

/-- Convenience combinator: `(f x).take (g x).length` is in `InFP`. -/
theorem InFP.takeLen {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => (f x).take (g x).length) :=
  InFP.bin .takeLen hf hg

/-- Convenience combinator: `(f x).drop (g x).length` is in `InFP`. -/
theorem InFP.dropLen {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => (f x).drop (g x).length) :=
  InFP.bin .dropLen hf hg

/-- Convenience combinator: `List.replicate ((f x).length * (g x).length) true` is in `InFP`. -/
theorem InFP.repTrueMul {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => List.replicate ((f x).length * (g x).length) true) :=
  InFP.bin .repTrueMul hf hg

/-- Convenience combinator: `List.replicate (polyBound c k x.length) true` is in `InFP`. -/
theorem InFP.polyLen (c k : Nat) :
    InFP (fun x : Word => List.replicate (polyBound c k x.length) true) := by
  have hpow : ∀ m : Nat, InFP (fun x : Word => List.replicate ((x.length + 1) ^ m) true) := by
    intro m
    induction m with
    | zero =>
        exact (InFP.const [true]).congr fun x => by simp
    | succ m ih =>
        have hstep := InFP.repTrueMul ih (InFP.consBit true InFP.id)
        exact hstep.congr fun x => by
          simp [Nat.pow_succ]
  have hmul := InFP.repTrueMul (InFP.const (List.replicate c true)) (hpow k)
  exact hmul.congr fun x => by
    simp [polyBound]

/-- Boolean negation combinator on `InP`. -/
theorem InP.not {L : Lang} (hL : InP L) : InP (fun x => !L x) :=
  InFP.congr (InFP.ite hL (InFP.const [false]) (InFP.const [true])) fun x => by
    dsimp only
    cases L x <;> simp

/-- Boolean conjunction combinator on `InP`. -/
theorem InP.and {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x && B x) :=
  InFP.congr (InFP.ite hA hB (InFP.const [false])) fun x => by
    dsimp only
    cases A x <;> simp

/-- Boolean disjunction combinator on `InP`. -/
theorem InP.or {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x || B x) :=
  InFP.congr (InFP.ite hA (InFP.const [true]) hB) fun x => by
    dsimp only
    cases A x <;> simp

/-- Precomposition of an `InP` language with an `InFP` function stays in `InP`. -/
theorem InP.comp_fp {L : Lang} {f : Word → Word} (hL : InP L) (hf : InFP f) :
    InP (fun x => L (f x)) :=
  InFP.comp hL hf

/-- Every language in `InP` belongs to `InUP`. -/
theorem InP_subset_InUP {L : Lang} (hL : InP L) : InUP L := by
  refine ⟨fun z => L (fstWord z), 0, 0, hL.comp_fp (InFP.fst InFP.id), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp [polyBound], by simpa using hx⟩
    · rintro ⟨w, _, hV⟩
      simpa using hV
  · intro x w₁ w₂ hw₁ hw₂ _ _
    simp only [polyBound, Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hw₁ hw₂
    rw [hw₁, hw₂]

/-- Every language in `InUP` belongs to `InNP`. -/
theorem InUP_subset_InNP {L : Lang} (hL : InUP L) : InNP L := by
  rcases hL with ⟨V, c, k, hV, hspec, _⟩
  exact ⟨V, c, k, hV, hspec⟩

private theorem add_le_two_pow_succ {a b E : Nat} (ha : a ≤ 2 ^ E) (hb : b ≤ 2 ^ E) :
    a + b ≤ 2 ^ (E + 1) := by
  rw [Nat.pow_succ]; omega

private theorem polyBound_of_le_two_pow {c k m E : Nat} (hm : m ≤ 2 ^ E) :
    polyBound c k m ≤ 2 ^ (c + k * (E + 1)) := by
  have h1 : m + 1 ≤ 2 ^ (E + 1) := by
    have hpos : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hc : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  calc
    polyBound c k m = c * (m + 1) ^ k := rfl
    _ ≤ 2 ^ c * (2 ^ (E + 1)) ^ k := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 k)
    _ = 2 ^ c * 2 ^ ((E + 1) * k) := by rw [← Nat.pow_mul]
    _ = 2 ^ (c + k * (E + 1)) := by rw [← Nat.pow_add, Nat.mul_comm]

/-- Helper: doubling a word `k` times yields length `2 ^ k` starting from `[true]`. -/
private theorem iterN_double_len : ∀ k : Nat, (iterN k (fun a => a ++ a) [true]).length = 2 ^ k := by
  intro k
  suffices h : ∀ (k : Nat) (acc : Word), (iterN k (fun a => a ++ a) acc).length = acc.length * 2 ^ k by
    simpa using h k [true]
  intro k
  induction k with
  | zero => intro acc; simp [iterN]
  | succ k ih =>
      intro acc
      simp only [iterN, ih, List.length_append, Nat.pow_succ]
      ring

/-- Helper: `lexNext` iterated `n` times from `[]` has `lexIndex` equal to `n`. -/
private theorem lexIndex_iterN_lexNext (n : Nat) :
    lexIndex (iterN n lexNext []) = n := by
  suffices h : ∀ (n : Nat) (w : Word), lexIndex (iterN n lexNext w) = lexIndex w + n by
    simpa [lexIndex, bitsToNat] using h n []
  intro n
  induction n with
  | zero => intro w; simp [iterN]
  | succ n ih =>
      intro w
      simp only [iterN, ih, lexIndex_lexNext]
      omega

/-- Every binary word `w` of length `≤ B` appears among the first `2 ^ (B + 1)` iterates of `lexNext`
starting from `[]`. -/
private theorem exists_iterN_lexNext_of_length_le {w : Word} {B : Nat} (h : w.length ≤ B) :
    ∃ t < 2 ^ (B + 1), iterN t lexNext [] = w := by
  refine ⟨lexIndex w, ?_, lexIndex_injective (lexIndex_iterN_lexNext (lexIndex w))⟩
  have hlt := bitsToNat_lt_two_pow w
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (B + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  simp only [lexIndex]
  rw [Nat.pow_succ] at hpow
  omega

/-- Every iterate `iterN t lexNext []` with `t ≤ 2 ^ (B + 1)` has length at most `B + 2`. -/
private theorem iterN_lexNext_length_le {t B : Nat} (ht : t ≤ 2 ^ (B + 1)) :
    (iterN t lexNext []).length ≤ B + 2 := by
  by_contra hgt
  have hge : B + 3 ≤ (iterN t lexNext []).length := by omega
  have hpow : 2 ^ (B + 3) ≤ 2 ^ (iterN t lexNext []).length :=
    Nat.pow_le_pow_right (by decide) hge
  have hidx : lexIndex (iterN t lexNext []) = t := lexIndex_iterN_lexNext t
  have h1 : 2 ^ (B + 3) - 1 ≤ t := by
    have : 2 ^ (iterN t lexNext []).length - 1 ≤ lexIndex (iterN t lexNext []) := by
      simp [lexIndex]
    omega
  have h2 : 2 ^ (B + 3) = 4 * 2 ^ (B + 1) := by
    rw [show B + 3 = (B + 1) + 2 by omega, Nat.pow_add]; ring
  have hpos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
  omega

private theorem two_mul_add_three_le_two_pow : ∀ n : Nat, 4 ≤ n → 2 * n + 3 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro h
      by_cases hm : 4 ≤ m
      · have := ih hm
        rw [Nat.pow_succ]
        omega
      · have : m = 3 := by omega
        subst this
        decide

private theorem exp_scan_fuel_bound
    (xLen B FB N cB c cD kD cS kS resLen : Nat)
    (hNpos : 1 ≤ N) (hxN : xLen + 1 ≤ N) (hB : B ≤ c * N) (hFB : FB ≤ cB * N)
    (hres : resLen ≤ 2 * (B + 2) + 2) :
    let Mdbl := 2 ^ (B + 1)
    let Mscan := 2 * (B + 2) + 2
    let Fb := FB + (B + 1) + 1
    let Ldbl := (B + 1) * (2 * xLen + Mdbl + 2 + polyBound cD kD (2 * xLen + 1 + Mdbl))
    let Lscan := 2 ^ (B + 1) * (2 * xLen + Mscan + 2 + polyBound cS kS (2 * xLen + 1 + Mscan))
    Fb + 2 + Ldbl + 1 + 3 + Lscan + 1 + (resLen + 1) + 1 ≤
      2 ^ ((2 * cB + 2 * c + 2 * cD + 2 * cS + 2 * (kD + kS + 2) * (c + 5) + 30) * N) := by
  intro Mdbl Mscan Fb Ldbl Lscan
  let E := B + 2 + 2 * N
  have hE_ge : 4 ≤ E := by dsimp only [E]; omega
  have hE1 : 2 * xLen + 1 + Mdbl ≤ 2 ^ E := by
    have h1 : 2 * xLen + 1 ≤ 2 ^ (B + 1 + 2 * N) := by
      have := Nat.lt_two_pow_self (n := B + 1 + 2 * N); omega
    have h2 : Mdbl ≤ 2 ^ (B + 1 + 2 * N) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hs := add_le_two_pow_succ h1 h2
    rwa [show B + 1 + 2 * N + 1 = E by dsimp only [E]; omega] at hs
  have hE2 : 2 * xLen + 1 + Mscan ≤ 2 ^ E := by
    have h1 : 2 * xLen + 1 + Mscan ≤ 2 * E + 3 := by dsimp only [Mscan, E]; omega
    exact le_trans h1 (two_mul_add_three_le_two_pow E hE_ge)
  have hpolyD : polyBound cD kD (2 * xLen + 1 + Mdbl) ≤ 2 ^ (cD + kD * (E + 1)) :=
    polyBound_of_le_two_pow hE1
  have hpolyS : polyBound cS kS (2 * xLen + 1 + Mscan) ≤ 2 ^ (cS + kS * (E + 1)) :=
    polyBound_of_le_two_pow hE2
  let E0 := cB * N + B + cD + cS + (kD + kS + 2) * (E + 1) + 12
  have hE0_ge : 4 ≤ E0 := by dsimp only [E0]; omega
  have hE0_D : cD + kD * (E + 1) ≤ E0 - 1 := by
    have hmul : kD * (E + 1) ≤ (kD + kS + 2) * (E + 1) :=
      Nat.mul_le_mul_right (E + 1) (by omega)
    dsimp only [E0]; omega
  have hE0_S : cS + kS * (E + 1) ≤ E0 - 1 := by
    have hmul : kS * (E + 1) ≤ (kD + kS + 2) * (E + 1) :=
      Nat.mul_le_mul_right (E + 1) (by omega)
    dsimp only [E0]; omega
  have hE_le_E0 : E + 1 ≤ E0 - 2 := by
    have hmul : 2 * (E + 1) ≤ (kD + kS + 2) * (E + 1) :=
      Nat.mul_le_mul_right (E + 1) (by omega)
    dsimp only [E0]; omega
  have hLdbl_le : Ldbl ≤ 2 ^ (E0 + E0) := by
    have ha : B + 1 ≤ 2 ^ E0 := by
      have h1 : B + 1 ≤ E0 := by dsimp only [E0]; omega
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    have hb1 : 2 * xLen + Mdbl + 2 ≤ 2 ^ (E0 - 1) := by
      have h1 : 2 * xLen + 2 ≤ 2 ^ (E0 - 2) := by
        have hlt := Nat.lt_two_pow_self (n := E0 - 2)
        dsimp only [E] at hE_le_E0; omega
      have h2 : Mdbl ≤ 2 ^ (E0 - 2) :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [E] at hE_le_E0; omega)
      have hs := add_le_two_pow_succ h1 h2
      rw [show E0 - 2 + 1 = E0 - 1 by omega] at hs
      omega
    have hb2 : polyBound cD kD (2 * xLen + 1 + Mdbl) ≤ 2 ^ (E0 - 1) :=
      le_trans hpolyD (Nat.pow_le_pow_right (by decide) hE0_D)
    have hb := add_le_two_pow_succ hb1 hb2
    rw [show E0 - 1 + 1 = E0 by omega] at hb
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha hb
  have hLscan_le : Lscan ≤ 2 ^ (E0 + E0) := by
    have ha : 2 ^ (B + 1) ≤ 2 ^ E0 :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [E0]; omega)
    have hb1 : 2 * xLen + Mscan + 2 ≤ 2 ^ (E0 - 1) := by
      have := Nat.lt_two_pow_self (n := E0 - 1)
      have h1 : 2 * xLen + Mscan + 2 ≤ 2 * (E + 1) + 4 := by dsimp only [Mscan, E]; omega
      have hmul : 2 * (E + 1) ≤ (kD + kS + 2) * (E + 1) :=
        Nat.mul_le_mul_right (E + 1) (by omega)
      have h2 : 2 * xLen + Mscan + 2 ≤ E0 - 1 := by dsimp only [E0]; omega
      omega
    have hb2 : polyBound cS kS (2 * xLen + 1 + Mscan) ≤ 2 ^ (E0 - 1) :=
      le_trans hpolyS (Nat.pow_le_pow_right (by decide) hE0_S)
    have hb := add_le_two_pow_succ hb1 hb2
    rw [show E0 - 1 + 1 = E0 by omega] at hb
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ha hb
  have hrest_le : Fb + 2 + 1 + 3 + 1 + (resLen + 1) + 1 ≤ 2 ^ (E0 + E0 + 1) := by
    have hlt := Nat.lt_two_pow_self (n := E0 + E0 + 1)
    have h1 : Fb + 2 + 1 + 3 + 1 + (resLen + 1) + 1 ≤ E0 + E0 + 1 := by
      have hmul : 2 * (E + 1) ≤ (kD + kS + 2) * (E + 1) :=
        Nat.mul_le_mul_right (E + 1) (by omega)
      dsimp only [Fb, E0, E] at hmul ⊢
      omega
    omega
  have hsum1 : Ldbl + Lscan ≤ 2 ^ (E0 + E0 + 1) := add_le_two_pow_succ hLdbl_le hLscan_le
  have htot : Fb + 2 + Ldbl + 1 + 3 + Lscan + 1 + (resLen + 1) + 1 ≤ 2 ^ (E0 + E0 + 2) := by
    have h2 := add_le_two_pow_succ hsum1 hrest_le
    rw [show (E0 + E0 + 1) + 1 = E0 + E0 + 2 by omega] at h2
    omega
  have hE1_N : E + 1 ≤ (c + 5) * N := by
    dsimp only [E]
    have : 3 ≤ 3 * N := by omega
    rw [Nat.add_mul]
    omega
  have hExp : E0 + E0 + 2 ≤
      (2 * cB + 2 * c + 2 * cD + 2 * cS + 2 * (kD + kS + 2) * (c + 5) + 30) * N := by
    have hmul : (kD + kS + 2) * (E + 1) ≤ (kD + kS + 2) * ((c + 5) * N) :=
      Nat.mul_le_mul_left _ hE1_N
    have hcD_N : cD ≤ cD * N := Nat.le_mul_of_pos_right cD hNpos
    have hcS_N : cS ≤ cS * N := Nat.le_mul_of_pos_right cS hNpos
    dsimp only [E0]
    have hring : (2 * cB + 2 * c + 2 * cD + 2 * cS + 2 * (kD + kS + 2) * (c + 5) + 30) * N =
        2 * (cB * N) + 2 * (c * N) + 2 * (cD * N) + 2 * (cS * N) +
          2 * ((kD + kS + 2) * ((c + 5) * N)) + 30 * N := by ring
    rw [hring]
    omega
  exact le_trans htot (Nat.pow_le_pow_right (by decide) hExp)

/-- Every language in `InNP` belongs to `InEXP` via brute-force exponential witness enumeration
in `WordProg`. -/
theorem InNP_subset_InEXP {L : Lang} (hL : InNP L) : InEXP L := by
  rcases hL with ⟨V, c, k, hV, hspec⟩
  rcases InFP.polyLen c k with ⟨pB, cB, kB, hpB⟩
  let dblFn : Word → Word := fun z => sndWord z ++ sndWord z
  have hdouble_step : InFP dblFn := InFP.append (InFP.snd InFP.id) (InFP.snd InFP.id)
  rcases hdouble_step with ⟨pDbl, cD, kD, hpDbl⟩
  let scanFn : Word → Word := fun z =>
    let x := fstWord z
    let acc := sndWord z
    let curW := fstWord acc
    let found := sndWord acc
    let hit := if decide (curW.length ≤ polyBound c k x.length) then V (pairWord x curW) else false
    pairWord (lexNext curW) [isTrueHead found || hit]
  have hscanFP : InFP scanFn := by
    have hcur := InFP.fst (InFP.snd InFP.id)
    have hfound := InFP.snd (InFP.snd InFP.id)
    have hlenOk := InFP.lenLe hcur ((InFP.polyLen c k).comp (InFP.fst InFP.id))
    have hvOk := InFP.comp hV (InFP.pair (InFP.fst InFP.id) hcur)
    have hhit := InFP.ite hlenOk hvOk (InFP.const [false])
    have hnf := InFP.ite hfound (InFP.const [true]) hhit
    exact (InFP.pair (InFP.unary .lexNextW hcur) hnf).congr fun z => by
      dsimp only [scanFn, evalUnaryOp]
      simp only [List.length_replicate]
      cases decide ((fstWord (sndWord z)).length ≤ polyBound c k (fstWord z).length) <;>
        cases isTrueHead (sndWord (sndWord z)) <;>
        cases V (pairWord (fstWord z) (fstWord (sndWord z))) <;>
        simp
  rcases hscanFP with ⟨pScan, cS, kS, hpScan⟩
  let dblProg : WordProg := .loop (.unary (.consBit true) pB) (.const [true]) pDbl
  let scanProg : WordProg := .loop dblProg (.const (pairWord [] [false])) pScan
  let fullProg : WordProg := .unary .sndW scanProg
  have hiter_spec : ∀ (x : Word) (t : Nat),
      fstWord (iterN t (fun acc => scanFn (pairWord x acc)) (pairWord [] [false])) =
        iterN t lexNext [] ∧
      sndWord (iterN t (fun acc => scanFn (pairWord x acc)) (pairWord [] [false])) =
        [decide (∃ j < t, (iterN j lexNext []).length ≤ polyBound c k x.length ∧
          V (pairWord x (iterN j lexNext [])) = true)] := by
    intro x t
    suffices h : ∀ (t : Nat) (w : Word) (f : Bool),
        fstWord (iterN t (fun acc => scanFn (pairWord x acc)) (pairWord w [f])) =
          iterN t lexNext w ∧
        sndWord (iterN t (fun acc => scanFn (pairWord x acc)) (pairWord w [f])) =
          [f || decide (∃ j < t, (iterN j lexNext w).length ≤ polyBound c k x.length ∧
            V (pairWord x (iterN j lexNext w)) = true)] by
      simpa using h t [] false
    intro t
    induction t with
    | zero => intro w f; simp [iterN]
    | succ t ih =>
        intro w f
        simp only [iterN]
        have hstep : scanFn (pairWord x (pairWord w [f])) =
            pairWord (lexNext w)
              [f || (if decide (w.length ≤ polyBound c k x.length) then V (pairWord x w) else false)] := by
          simp [scanFn]
        rw [hstep]
        rcases ih (lexNext w) _ with ⟨hfst, hsnd⟩
        refine ⟨hfst, ?_⟩
        rw [hsnd]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((hf | h0) | ⟨j, hj, hl, hv⟩)
          · exact Or.inl hf
          · right; refine ⟨0, Nat.succ_pos t, ?_⟩
            by_cases hl : w.length ≤ polyBound c k x.length
            · simp only [hl, ↓reduceIte] at h0; exact ⟨hl, h0⟩
            · simp [hl] at h0
          · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hl, hv⟩
        · rintro (hf | ⟨j, hj, hl, hv⟩)
          · exact Or.inl (Or.inl hf)
          · cases j with
            | zero =>
                simp only [iterN] at hl hv
                exact Or.inl (Or.inr (by simp [hl, hv]))
            | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hl, hv⟩
  have hiter_eq_L : ∀ x : Word,
      sndWord (iterN (2 ^ (polyBound c k x.length + 1))
        (fun acc => scanFn (pairWord x acc)) (pairWord [] [false])) = [L x] := by
    intro x
    rw [(hiter_spec x _).2]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hspec x]
    constructor
    · rintro ⟨j, _, hl, hv⟩; exact ⟨iterN j lexNext [], hl, hv⟩
    · rintro ⟨w, hl, hv⟩
      obtain ⟨j, hj, rfl⟩ := exists_iterN_lexNext_of_length_le hl
      exact ⟨j, hj, hl, hv⟩
  let K := max (max kB k) (max (max kD kS) 1)
  let C := 2 * cB + 2 * c + 2 * cD + 2 * cS + 2 * (kD + kS + 2) * (c + 5) + 30
  refine ⟨fullProg, C, K, fun x => ?_⟩
  let B := polyBound c k x.length
  let N := (x.length + 1) ^ K
  have hNpos : 1 ≤ N := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hxN : x.length + 1 ≤ N := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hB_le : B ≤ c * N :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hFB_le : polyBound cB kB x.length ≤ cB * N :=
    Nat.mul_le_mul_left cB (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hdbl_iter_eq : ∀ (t : Nat) (acc : Word),
      iterN t (fun a => dblFn (pairWord x a)) acc = iterN t (fun a => a ++ a) acc := by
    intro t; induction t with
    | zero => intro acc; rfl
    | succ t _ => intro acc; simp only [iterN, dblFn, sndWord_pairWord]
  let Mdbl := 2 ^ (B + 1)
  have hinv_dbl : ∀ t ≤ B + 1,
      (iterN t (fun a => dblFn (pairWord x a)) [true]).length ≤ Mdbl := by
    intro t ht
    rw [hdbl_iter_eq, iterN_double_len]
    exact Nat.pow_le_pow_right (by decide) ht
  have hstep_dbl : ∀ acc : Word, acc.length ≤ Mdbl →
      ∃ rem, evalProg (polyBound cD kD (2 * x.length + 1 + Mdbl)) pDbl (pairWord x acc) =
        some (dblFn (pairWord x acc), rem) := by
    intro acc hacc
    rcases hpDbl (pairWord x acc) with ⟨rd, hrd⟩
    exact evalProg_mono (polyBound_mono (by rw [pairWord_length]; omega)) hrd
  rcases evalLoop_of_step_bound hstep_dbl (B + 1) [true] hinv_dbl with ⟨rlD, hrlD⟩
  rw [hdbl_iter_eq] at hrlD
  rcases hpB x with ⟨rB, hrB⟩
  let Ldbl := (B + 1) * (2 * x.length + Mdbl + 2 + polyBound cD kD (2 * x.length + 1 + Mdbl))
  let Fb := polyBound cB kB x.length + (B + 1) + 1
  have hrB' := evalProg_add_fuel (B + 1) hrB
  have hbound_ev : evalProg Fb (.unary (.consBit true) pB) x =
      some (true :: List.replicate B true, rB) := by
    simp [Fb, B, evalProg, evalUnaryOp, hrB']
  have hinit_ev : evalProg 2 (.const [true]) x = some ([true], 0) := by simp [evalProg]
  let Fdbl := Fb + 2 + Ldbl + 1
  have hb1 : evalProg (Fb + 2 + Ldbl) (.unary (.consBit true) pB) x =
      some (true :: List.replicate B true, rB + (2 + Ldbl)) := by
    have := evalProg_add_fuel (2 + Ldbl) hbound_ev
    simpa only [Nat.add_assoc] using this
  have hmin1 : min (rB + (2 + Ldbl)) (Fb + 2 + Ldbl) = rB + (2 + Ldbl) := by
    have := evalProg_rem_le hbound_ev; omega
  have hi1 : evalProg (rB + (2 + Ldbl)) (.const [true]) x = some ([true], rB + Ldbl) := by
    have := evalProg_add_fuel (rB + Ldbl) hinit_ev
    rw [show 2 + (rB + Ldbl) = rB + (2 + Ldbl) by omega, Nat.zero_add] at this
    exact this
  have hmin2 : min (rB + Ldbl) (Fb + 2 + Ldbl) = rB + Ldbl := by
    have := evalProg_rem_le hbound_ev; omega
  have hl1 : evalLoop (rB + Ldbl) pDbl x (B + 1) [true] =
      some (iterN (B + 1) (fun a => a ++ a) [true], rlD + rB) := by
    have := evalProg_evalLoop_add_fuel.2 Ldbl pDbl x (B + 1) [true] _ rlD rB hrlD
    rwa [Nat.add_comm] at this
  have hdbl_ev : evalProg Fdbl dblProg x =
      some (iterN (B + 1) (fun a => a ++ a) [true], rlD + rB) := by
    have hlen_b : (true :: List.replicate B true).length = B + 1 := by simp
    simp only [Fdbl, dblProg, evalProg, hb1, hmin1, hi1, hmin2, hlen_b, hl1]
  let Mscan := 2 * (B + 2) + 2
  have hinv_scan : ∀ t ≤ 2 ^ (B + 1),
      (iterN t (fun acc => scanFn (pairWord x acc)) (pairWord [] [false])).length ≤ Mscan := by
    intro t ht
    cases t with
    | zero => simp [iterN, Mscan]
    | succ t' =>
        have hstep_pair : ∀ (a : Word),
            (scanFn (pairWord x a)).length = 2 * (lexNext (fstWord a)).length + 2 := by
          intro a; simp only [scanFn, fstWord_pairWord, sndWord_pairWord, pairWord_length,
            List.length_singleton]
        have hlast : iterN (t' + 1) (fun acc => scanFn (pairWord x acc)) (pairWord [] [false]) =
            scanFn (pairWord x (iterN t' (fun acc => scanFn (pairWord x acc)) (pairWord [] [false]))) := by
          clear ht
          suffices ∀ (m : Nat) (f : Word → Word) (a : Word),
              iterN (m + 1) f a = f (iterN m f a) from this t' _ _
          intro m; induction m with
          | zero => intro f a; rfl
          | succ m ih => intro f a; exact ih f (f a)
        rw [hlast, hstep_pair, (hiter_spec x t').1]
        have hln : lexNext (iterN t' lexNext []) = iterN (t' + 1) lexNext [] := by
          clear ht
          suffices ∀ (m : Nat) (f : Word → Word) (a : Word),
              f (iterN m f a) = iterN (m + 1) f a from this t' lexNext []
          intro m; induction m with
          | zero => intro f a; rfl
          | succ m ih => intro f a; exact ih f (f a)
        rw [hln]
        have := iterN_lexNext_length_le ht
        dsimp only [Mscan]; omega
  have hstep_scan : ∀ acc : Word, acc.length ≤ Mscan →
      ∃ rem, evalProg (polyBound cS kS (2 * x.length + 1 + Mscan)) pScan (pairWord x acc) =
        some (scanFn (pairWord x acc), rem) := by
    intro acc hacc
    rcases hpScan (pairWord x acc) with ⟨rs, hrs⟩
    exact evalProg_mono (polyBound_mono (by rw [pairWord_length]; omega)) hrs
  rcases evalLoop_of_step_bound hstep_scan (2 ^ (B + 1)) (pairWord [] [false]) hinv_scan with
    ⟨rlS, hrlS⟩
  let Lscan := 2 ^ (B + 1) * (2 * x.length + Mscan + 2 + polyBound cS kS (2 * x.length + 1 + Mscan))
  have hinitS_ev : evalProg 3 (.const (pairWord [] [false])) x =
      some (pairWord [] [false], 0) := by
    simp [evalProg, pairWord, unary]
  let Fscan := Fdbl + 3 + Lscan + 1
  have hs1 : evalProg (Fdbl + 3 + Lscan) dblProg x =
      some (iterN (B + 1) (fun a => a ++ a) [true], (rlD + rB) + (3 + Lscan)) := by
    have := evalProg_add_fuel (3 + Lscan) hdbl_ev
    simpa only [Nat.add_assoc] using this
  have hsmin1 : min ((rlD + rB) + (3 + Lscan)) (Fdbl + 3 + Lscan) =
      (rlD + rB) + (3 + Lscan) := by
    have := evalProg_rem_le hdbl_ev; omega
  have hs2 : evalProg ((rlD + rB) + (3 + Lscan)) (.const (pairWord [] [false])) x =
      some (pairWord [] [false], (rlD + rB) + Lscan) := by
    have := evalProg_add_fuel ((rlD + rB) + Lscan) hinitS_ev
    rw [show 3 + ((rlD + rB) + Lscan) = (rlD + rB) + (3 + Lscan) by omega, Nat.zero_add] at this
    exact this
  have hsmin2 : min ((rlD + rB) + Lscan) (Fdbl + 3 + Lscan) = (rlD + rB) + Lscan := by
    have := evalProg_rem_le hdbl_ev; omega
  have hs3 : evalLoop ((rlD + rB) + Lscan) pScan x (2 ^ (B + 1)) (pairWord [] [false]) =
      some (iterN (2 ^ (B + 1)) (fun acc => scanFn (pairWord x acc)) (pairWord [] [false]),
        rlS + (rlD + rB)) := by
    have := evalProg_evalLoop_add_fuel.2 Lscan pScan x (2 ^ (B + 1)) (pairWord [] [false]) _
      rlS (rlD + rB) hrlS
    rwa [Nat.add_comm] at this
  have hscan_ev : evalProg Fscan scanProg x =
      some (iterN (2 ^ (B + 1)) (fun acc => scanFn (pairWord x acc)) (pairWord [] [false]),
        rlS + (rlD + rB)) := by
    simp only [Fscan, scanProg, evalProg, hs1, hsmin1, hs2, hsmin2, iterN_double_len, hs3]
  let scanRes := iterN (2 ^ (B + 1)) (fun acc => scanFn (pairWord x acc)) (pairWord [] [false])
  have hres_len : scanRes.length ≤ Mscan := hinv_scan (2 ^ (B + 1)) (le_refl _)
  let Ffull := Fscan + (scanRes.length + 1) + 1
  have hfull_ev : evalProg Ffull fullProg x = some ([L x], rlS + (rlD + rB)) := by
    have h1 := evalProg_add_fuel (scanRes.length + 1) hscan_ev
    change evalProg ((Fscan + (scanRes.length + 1)) + 1) (.unary .sndW scanProg) x = _
    rw [evalProg, h1]
    change (if scanRes.length + 1 ≤ rlS + (rlD + rB) + (scanRes.length + 1) then
      some (evalUnaryOp .sndW scanRes, rlS + (rlD + rB) + (scanRes.length + 1) - (scanRes.length + 1))
      else none) = _
    simp only [Nat.le_add_left, ↓reduceIte, evalUnaryOp, Nat.add_sub_cancel]
    exact congrArg (fun w => some (w, rlS + (rlD + rB))) (hiter_eq_L x)
  have hFfull_le : Ffull ≤ 2 ^ polyBound C K x.length := by
    simpa only [Ffull, Fscan, Fdbl, Fb, Ldbl, Lscan, Mdbl, Mscan, C, polyBound, N] using
      exp_scan_fuel_bound x.length B (polyBound cB kB x.length) N cB c cD kD cS kS
        scanRes.length hNpos hxN hB_le hFB_le hres_len
  exact evalProg_mono hFfull_le hfull_ev

/-! ## Section 3: Reducibilities, `IsPolyIso`, Cantor–Bernstein, and Invertible Padding -/

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`). -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time many-one equivalence (`≤_m^p`-degree equivalence). -/
def EquivM (A B : Lang) : Prop := PolyManyOneRed A B ∧ PolyManyOneRed B A

/-- One-to-one polynomial-time reduction (`A ≤_{1-1}^p B`). -/
def IsOneOnePolyRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ Function.Injective f ∧ ∀ x : Word, A x = B (f x)

/-- Strict length-increasing property for word functions (`|x| < |f x|`). -/
def IsLengthInc (f : Word → Word) : Prop := ∀ x : Word, x.length < (f x).length

/-- Polynomial honesty: input length is polynomially bounded by output length. -/
def IsHonest (f : Word → Word) : Prop :=
  ∃ c k : Nat, ∀ x : Word, x.length ≤ polyBound c k (f x).length

/-- Polynomial-time invertibility (`∃ g ∈ FP, ∀ x, g (f x) = x`). -/
def IsPolyInvertible (f : Word → Word) : Prop :=
  ∃ g : Word → Word, InFP g ∧ ∀ x : Word, g (f x) = x

/-- One-to-one, strictly length-increasing polynomial-time reduction (`A ≤_{1-li}^p B`). -/
def IsLengthIncPolyRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ Function.Injective f ∧ IsLengthInc f ∧ ∀ x : Word, A x = B (f x)

/-- Honest polynomial-time many-one reduction. -/
def IsHonestPolyRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ IsHonest f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time invertible (`1-1`) reduction (`A ≤_{1-inv}^p B`). -/
def IsPolyInvertibleRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ IsPolyInvertible f ∧ ∀ x : Word, A x = B (f x)

/-- Strictly length-increasing, `1-1`, `P`-invertible reduction (`A ≤_{1-li-inv}^p B`). -/
def IsOneOneLenIncInvRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, InFP f ∧ IsLengthInc f ∧ IsPolyInvertible f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time isomorphism (`A ≅_p B`): bijective `f ∈ FP` with `f⁻¹ ∈ FP` preserving `A`. -/
def IsPolyIso (A B : Lang) : Prop :=
  ∃ f g : Word → Word, InFP f ∧ InFP g ∧
    (∀ x : Word, g (f x) = x) ∧ (∀ y : Word, f (g y) = y) ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time paddability (`IsPaddable A`): invertible length-increasing `FP` padding
`pad : Word → Word → Word` with `FP` decoder `unpad : Word → Word × Word`. -/
def IsPaddable (A : Lang) : Prop :=
  ∃ (pad : Word → Word → Word) (unpad : Word → Word × Word),
    InFP (fun z => pad (fstWord z) (sndWord z)) ∧
    InFP (fun w => (unpad w).1) ∧
    InFP (fun w => (unpad w).2) ∧
    (∀ x y : Word, unpad (pad x y) = (x, y)) ∧
    (∀ x y : Word, x.length < (pad x y).length) ∧
    (∀ x y : Word, A (pad x y) = A x)

/-- Every strictly length-increasing function is honest (`c = 1, k = 1`). -/
theorem IsLengthInc.honest {f : Word → Word} (hf : IsLengthInc f) : IsHonest f :=
  ⟨1, 1, fun x => by have := hf x; simp [polyBound]; omega⟩

/-- Every `P`-invertible function is injective. -/
theorem IsPolyInvertible.injective {f : Word → Word} (hf : IsPolyInvertible f) :
    Function.Injective f := by
  rcases hf with ⟨g, _, hgf⟩
  intro x₁ x₂ h
  have := congrArg g h
  rwa [hgf, hgf] at this

/-- Every `P`-invertible function is honest (by the polynomial output-length bound of its inverse). -/
theorem IsPolyInvertible.honest {f : Word → Word} (hf : IsPolyInvertible f) : IsHonest f := by
  rcases hf with ⟨g, hg, hgf⟩
  rcases hg.length_bound with ⟨c, k, hlen⟩
  exact ⟨c, k, fun x => by simpa [hgf x] using hlen (f x)⟩

/-- `IsPolyInvertible` is closed under function composition. -/
theorem IsPolyInvertible.comp {f₁ f₂ : Word → Word}
    (h₁ : IsPolyInvertible f₁) (h₂ : IsPolyInvertible f₂) :
    IsPolyInvertible (fun x => f₁ (f₂ x)) := by
  rcases h₁ with ⟨g₁, hg₁, hgf₁⟩
  rcases h₂ with ⟨g₂, hg₂, hgf₂⟩
  exact ⟨fun y => g₂ (g₁ y), hg₂.comp hg₁, fun x => by dsimp only; rw [hgf₁, hgf₂]⟩

/-- Reflexivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed.refl (A : Lang) : PolyManyOneRed A A :=
  ⟨fun x => x, InFP.id, fun _ => rfl⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed.trans {A B C : Lang} (hAB : PolyManyOneRed A B) (hBC : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases hAB with ⟨f, hf, hred₁⟩
  rcases hBC with ⟨g, hg, hred₂⟩
  exact ⟨fun x => g (f x), hg.comp hf, fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- `EquivM` is an equivalence relation on languages. -/
theorem equivM_equivalence : Equivalence EquivM :=
  ⟨fun A => ⟨PolyManyOneRed.refl A, PolyManyOneRed.refl A⟩,
   fun h => ⟨h.2, h.1⟩,
   fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Reflexivity of `IsOneOnePolyRed`. -/
theorem IsOneOnePolyRed.refl (A : Lang) : IsOneOnePolyRed A A :=
  ⟨fun x => x, InFP.id, Function.injective_id, fun _ => rfl⟩

/-- Transitivity of `IsOneOnePolyRed`. -/
theorem IsOneOnePolyRed.trans {A B C : Lang}
    (hAB : IsOneOnePolyRed A B) (hBC : IsOneOnePolyRed B C) : IsOneOnePolyRed A C := by
  rcases hAB with ⟨f, hf, hinjf, hred₁⟩
  rcases hBC with ⟨g, hg, hinjg, hred₂⟩
  exact ⟨fun x => g (f x), hg.comp hf, hinjg.comp hinjf, fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- Every `1-1` polynomial-time reduction is a many-one reduction. -/
theorem IsOneOnePolyRed.to_manyOne {A B : Lang} (h : IsOneOnePolyRed A B) : PolyManyOneRed A B := by
  rcases h with ⟨f, hf, _, hred⟩
  exact ⟨f, hf, hred⟩

/-- Transitivity of `IsLengthIncPolyRed`. -/
theorem IsLengthIncPolyRed.trans {A B C : Lang}
    (hAB : IsLengthIncPolyRed A B) (hBC : IsLengthIncPolyRed B C) : IsLengthIncPolyRed A C := by
  rcases hAB with ⟨f, hf, hinjf, hlif, hred₁⟩
  rcases hBC with ⟨g, hg, hinjg, hlig, hred₂⟩
  exact ⟨fun x => g (f x), hg.comp hf, hinjg.comp hinjf,
    fun x => lt_trans (hlif x) (hlig (f x)), fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- Every `≤_{1-li}^p` reduction is a `≤_{1-1}^p` reduction. -/
theorem IsLengthIncPolyRed.to_oneOne {A B : Lang} (h : IsLengthIncPolyRed A B) :
    IsOneOnePolyRed A B := by
  rcases h with ⟨f, hf, hinj, _, hred⟩
  exact ⟨f, hf, hinj, hred⟩

/-- Every `≤_{1-li}^p` reduction is honest. -/
theorem IsLengthIncPolyRed.to_honest {A B : Lang} (h : IsLengthIncPolyRed A B) :
    IsHonestPolyRed A B := by
  rcases h with ⟨f, hf, _, hli, hred⟩
  exact ⟨f, hf, hli.honest, hred⟩

/-- Reflexivity of `IsHonestPolyRed`. -/
theorem IsHonestPolyRed.refl (A : Lang) : IsHonestPolyRed A A :=
  ⟨fun x => x, InFP.id, ⟨1, 1, fun x => by simp [polyBound]⟩, fun _ => rfl⟩

/-- Transitivity of `IsHonestPolyRed`. -/
theorem IsHonestPolyRed.trans {A B C : Lang}
    (hAB : IsHonestPolyRed A B) (hBC : IsHonestPolyRed B C) : IsHonestPolyRed A C := by
  rcases hAB with ⟨f, hf, ⟨c₁, k₁, hh₁⟩, hred₁⟩
  rcases hBC with ⟨g, hg, ⟨c₂, k₂, hh₂⟩, hred₂⟩
  refine ⟨fun x => g (f x), hg.comp hf, ⟨c₁ * (c₂ + 1) ^ k₁, k₁ * k₂, fun x => ?_⟩,
    fun x => (hred₁ x).trans (hred₂ (f x))⟩
  exact le_trans (hh₁ x) (le_trans (polyBound_mono (hh₂ (f x))) (polyBound_comp_le c₁ k₁ c₂ k₂ _))

/-- Every honest reduction is a many-one reduction. -/
theorem IsHonestPolyRed.to_manyOne {A B : Lang} (h : IsHonestPolyRed A B) : PolyManyOneRed A B := by
  rcases h with ⟨f, hf, _, hred⟩
  exact ⟨f, hf, hred⟩

/-- Reflexivity of `IsPolyInvertibleRed`. -/
theorem IsPolyInvertibleRed.refl (A : Lang) : IsPolyInvertibleRed A A :=
  ⟨fun x => x, InFP.id, ⟨fun x => x, InFP.id, fun _ => rfl⟩, fun _ => rfl⟩

/-- Transitivity of `IsPolyInvertibleRed`. -/
theorem IsPolyInvertibleRed.trans {A B C : Lang}
    (hAB : IsPolyInvertibleRed A B) (hBC : IsPolyInvertibleRed B C) : IsPolyInvertibleRed A C := by
  rcases hAB with ⟨f, hf, hinvf, hred₁⟩
  rcases hBC with ⟨g, hg, hinvg, hred₂⟩
  exact ⟨fun x => g (f x), hg.comp hf, hinvg.comp hinvf, fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- Every `≤_{1-inv}^p` reduction is `1-1`. -/
theorem IsPolyInvertibleRed.to_oneOne {A B : Lang} (h : IsPolyInvertibleRed A B) :
    IsOneOnePolyRed A B := by
  rcases h with ⟨f, hf, hinv, hred⟩
  exact ⟨f, hf, hinv.injective, hred⟩

/-- Every `≤_{1-inv}^p` reduction is honest. -/
theorem IsPolyInvertibleRed.to_honest {A B : Lang} (h : IsPolyInvertibleRed A B) :
    IsHonestPolyRed A B := by
  rcases h with ⟨f, hf, hinv, hred⟩
  exact ⟨f, hf, hinv.honest, hred⟩

/-- Transitivity of `IsOneOneLenIncInvRed`. -/
theorem IsOneOneLenIncInvRed.trans {A B C : Lang}
    (hAB : IsOneOneLenIncInvRed A B) (hBC : IsOneOneLenIncInvRed B C) :
    IsOneOneLenIncInvRed A C := by
  rcases hAB with ⟨f, hf, hlif, hinvf, hred₁⟩
  rcases hBC with ⟨g, hg, hlig, hinvg, hred₂⟩
  exact ⟨fun x => g (f x), hg.comp hf, fun x => lt_trans (hlif x) (hlig (f x)),
    hinvg.comp hinvf, fun x => (hred₁ x).trans (hred₂ (f x))⟩

/-- Every `≤_{1-li-inv}^p` reduction is a `≤_{1-li}^p` reduction. -/
theorem IsOneOneLenIncInvRed.to_lengthInc {A B : Lang} (h : IsOneOneLenIncInvRed A B) :
    IsLengthIncPolyRed A B := by
  rcases h with ⟨f, hf, hli, hinv, hred⟩
  exact ⟨f, hf, hinv.injective, hli, hred⟩

/-- Every `≤_{1-li-inv}^p` reduction is a `≤_{1-inv}^p` reduction. -/
theorem IsOneOneLenIncInvRed.to_polyInv {A B : Lang} (h : IsOneOneLenIncInvRed A B) :
    IsPolyInvertibleRed A B := by
  rcases h with ⟨f, hf, _, hinv, hred⟩
  exact ⟨f, hf, hinv, hred⟩

/-- Reflexivity of `IsPolyIso`. -/
theorem IsPolyIso.refl (A : Lang) : IsPolyIso A A :=
  ⟨fun x => x, fun x => x, InFP.id, InFP.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Symmetry of `IsPolyIso`. -/
theorem IsPolyIso.symm {A B : Lang} (h : IsPolyIso A B) : IsPolyIso B A := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  exact ⟨g, f, hg, hf, hfg, hgf, fun y => by rw [hred (g y), hfg y]⟩

/-- Transitivity of `IsPolyIso`. -/
theorem IsPolyIso.trans {A B C : Lang} (hAB : IsPolyIso A B) (hBC : IsPolyIso B C) :
    IsPolyIso A C := by
  rcases hAB with ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁, hred₁⟩
  rcases hBC with ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂, hred₂⟩
  exact ⟨fun x => f₂ (f₁ x), fun z => g₁ (g₂ z), hf₂.comp hf₁, hg₁.comp hg₂,
    fun x => by dsimp only; rw [hgf₂, hgf₁], fun z => by dsimp only; rw [hfg₁, hfg₂],
    fun x => (hred₁ x).trans (hred₂ (f₁ x))⟩

/-- `IsPolyIso` is an equivalence relation on languages. -/
theorem isPolyIso_equivalence : Equivalence IsPolyIso :=
  ⟨IsPolyIso.refl, IsPolyIso.symm, IsPolyIso.trans⟩

/-- `IsPolyIso` refines `≤_m^p`-degree equivalence `EquivM`. -/
theorem IsPolyIso.to_equivM {A B : Lang} (h : IsPolyIso A B) : EquivM A B := by
  rcases h with ⟨f, g, hf, hg, _, hfg, hred⟩
  exact ⟨⟨f, hf, hred⟩, ⟨g, hg, fun y => by rw [hred (g y), hfg y]⟩⟩

/-- Every `P`-isomorphism is a `P`-invertible reduction in both directions. -/
theorem IsPolyIso.to_polyInvRed {A B : Lang} (h : IsPolyIso A B) :
    IsPolyInvertibleRed A B ∧ IsPolyInvertibleRed B A := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  exact ⟨⟨f, hf, ⟨g, hg, hgf⟩, hred⟩,
    ⟨g, hg, ⟨f, hf, hfg⟩, fun y => by rw [hred (g y), hfg y]⟩⟩

/-- Every `P`-isomorphism preserves `InP`. -/
theorem IsPolyIso.preserves_inP {A B : Lang} (h : IsPolyIso A B) (hB : InP B) : InP A := by
  rcases h with ⟨f, _, hf, _, _, _, hred⟩
  exact (hB.comp_fp hf).congr fun x => (hred x).symm

/-! ### Berman–Hartmanis Cantor–Bernstein Isomorphism Theorem -/

section CantorBernstein

/-- Single backward-chain step in Cantor–Bernstein: state is `pairWord cur [onB, stopped]`,
where `onB = false` indicates the `A`-side and `onB = true` indicates the `B`-side. -/
def cbChainStep (f fInv g gInv : Word → Word) (acc : Word) : Word :=
  let cur := fstWord acc
  let flags := sndWord acc
  let onB := isTrueHead flags
  let stopped := isTrueHead flags.tail
  if stopped then acc
  else if onB then
    if f (fInv cur) == cur then pairWord (fInv cur) [false, false]
    else pairWord cur [true, true]
  else
    if g (gInv cur) == cur then pairWord (gInv cur) [true, false]
    else pairWord cur [false, true]

/-- Well-founded backward-chain origin starting on side `onB` (`false` = originates on `A`,
`true` = originates on `B`). -/
def cbOrigin (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g) : Word → Bool → Bool
  | w, false =>
      if h : g (gInv w) = w then
        have : (gInv w).length < w.length := by
          have := hg_li (gInv w); rwa [h] at this
        cbOrigin f fInv g gInv hf_li hg_li (gInv w) true
      else false
  | w, true =>
      if h : f (fInv w) = w then
        have : (fInv w).length < w.length := by
          have := hf_li (fInv w); rwa [h] at this
        cbOrigin f fInv g gInv hf_li hg_li (fInv w) false
      else true
termination_by w _ => w.length

private theorem cbOrigin_f (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g)
    (hfg_inv : ∀ x, fInv (f x) = x) (x : Word) :
    cbOrigin f fInv g gInv hf_li hg_li (f x) true =
      cbOrigin f fInv g gInv hf_li hg_li x false := by
  conv_lhs => unfold cbOrigin
  simp [hfg_inv]

private theorem cbOrigin_g (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g)
    (hgf_inv : ∀ y, gInv (g y) = y) (y : Word) :
    cbOrigin f fInv g gInv hf_li hg_li (g y) false =
      cbOrigin f fInv g gInv hf_li hg_li y true := by
  conv_lhs => unfold cbOrigin
  simp [hgf_inv]

private theorem cbOrigin_false_eq_true (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g) {x : Word}
    (h : cbOrigin f fInv g gInv hf_li hg_li x false = true) :
    g (gInv x) = x ∧ cbOrigin f fInv g gInv hf_li hg_li (gInv x) true = true := by
  unfold cbOrigin at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

private theorem cbOrigin_true_eq_false (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g) {y : Word}
    (h : cbOrigin f fInv g gInv hf_li hg_li y true = false) :
    f (fInv y) = y ∧ cbOrigin f fInv g gInv hf_li hg_li (fInv y) false = false := by
  unfold cbOrigin at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

private theorem cbChainStep_stopped (f fInv g gInv : Word → Word) (cur : Word) (onB : Bool) :
    cbChainStep f fInv g gInv (pairWord cur [onB, true]) = pairWord cur [onB, true] := by
  simp [cbChainStep]

private theorem iterN_cbChainStep_stopped (f fInv g gInv : Word → Word)
    (n : Nat) (cur : Word) (onB : Bool) :
    iterN n (cbChainStep f fInv g gInv) (pairWord cur [onB, true]) = pairWord cur [onB, true] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterN, cbChainStep_stopped, ih]

/-- Exact termination and correctness of `iterN n (cbChainStep ...)` whenever `w.length < n`. -/
private theorem iterN_cbChainStep_correct (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g) :
    ∀ (n : Nat) (w : Word) (onB : Bool), w.length < n →
      sndWord (iterN n (cbChainStep f fInv g gInv) (pairWord w [onB, false])) =
        [cbOrigin f fInv g gInv hf_li hg_li w onB, true] := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro w onB hlt
      simp only [iterN]
      cases onB with
      | false =>
          by_cases hg : g (gInv w) = w
          · have hstep : cbChainStep f fInv g gInv (pairWord w [false, false]) =
                pairWord (gInv w) [true, false] := by
              simp [cbChainStep, hg]
            have hdec : (gInv w).length < w.length := by have := hg_li (gInv w); rwa [hg] at this
            rw [hstep, ih (gInv w) true (by omega)]
            conv_rhs => unfold cbOrigin
            simp [hg]
          · have hstep : cbChainStep f fInv g gInv (pairWord w [false, false]) =
                pairWord w [false, true] := by
              have hbeq : (g (gInv w) == w) = false := beq_false_of_ne hg
              simp [cbChainStep, hbeq]
            rw [hstep, iterN_cbChainStep_stopped, sndWord_pairWord]
            conv_rhs => unfold cbOrigin
            simp [hg]
      | true =>
          by_cases hf : f (fInv w) = w
          · have hstep : cbChainStep f fInv g gInv (pairWord w [true, false]) =
                pairWord (fInv w) [false, false] := by
              simp [cbChainStep, hf]
            have hdec : (fInv w).length < w.length := by have := hf_li (fInv w); rwa [hf] at this
            rw [hstep, ih (fInv w) false (by omega)]
            conv_rhs => unfold cbOrigin
            simp [hf]
          · have hstep : cbChainStep f fInv g gInv (pairWord w [true, false]) =
                pairWord w [true, true] := by
              have hbeq : (f (fInv w) == w) = false := beq_false_of_ne hf
              simp [cbChainStep, hbeq]
            rw [hstep, iterN_cbChainStep_stopped, sndWord_pairWord]
            conv_rhs => unfold cbOrigin
            simp [hf]

/-- Accumulator length invariant during Cantor–Bernstein backward-chain stepping: `cur.length`
never increases, so the paired state stays bounded by `2 * w.length + 3`. -/
private theorem iterN_cbChainStep_length_le (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g) :
    ∀ (t : Nat) (w : Word) (onB stopped : Bool),
      (iterN t (cbChainStep f fInv g gInv) (pairWord w [onB, stopped])).length ≤ 2 * w.length + 3 := by
  intro t
  induction t with
  | zero => intro w onB stopped; simp [iterN]
  | succ t ih =>
      intro w onB stopped
      simp only [iterN]
      cases stopped with
      | true =>
          rw [cbChainStep_stopped]
          exact ih w onB true
      | false =>
          cases onB with
          | false =>
              by_cases hg : g (gInv w) = w
              · have hstep : cbChainStep f fInv g gInv (pairWord w [false, false]) =
                    pairWord (gInv w) [true, false] := by simp [cbChainStep, hg]
                have hdec : (gInv w).length < w.length := by have := hg_li (gInv w); rwa [hg] at this
                rw [hstep]
                exact le_trans (ih (gInv w) true false) (by omega)
              · have hstep : cbChainStep f fInv g gInv (pairWord w [false, false]) =
                    pairWord w [false, true] := by
                  have hbeq : (g (gInv w) == w) = false := beq_false_of_ne hg
                  simp [cbChainStep, hbeq]
                rw [hstep]
                exact ih w false true
          | true =>
              by_cases hf : f (fInv w) = w
              · have hstep : cbChainStep f fInv g gInv (pairWord w [true, false]) =
                    pairWord (fInv w) [false, false] := by simp [cbChainStep, hf]
                have hdec : (fInv w).length < w.length := by have := hf_li (fInv w); rwa [hf] at this
                rw [hstep]
                exact le_trans (ih (fInv w) false false) (by omega)
              · have hstep : cbChainStep f fInv g gInv (pairWord w [true, false]) =
                    pairWord w [true, true] := by
                  have hbeq : (f (fInv w) == w) = false := beq_false_of_ne hf
                  simp [cbChainStep, hbeq]
                rw [hstep]
                exact ih w true true

private theorem cbChainStep_inFP (f fInv g gInv : Word → Word)
    (hf : InFP f) (hfI : InFP fInv) (hg : InFP g) (hgI : InFP gInv) :
    InFP (cbChainStep f fInv g gInv) := by
  have hcur := InFP.fst InFP.id
  have hflags := InFP.snd InFP.id
  have hstopped := InFP.tail hflags
  have hcheckF := InFP.eqWord (hf.comp (hfI.comp hcur)) hcur
  have hcheckG := InFP.eqWord (hg.comp (hgI.comp hcur)) hcur
  have hbranchB := InFP.ite hcheckF
    (InFP.pair (hfI.comp hcur) (InFP.const [false, false]))
    (InFP.pair hcur (InFP.const [true, true]))
  have hbranchA := InFP.ite hcheckG
    (InFP.pair (hgI.comp hcur) (InFP.const [true, false]))
    (InFP.pair hcur (InFP.const [false, true]))
  exact (InFP.ite hstopped InFP.id (InFP.ite hflags hbranchB hbranchA)).congr fun acc => by
    unfold cbChainStep
    dsimp only
    cases isTrueHead (sndWord acc).tail <;> cases isTrueHead (sndWord acc) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, isTrueHead_singleton]

private theorem cbOrigin_inP (f fInv g gInv : Word → Word)
    (hf_li : IsLengthInc f) (hg_li : IsLengthInc g)
    (hf : InFP f) (hfI : InFP fInv) (hg : InFP g) (hgI : InFP gInv)
    (onB : Bool) : InP (fun w => cbOrigin f fInv g gInv hf_li hg_li w onB) := by
  have hstep : InFP (fun z => cbChainStep f fInv g gInv (sndWord z)) :=
    (cbChainStep_inFP f fInv g gInv hf hfI hg hgI).comp (InFP.snd InFP.id)
  have hloop := InFP.boundedLoop
    (InFP.consBit true InFP.id)
    (InFP.pair InFP.id (InFP.const [onB, false]))
    hstep 3 1 (fun x t _ => by
      have heq : iterN t (fun acc => cbChainStep f fInv g gInv (sndWord (pairWord x acc)))
          (pairWord x [onB, false]) =
          iterN t (cbChainStep f fInv g gInv) (pairWord x [onB, false]) := by
        suffices ∀ (t : Nat) (acc : Word),
            iterN t (fun a => cbChainStep f fInv g gInv (sndWord (pairWord x a))) acc =
            iterN t (cbChainStep f fInv g gInv) acc from this t _
        intro t; induction t with
        | zero => intro acc; rfl
        | succ t _ => intro acc; simp only [iterN, sndWord_pairWord]
      rw [heq]
      have hlen := iterN_cbChainStep_length_le f fInv g gInv hf_li hg_li t x onB false
      simp only [polyBound, Nat.pow_one]
      omega)
  have hhead := InFP.unary .headBit (InFP.snd hloop)
  exact hhead.congr fun x => by
    have heq : iterN (true :: x).length
        (fun acc => cbChainStep f fInv g gInv (sndWord (pairWord x acc)))
        (pairWord x [onB, false]) =
        iterN (x.length + 1) (cbChainStep f fInv g gInv) (pairWord x [onB, false]) := by
      simp only [List.length_cons]
      suffices ∀ (t : Nat) (acc : Word),
          iterN t (fun a => cbChainStep f fInv g gInv (sndWord (pairWord x a))) acc =
          iterN t (cbChainStep f fInv g gInv) acc from this (x.length + 1) _
      intro t; induction t with
      | zero => intro acc; rfl
      | succ t _ => intro acc; simp only [iterN, sndWord_pairWord]
    dsimp only [evalUnaryOp]
    rw [heq, iterN_cbChainStep_correct f fInv g gInv hf_li hg_li (x.length + 1) x onB (Nat.lt_succ_self _)]

end CantorBernstein

/-- **Berman–Hartmanis Cantor–Bernstein Theorem (`my85_cantor_bernstein_poly_iso`):**
If `A ≤_{1-li-inv}^p B` and `B ≤_{1-li-inv}^p A`, then `A ≅_p B` via an explicit polynomial-time
alternating backward-chain parity bijection. -/
theorem my85_cantor_bernstein_poly_iso {A B : Lang}
    (hAB : IsOneOneLenIncInvRed A B) (hBA : IsOneOneLenIncInvRed B A) :
    IsPolyIso A B := by
  rcases hAB with ⟨f, hf, hfli, ⟨fInv, hfI, hfg_inv⟩, hredA⟩
  rcases hBA with ⟨g, hg, hgli, ⟨gInv, hgI, hgf_inv⟩, hredB⟩
  let origA : Word → Bool := fun x => cbOrigin f fInv g gInv hfli hgli x false
  let origB : Word → Bool := fun y => cbOrigin f fInv g gInv hfli hgli y true
  have horigA_P : InP origA := cbOrigin_inP f fInv g gInv hfli hgli hf hfI hg hgI false
  have horigB_P : InP origB := cbOrigin_inP f fInv g gInv hfli hgli hf hfI hg hgI true
  let h : Word → Word := fun x => if origA x then gInv x else f x
  let hInv : Word → Word := fun y => if origB y then g y else fInv y
  have hh_FP : InFP h := (InFP.ite horigA_P hgI hf).congr fun x => by
    simp only [h, isTrueHead_singleton]
  have hhInv_FP : InFP hInv := (InFP.ite horigB_P hg hfI).congr fun y => by
    simp only [hInv, isTrueHead_singleton]
  refine ⟨h, hInv, hh_FP, hhInv_FP, ?_, ?_, ?_⟩
  · intro x
    cases hx : origA x with
    | true =>
        have ⟨hgg, hob⟩ := cbOrigin_false_eq_true f fInv g gInv hfli hgli hx
        have hob' : origB (gInv x) = true := hob
        simp [h, hInv, hx, hob', hgg]
    | false =>
        have hob : origB (f x) = false := by
          dsimp only [origB]
          rw [cbOrigin_f f fInv g gInv hfli hgli hfg_inv x]
          exact hx
        simp [h, hInv, hx, hob, hfg_inv]
  · intro y
    cases hy : origB y with
    | true =>
        have hoa : origA (g y) = true := by
          dsimp only [origA]
          rw [cbOrigin_g f fInv g gInv hfli hgli hgf_inv y]
          exact hy
        simp [h, hInv, hy, hoa, hgf_inv]
    | false =>
        have ⟨hff, hoa⟩ := cbOrigin_true_eq_false f fInv g gInv hfli hgli hy
        have hoa' : origA (fInv y) = false := hoa
        simp [h, hInv, hy, hoa', hff]
  · intro x
    cases hx : origA x with
    | true =>
        have ⟨hgg, _⟩ := cbOrigin_false_eq_true f fInv g gInv hfli hgli hx
        simp only [h, hx, ↓reduceIte]
        rw [hredB (gInv x), hgg]
    | false =>
        simp only [h, hx, Bool.false_eq_true, ↓reduceIte]
        exact hredA x

/-! ### Invertible-Padding Upgrade, Collapse, and Cylinder Characterization -/

/-- **Invertible-Padding Upgrade (`my85_paddable_upgrade_manyOne`):**
If `A` is `P`-paddable and `B ≤_m^p A`, then `B ≤_{1-li-inv}^p A`. -/
theorem my85_paddable_upgrade_manyOne {A B : Lang}
    (hA : IsPaddable A) (hred : PolyManyOneRed B A) :
    IsOneOneLenIncInvRed B A := by
  rcases hA with ⟨pad, unpad, hpadFP, _, hunpad2FP, hunpad_pad, _, hpad_mem⟩
  rcases hred with ⟨f, hfFP, hredBA⟩
  rcases hunpad2FP.length_bound with ⟨c, k, hlen_unpad2⟩
  let tag : Word → Word := fun x => pairWord x (List.replicate (polyBound c k x.length) true)
  let h : Word → Word := fun x => pad (f x) (tag x)
  let hInv : Word → Word := fun w => fstWord (unpad w).2
  have htagFP : InFP tag := InFP.pair InFP.id (InFP.polyLen c k)
  have hhFP : InFP h := hpadFP.comp (InFP.pair hfFP htagFP) |>.congr fun x => by simp [h]
  have hhInvFP : InFP hInv := InFP.fst hunpad2FP
  refine ⟨h, hhFP, ?_, ⟨hInv, hhInvFP, ?_⟩, ?_⟩
  · intro x
    by_contra hle
    have hle' : (h x).length ≤ x.length := by omega
    have h1 : (tag x).length = ((unpad (h x)).2).length := by
      simp [h, hunpad_pad]
    have h2 : ((unpad (h x)).2).length ≤ polyBound c k (h x).length := hlen_unpad2 (h x)
    have h3 : polyBound c k (h x).length ≤ polyBound c k x.length := polyBound_mono hle'
    have h4 : polyBound c k x.length < (tag x).length := by
      simp only [tag, pairWord_length, List.length_replicate]
      omega
    omega
  · intro x
    simp [h, hInv, tag, hunpad_pad]
  · intro x
    rw [hredBA x, hpad_mem]

/-- **Invertible-Padding Collapse (`my85_paddable_equivalences`):**
For every `P`-paddable set `A`:
1. Every `B ≤_m^p A` upgrades to a `1-1`, strictly length-increasing, `P`-invertible reduction
   `B ≤_{1-li-inv}^p A`;
2. Any two `P`-paddable sets in the same `≤_m^p`-degree are `P`-isomorphic (`A ≅_p B`). -/
theorem my85_paddable_equivalences {A : Lang} (hA : IsPaddable A) :
    (∀ B : Lang, PolyManyOneRed B A → IsOneOneLenIncInvRed B A) ∧
    (∀ B : Lang, IsPaddable B → EquivM A B → IsPolyIso A B) :=
  ⟨fun _ hBA => my85_paddable_upgrade_manyOne hA hBA,
   fun _ hB hEq => my85_cantor_bernstein_poly_iso
     (my85_paddable_upgrade_manyOne hB hEq.1)
     (my85_paddable_upgrade_manyOne hA hEq.2)⟩

/-- Standard cylinder of a language `A`: `cyl A w := A (fstWord w)`. -/
def cyl (A : Lang) : Lang := fun w => A (fstWord w)

/-- Every cylinder `cyl A` is `P`-paddable via `pairWord` / `unpairWord`. -/
theorem cyl_paddable (A : Lang) : IsPaddable (cyl A) := by
  refine ⟨fun x y => pairWord (fstWord x) (pairWord x y),
    fun w => unpairWord (sndWord w), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (InFP.pair (InFP.fst (InFP.fst InFP.id))
      (InFP.pair (InFP.fst InFP.id) (InFP.snd InFP.id))).congr fun z => by simp
  · exact InFP.fst (InFP.snd InFP.id)
  · exact InFP.snd (InFP.snd InFP.id)
  · intro x y
    simp
  · intro x y
    simp only [pairWord_length]
    omega
  · intro x y
    simp [cyl]

/-- Every language `A` is `≤_m^p`-equivalent to its cylinder `cyl A`. -/
theorem cyl_equivM (A : Lang) : EquivM A (cyl A) :=
  ⟨⟨fun x => pairWord x [], InFP.pair InFP.id (InFP.const []), fun x => by simp [cyl]⟩,
   ⟨fstWord, InFP.fst InFP.id, fun _ => rfl⟩⟩

/-- `P`-paddability is preserved by `P`-isomorphism. -/
theorem IsPolyIso.preserves_paddable {A B : Lang} (hIso : IsPolyIso A B) (hB : IsPaddable B) :
    IsPaddable A := by
  rcases hIso with ⟨f, g, hf, hg, hgf, hfg, hred⟩
  rcases hB with ⟨padB, unpadB, hpadB, hunpadB1, hunpadB2, hunpad_padB, _, hpadB_mem⟩
  rcases hf.length_bound with ⟨cf, kf, hlen_f⟩
  rcases hunpadB2.length_bound with ⟨cu, ku, hlen_u2⟩
  let tag : Word → Word → Word := fun x y =>
    pairWord y (List.replicate (polyBound cu ku (polyBound cf kf x.length)) true)
  let padA : Word → Word → Word := fun x y => g (padB (f x) (tag x y))
  let unpadA : Word → Word × Word := fun w =>
    (g (unpadB (f w)).1, fstWord (unpadB (f w)).2)
  have hpadA_FP : InFP (fun z => padA (fstWord z) (sndWord z)) := by
    have hfx := hf.comp (InFP.fst InFP.id)
    have htag := InFP.pair (InFP.snd InFP.id)
      ((InFP.polyLen cu ku).comp ((InFP.polyLen cf kf).comp (InFP.fst InFP.id)))
    have hpair := InFP.pair hfx htag
    exact (hg.comp (hpadB.comp hpair)).congr fun z => by
      simp [padA, tag, List.length_replicate]
  have hunpadA1_FP : InFP (fun w => (unpadA w).1) := hg.comp (hunpadB1.comp hf)
  have hunpadA2_FP : InFP (fun w => (unpadA w).2) := InFP.fst (hunpadB2.comp hf)
  refine ⟨padA, unpadA, hpadA_FP, hunpadA1_FP, hunpadA2_FP, ?_, ?_, ?_⟩
  · intro x y
    simp [padA, unpadA, tag, hfg, hunpad_padB, hgf]
  · intro x y
    by_contra hle
    have hle' : (padA x y).length ≤ x.length := by omega
    have h1 : (padB (f x) (tag x y)).length ≤ polyBound cf kf x.length := by
      have hfpa : f (padA x y) = padB (f x) (tag x y) := by simp [padA, hfg]
      rw [← hfpa]
      exact le_trans (hlen_f (padA x y)) (polyBound_mono hle')
    have h2 : (tag x y).length ≤ polyBound cu ku (padB (f x) (tag x y)).length := by
      simpa [hunpad_padB] using hlen_u2 (padB (f x) (tag x y))
    have h3 : polyBound cu ku (padB (f x) (tag x y)).length ≤
        polyBound cu ku (polyBound cf kf x.length) := polyBound_mono h1
    have h4 : polyBound cu ku (polyBound cf kf x.length) < (tag x y).length := by
      simp only [tag, pairWord_length, List.length_replicate]
      omega
    omega
  · intro x y
    rw [hred (padA x y)]
    simp only [padA, hfg, hpadB_mem]
    exact (hred x).symm

/-- **Cylinder Characterization of `P`-Paddability (`isPaddable_iff_polyIso_cyl`):**
A language `A` is `P`-paddable if and only if `A ≅_p cyl A`. -/
theorem isPaddable_iff_polyIso_cyl (A : Lang) : IsPaddable A ↔ IsPolyIso A (cyl A) :=
  ⟨fun hA => (my85_paddable_equivalences hA).2 (cyl A) (cyl_paddable A) (cyl_equivM A),
   fun hIso => hIso.preserves_paddable (cyl_paddable A)⟩

end PNP.MY85PolyIsoAndHonestRedCore
