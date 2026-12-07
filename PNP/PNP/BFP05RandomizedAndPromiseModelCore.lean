/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clocked Randomized, Promise, and Advice Complexity Models (Buhrman–Fortnow–Pavan 2005)

This module establishes the clocked computational model, exact rational probability amplification
engine, complexity classes, and Adleman's non-uniform derandomization theorem (`BPP ⊆ P/poly`)
supporting the formalization of Harry Buhrman, Lance Fortnow, and Aduri Pavan, *"Some Results on
Derandomization"* (*Theory of Computing Systems* 38(2):211–227, 2005,
`doi:10.1007/s00224-004-1194-y`; conference version in *20th STACS 2003*, LNCS 2607, pp. 212–222,
`doi:10.1007/3-540-36494-3_20`).

## Main Contents

1. **Binary Words, Pairing, Unary Padding, and Coin Bijections (`Section 1`):**
   - Self-delimiting linear-overhead pairing (`pairWord`, `unpairWord`) and right-delimited unary
     padding (`encodePad`, `decodePad`) with exact round-trip and injectivity theorems.
   - Canonical binary encoding of `Fin (2 ^ m)` (`natToBits`, `bitsToNat`), prefix truncation
     (`truncCoins`), product-space coin splitting (`splitCoinsEquiv`), and exact counting
     invariance (`card_filter_truncCoins`).
2. **Polynomial and Exponential Resource Bounds (`Section 2`):**
   - `PolyBound` (`coeff * (n + 1) ^ deg`) closed under addition, multiplication, and composition.
   - `ExpBound` (`2 ^ exponent.eval n`) closed under polynomial composition and dominating every
     `PolyBound`.
3. **Concrete `CNF` Formulas and Word Encoding (`Section 3`):**
   - `Lit`, `Clause`, `SizedCNF`, deterministic evaluator `evalCNF`, self-delimiting word encoding
     (`encodeCNF`, `decodeCNF`), and the concrete decision language `cnfSATLang`.
4. **Clocked Uniform Word-Program Model (`Section 4`):**
   - Concrete finitary `WordProg` AST with executable semantics `WordProg.eval` and structurally
     defined intrinsic step cost `WordProg.steps`, exact `acceptCount` and rational `accProb`,
     unused-coin invariance (`accProb_truncCoins`), exponential padding cost lower bound
     (`padExpCall_steps_ge_exp`), and diagonalization non-triviality (`exists_language_not_inP`).
5. **Randomized, Promise, Interactive, Exponential, and Advice Classes (`Section 5`):**
   - `InP`, `InRP`, `InCoRP`, `InLasVegasZPP`, `InZPP`, `InBPP`, `InPromiseP`, `InPromiseBPP`,
     `PromiseBPPInPromiseP`, `InNP`, `InCoNP`, `InMA`, `InTotalGapMA`, `InEXP`, `InRPEXP`,
     `InCoRPEXP`, `InZPEXP`, `InBPEXP`, and `InPPoly`, together with `cnfSATLang_inNP`.
6. **Exact Rational Amplification Engine (`Section 6`):**
   - Exact `OR`-amplification (`orRepeat_accProb`) and `AND`-amplification (`andRepeat_accProb`).
   - Purely rational moment-generating-function Chernoff bound for odd-trial majority amplification
     (`majRepeat_accProb_le` and `majRepeat_accProb_ge`) driving two-sided error below
     `(2 / 3) * (8 / 9) ^ k < (1 / 2) ^ s` in `12 * s + 1` independent trials.
7. **Fundamental Lattice Inclusions and Adleman's Theorem (`Section 7`):**
   - Lattice inclusions `P ⊆ ZPP ⊆ RP, co-RP ⊆ BPP`, `RP ⊆ NP`, `NP ⊆ TotalGapMA ⊆ MA`,
     complement closures, exponential-class inclusions, and Adleman's theorem
     `bfp05_bpp_subset_ppoly : InBPP L → InPPoly L`.
-/

namespace PNP

namespace BFP05RandomizedAndPromiseModelCore

open scoped BigOperators

/-! ## Section 1: Binary Words, Pairing, Unary Padding, and Coin Bijections -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Total Boolean decision language over binary words. -/
abbrev Language := Word → Bool

/-- Complement of a decision language `L`. -/
def complLang (L : Language) : Language := fun x => !L x

/-- A promise problem consists of disjoint `yes` and `no` instance sets over binary words. -/
structure PromiseProblem where
  -- Set of YES instances.
  yes : Word → Prop
  -- Set of NO instances.
  no : Word → Prop
  -- Disjointness between YES and NO instances.
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- A total Boolean function `D` solves (separates) promise problem `P` if it agrees with `P`
on every promised instance while remaining unconstrained outside `P.yes ∪ P.no`. -/
def SolvesPromise (D : Word → Bool) (P : PromiseProblem) : Prop :=
  (∀ x, P.yes x → D x = true) ∧ (∀ x, P.no x → D x = false)

/-- View a total language `L` as a total promise problem with no gap region. -/
def languageToPromise (L : Language) : PromiseProblem where
  yes := fun x => L x = true
  no := fun x => L x = false
  disjoint := fun _ ⟨ht, hf⟩ => Bool.noConfusion (ht.symm.trans hf)

/-- Bit-doubling encoder used for self-delimiting word pairing: maps each bit `b` to `b, b`. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

/-- Exact length of `doubleBits w`: `2 * w.length`. -/
theorem doubleBits_length (w : Word) : (doubleBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [doubleBits, ih]; omega

/-- Self-delimiting linear-overhead pairing of two words: doubles `a`, inserts the delimiter
`[false, true]`, and appends `b`. -/
def pairWord (a b : Word) : Word :=
  doubleBits a ++ [false, true] ++ b

/-- Exact length of `pairWord a b`: `2 * a.length + 2 + b.length`. -/
theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 2 + b.length := by
  simp [pairWord, doubleBits_length]; omega

/-- Left component bound: `a.length ≤ (pairWord a b).length`. -/
theorem fst_le_pairWord_length (a b : Word) : a.length ≤ (pairWord a b).length := by
  rw [pairWord_length]; omega

/-- Right component bound: `b.length ≤ (pairWord a b).length`. -/
theorem snd_le_pairWord_length (a b : Word) : b.length ≤ (pairWord a b).length := by
  rw [pairWord_length]; omega

/-- Partial inverse of `pairWord`, recovering `(a, b)` whenever the input is a valid pair. -/
def unpairWord : Word → Option (Word × Word)
  | false :: false :: rest =>
      (unpairWord rest).map fun p => (false :: p.1, p.2)
  | true :: true :: rest =>
      (unpairWord rest).map fun p => (true :: p.1, p.2)
  | false :: true :: rest => some ([], rest)
  | _ => none

/-- Exact left inverse: `unpairWord (pairWord a b) = some (a, b)`. -/
@[simp] theorem unpairWord_pairWord (a b : Word) :
    unpairWord (pairWord a b) = some (a, b) := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    · change (unpairWord (pairWord tl b)).map (fun p => (false :: p.1, p.2)) = _
      rw [ih]; rfl
    · change (unpairWord (pairWord tl b)).map (fun p => (true :: p.1, p.2)) = _
      rw [ih]; rfl

/-- Injectivity of `pairWord` on both coordinates. -/
theorem pairWord_injective {a₁ b₁ a₂ b₂ : Word}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hu
  exact hu

/-- Soundness of `unpairWord`: whenever `unpairWord z = some (a, b)`, `z = pairWord a b`. -/
theorem unpairWord_sound : ∀ (z : Word) (a b : Word),
    unpairWord z = some (a, b) → z = pairWord a b
  | [], _, _, h => by simp [unpairWord] at h
  | [_], _, _, h => by simp [unpairWord] at h
  | false :: false :: rest, a, b, h => by
    simp only [unpairWord, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨a', b'⟩, hrec, hpair⟩
    injection hpair with ha hb
    subst ha hb
    have hsub := unpairWord_sound rest a' b' hrec
    simpa [pairWord, doubleBits] using congrArg (fun r => false :: false :: r) hsub
  | true :: true :: rest, a, b, h => by
    simp only [unpairWord, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨a', b'⟩, hrec, hpair⟩
    injection hpair with ha hb
    subst ha hb
    have hsub := unpairWord_sound rest a' b' hrec
    simpa [pairWord, doubleBits] using congrArg (fun r => true :: true :: r) hsub
  | false :: true :: rest, a, b, h => by
    simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: false :: _, _, _, h => by simp [unpairWord] at h

/-- Component length bounds from `unpairWord z = some (a, b)`. -/
theorem unpairWord_length_le {z a b : Word} (h : unpairWord z = some (a, b)) :
    a.length ≤ z.length ∧ b.length ≤ z.length := by
  have hz := unpairWord_sound z a b h
  rw [hz]
  exact ⟨fst_le_pairWord_length a b, snd_le_pairWord_length a b⟩

/-- Right-delimited unary padding encoding `⟨x, 1^m⟩ = x ++ [false] ++ 1^m`.
Because the trailing block contains only `true`, scanning from the right to the first `false`
uniquely recovers both `x` and `m`. -/
def encodePad (x : Word) (m : Nat) : Word :=
  x ++ [false] ++ List.replicate m true

/-- Exact length of `encodePad x m`. -/
theorem encodePad_length (x : Word) (m : Nat) :
    (encodePad x m).length = x.length + 1 + m := by
  simp [encodePad]; omega

/-- Auxiliary right-to-left parser counting leading `true` bits before the first `false`. -/
def stripLeadingTrues : Word → Nat → Option (Word × Nat)
  | true :: rest, acc => stripLeadingTrues rest (acc + 1)
  | false :: rest, acc => some (rest.reverse, acc)
  | [], _ => none

/-- Partial inverse of `encodePad`: reverses `y` and strips trailing `true`s up to the delimiter
`false`. -/
def decodePad (y : Word) : Option (Word × Nat) :=
  stripLeadingTrues y.reverse 0

/-- Helper showing `stripLeadingTrues` consumes `List.replicate m true ++ false :: rev`. -/
theorem stripLeadingTrues_replicate (m acc : Nat) (rev : Word) :
    stripLeadingTrues (List.replicate m true ++ false :: rev) acc = some (rev.reverse, acc + m) := by
  induction m generalizing acc with
  | zero => simp [stripLeadingTrues]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, stripLeadingTrues]
    rw [ih (acc + 1)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    omega

/-- Exact left inverse: `decodePad (encodePad x m) = some (x, m)`. -/
@[simp] theorem decodePad_encodePad (x : Word) (m : Nat) :
    decodePad (encodePad x m) = some (x, m) := by
  unfold decodePad encodePad
  rw [List.reverse_append, List.reverse_append, List.reverse_replicate]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [stripLeadingTrues_replicate]
  simp

/-- Helper establishing soundness of `stripLeadingTrues`. -/
theorem stripLeadingTrues_sound : ∀ (rev : Word) (acc : Nat) (x : Word) (m : Nat),
    stripLeadingTrues rev acc = some (x, m) →
    acc ≤ m ∧ rev = List.replicate (m - acc) true ++ false :: x.reverse
  | [], _, _, _, h => by simp [stripLeadingTrues] at h
  | false :: rest, acc, x, m, h => by
    simp only [stripLeadingTrues, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | true :: rest, acc, x, m, h => by
    simp only [stripLeadingTrues] at h
    obtain ⟨hle, hrev⟩ := stripLeadingTrues_sound rest (acc + 1) x m h
    refine ⟨by omega, ?_⟩
    have hsub : m - acc = (m - (acc + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ, List.cons_append, hrev]

/-- Soundness of `decodePad`: whenever `decodePad y = some (x, m)`, `y = encodePad x m`. -/
theorem decodePad_sound {y x : Word} {m : Nat} (h : decodePad y = some (x, m)) :
    y = encodePad x m := by
  obtain ⟨_, hrev⟩ := stripLeadingTrues_sound y.reverse 0 x m h
  simp only [Nat.sub_zero] at hrev
  have h1 := congrArg List.reverse hrev
  rw [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.reverse_reverse,
    List.reverse_replicate] at h1
  simpa [encodePad, List.append_assoc] using h1

/-- Injectivity of `encodePad` on both coordinates. -/
theorem encodePad_injective {x₁ x₂ : Word} {m₁ m₂ : Nat}
    (h : encodePad x₁ m₁ = encodePad x₂ m₂) : x₁ = x₂ ∧ m₁ = m₂ := by
  have hd := congrArg decodePad h
  simp only [decodePad_encodePad, Option.some.injEq, Prod.mk.injEq] at hd
  exact hd

/-- Little-endian binary encoding of a natural number `k` into `m` bits. -/
def natToBits : (m : Nat) → Nat → Word
  | 0, _ => []
  | m + 1, k => decide (k % 2 = 1) :: natToBits m (k / 2)

/-- Exact length of `natToBits m k`: always `m`. -/
@[simp] theorem natToBits_length (m k : Nat) : (natToBits m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [natToBits, ih]

/-- Little-endian decoder from a binary word to a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Upper bound: `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Exact round-trip: `natToBits w.length (bitsToNat w) = w`. -/
@[simp] theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, bitsToNat, natToBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mul_mod_right,
        Nat.zero_ne_one, decide_false, Nat.mul_div_right _ (by omega : 0 < 2), ih]
    · simp only [↓reduceIte, List.cons.injEq, decide_eq_true_eq]
      constructor
      · omega
      · have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        rw [hdiv, ih]

/-- Exact round-trip modulo `2 ^ m`: `bitsToNat (natToBits m k) = k % 2 ^ m`. -/
theorem bitsToNat_natToBits (m k : Nat) : bitsToNat (natToBits m k) = k % 2 ^ m := by
  induction m generalizing k with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ m ih =>
    simp only [natToBits, bitsToNat, ih]
    have hdiv : (k / 2) % 2 ^ m = (k % 2 ^ (m + 1)) / 2 := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hmod : (k % 2 ^ (m + 1)) % 2 = 0 := by
        have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        rw [Nat.mod_mod_of_dvd _ h2]; exact h0
      simp [h0]; omega
    · have hmod : (k % 2 ^ (m + 1)) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        rw [Nat.mod_mod_of_dvd _ h2]; exact h1
      simp [h1]; omega

/-- Modulo invariance of `natToBits`: `natToBits m (k % 2 ^ m) = natToBits m k`. -/
theorem natToBits_mod (m k : Nat) : natToBits m (k % 2 ^ m) = natToBits m k := by
  have h1 := natToBits_bitsToNat (natToBits m k)
  rw [natToBits_length, bitsToNat_natToBits] at h1
  exact h1

/-- Truncating `natToBits M k` to its first `m ≤ M` bits gives `natToBits m (k % 2 ^ m)`. -/
theorem natToBits_take {m M : Nat} (h : m ≤ M) (k : Nat) :
    (natToBits M k).take m = natToBits m (k % 2 ^ m) := by
  rw [natToBits_mod]
  induction m generalizing M k with
  | zero => simp [natToBits]
  | succ m ih =>
    cases M with
    | zero => omega
    | succ M =>
      simp only [natToBits, List.take_succ_cons]
      congr 1
      exact ih (by omega) (k / 2)

/-- Dropping `m` bits from `natToBits (m + n) k` yields `natToBits n (k / 2 ^ m)`. -/
theorem natToBits_drop (m n k : Nat) :
    (natToBits (m + n) k).drop m = natToBits n (k / 2 ^ m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hadd : (m + 1) + n = (m + n) + 1 := by omega
    rw [hadd, natToBits, List.drop_succ_cons]
    rw [ih (k / 2), Nat.div_div_eq_div_mul, ← pow_succ']

/-- Concatenation formula for `natToBits`: `natToBits (m + n) (a + 2 ^ m * b)` splits into
`natToBits m a ++ natToBits n b` whenever `a < 2 ^ m`. -/
theorem natToBits_append {m n a b : Nat} (ha : a < 2 ^ m) :
    natToBits (m + n) (a + 2 ^ m * b) = natToBits m a ++ natToBits n b := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    simp [natToBits]
  | succ m ih =>
    have hadd : (m + 1) + n = (m + n) + 1 := by omega
    rw [hadd, natToBits, natToBits, List.cons_append]
    have hmod : (a + 2 ^ (m + 1) * b) % 2 = a % 2 := by
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (a + 2 ^ (m + 1) * b) / 2 = a / 2 + 2 ^ m * b := by
      rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [hmod, hdiv]
    congr 1
    exact ih (by rw [pow_succ'] at ha; omega)

/-- Bijection between `Fin (2 ^ m)` and `{ w : Word // w.length = m }`. -/
def wordEquivFin (m : Nat) : Fin (2 ^ m) ≃ { w : Word // w.length = m } where
  toFun r := ⟨natToBits m r.val, natToBits_length m r.val⟩
  invFun w := ⟨bitsToNat w.val, by
    have h := bitsToNat_lt_two_pow w.val
    rw [w.property] at h
    exact h⟩
  left_inv r := by
    ext
    simp only [bitsToNat_natToBits]
    exact Nat.mod_eq_of_lt r.isLt
  right_inv w := by
    ext
    simp only [← w.property, natToBits_bitsToNat]

/-- Pack a pair of coin strings `(r₁, r₂) ∈ Fin (2 ^ m) × Fin (2 ^ n)` into `Fin (2 ^ (m + n))`. -/
def pairCoins (m n : Nat) (r₁ : Fin (2 ^ m)) (r₂ : Fin (2 ^ n)) : Fin (2 ^ (m + n)) :=
  ⟨r₁.val + 2 ^ m * r₂.val, by
    rw [pow_add]
    have h1 := r₁.isLt
    have h2 : r₂.val + 1 ≤ 2 ^ n := r₂.isLt
    nlinarith⟩

/-- Unpack a coin string `r ∈ Fin (2 ^ (m + n))` into its low `m` bits and high `n` bits. -/
def unpairCoins (m n : Nat) (r : Fin (2 ^ (m + n))) : Fin (2 ^ m) × Fin (2 ^ n) :=
  (⟨r.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
   ⟨r.val / 2 ^ m, by
     rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
     simpa [pow_add, mul_comm] using r.isLt⟩)

/-- Exact equivalence `Fin (2 ^ m) × Fin (2 ^ n) ≃ Fin (2 ^ (m + n))`. -/
def pairCoinsEquiv (m n : Nat) : Fin (2 ^ m) × Fin (2 ^ n) ≃ Fin (2 ^ (m + n)) where
  toFun p := pairCoins m n p.1 p.2
  invFun r := unpairCoins m n r
  left_inv p := by
    ext
    · simp only [unpairCoins, pairCoins]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp only [unpairCoins, pairCoins]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv r := by
    ext
    simp only [pairCoins, unpairCoins]
    exact Nat.mod_add_div r.val (2 ^ m)

/-- Project `r : Fin (2 ^ M)` onto its lower `m ≤ M` bits. -/
def truncCoins {m M : Nat} (_h : m ≤ M) (r : Fin (2 ^ M)) : Fin (2 ^ m) :=
  ⟨r.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- Exact cardinality preservation under `truncCoins`: every `m`-bit string has `2 ^ (M - m)`
extensions in `Fin (2 ^ M)`. -/
theorem card_filter_truncCoins {m M : Nat} (h : m ≤ M) (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun r : Fin (2 ^ M) => P (truncCoins h r) = true).card =
      (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card * 2 ^ (M - m) := by
  have hsum : m + (M - m) = M := Nat.add_sub_of_le h
  let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => P y = true
  have hbij :
      (Finset.univ.filter fun r : Fin (2 ^ M) => P (truncCoins h r) = true).card =
      (S ×ˢ (Finset.univ : Finset (Fin (2 ^ (M - m))))).card := by
    refine Finset.card_bij
      (fun r _ => unpairCoins m (M - m) (r.cast (by rw [hsum]))) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [unpairCoins, truncCoins] using hr
    · intro r₁ _ r₂ _ heq
      have hp := congrArg (pairCoinsEquiv m (M - m)) heq
      change pairCoinsEquiv m (M - m) ((pairCoinsEquiv m (M - m)).symm (r₁.cast _)) =
        pairCoinsEquiv m (M - m) ((pairCoinsEquiv m (M - m)).symm (r₂.cast _)) at hp
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hp
      ext
      simpa using congrArg Fin.val hp
    · intro p hp
      rw [Finset.mem_product] at hp
      rcases hp with ⟨hp1, _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      refine ⟨(pairCoins m (M - m) p.1 p.2).cast (by rw [hsum]), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (pairCoins m (M - m) p.1 p.2).val % 2 ^ m = p.1.val := by
          simp only [pairCoins]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        have htr : truncCoins h ((pairCoins m (M - m) p.1 p.2).cast (by rw [hsum])) = p.1 := by
          ext; exact hmod
        rw [htr]; exact hp1
      · change (pairCoinsEquiv m (M - m)).symm (pairCoinsEquiv m (M - m) p) = p
        exact (pairCoinsEquiv m (M - m)).symm_apply_apply p
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Extract the `j`-th `m`-bit coin block from `r : Fin (2 ^ (k * m))`. -/
def coinChunk (k m : Nat) (r : Fin (2 ^ (k * m))) (j : Fin k) : Fin (2 ^ m) :=
  ⟨(r.val / 2 ^ (j.val * m)) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- Pack `k` independent `m`-bit coin blocks into `Fin (2 ^ (k * m))` by recursion on `k`. -/
def packCoins : (k m : Nat) → (Fin k → Fin (2 ^ m)) → Fin (2 ^ (k * m))
  | 0, _, _ => ⟨0, by simp⟩
  | k + 1, m, f =>
      let head := f ⟨0, Nat.succ_pos k⟩
      let tail := packCoins k m (fun j => f j.succ)
      (pairCoins m (k * m) head tail).cast (by rw [Nat.succ_mul, add_comm])

/-- Exact equivalence `Fin (2 ^ (k * m)) ≃ (Fin k → Fin (2 ^ m))` splitting a `(k * m)`-bit coin
string into `k` independent `m`-bit blocks. -/
def splitCoinsEquiv : (k m : Nat) → Fin (2 ^ (k * m)) ≃ (Fin k → Fin (2 ^ m))
  | 0, _ =>
      { toFun := fun _ j => Fin.elim0 j
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun r => by
          ext
          change 0 = r.val
          have h : r.val < 1 := by simpa using r.isLt
          omega
        right_inv := fun f => by funext j; exact Fin.elim0 j }
  | k + 1, m =>
      let eCast : Fin (2 ^ ((k + 1) * m)) ≃ Fin (2 ^ (m + k * m)) :=
        finCongr (by rw [Nat.succ_mul, add_comm])
      let eSplit := eCast.trans (pairCoinsEquiv m (k * m)).symm
      let eRec := eSplit.trans (Equiv.prodCongr (Equiv.refl _) (splitCoinsEquiv k m))
      eRec.trans (Fin.consEquiv (fun _ : Fin (k + 1) => Fin (2 ^ m)))

/-- Pointwise formula: `splitCoinsEquiv k m r j` equals `coinChunk k m r j`. -/
theorem splitCoinsEquiv_apply (k m : Nat) (r : Fin (2 ^ (k * m))) (j : Fin k) :
    splitCoinsEquiv k m r j = coinChunk k m r j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [splitCoinsEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Fin.consEquiv_apply, Fin.cons_zero, coinChunk]
      ext
      simp [pairCoinsEquiv, unpairCoins]
    · intro j'
      simp only [splitCoinsEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Fin.consEquiv_apply, Fin.cons_succ]
      change splitCoinsEquiv k m ((pairCoinsEquiv m (k * m)).symm
        (finCongr (by rw [Nat.succ_mul, add_comm]) r)).2 j' = coinChunk (k + 1) m r j'.succ
      rw [ih]
      ext
      change (unpairCoins m (k * m) (finCongr (by rw [Nat.succ_mul, add_comm]) r)).2.val /
          2 ^ (j'.val * m) % 2 ^ m = r.val / 2 ^ ((j'.val + 1) * m) % 2 ^ m
      simp only [unpairCoins, finCongr_apply, Fin.val_cast]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : m + j'.val * m = (j'.val + 1) * m := by ring
      rw [hexp]

/-- Natural-number slice lemma for `natToBits (k * m) r`. -/
theorem natToBits_slice_nat (k m r j : Nat) (hj : j < k) :
    ((natToBits (k * m) r).drop (j * m)).take m =
      natToBits m ((r / 2 ^ (j * m)) % 2 ^ m) := by
  have hle : j * m + m ≤ k * m := by
    have hj1 : j + 1 ≤ k := hj
    nlinarith
  have hdecomp : k * m = j * m + (k * m - j * m) := (Nat.add_sub_of_le (by omega)).symm
  rw [hdecomp, natToBits_drop]
  exact natToBits_take (by omega) _

/-- Slice extraction on `natToBits (k * m) r.val` matches `natToBits m (splitCoinsEquiv k m r j)`. -/
theorem natToBits_slice_eq_splitCoins (k m : Nat) (r : Fin (2 ^ (k * m))) (j : Fin k) :
    ((natToBits (k * m) r.val).drop (j.val * m)).take m =
      natToBits m (splitCoinsEquiv k m r j).val := by
  rw [splitCoinsEquiv_apply]
  exact natToBits_slice_nat k m r.val j.val j.isLt

/-! ## Section 2: Polynomial and Exponential Resource Bounds -/

/-- Explicit polynomial resource bound `p.eval n = p.coeff * (n + 1) ^ p.deg`. -/
structure PolyBound where
  -- Leading coefficient.
  coeff : Nat
  -- Degree exponent.
  deg : Nat
  deriving DecidableEq

/-- Evaluate `p : PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `c * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Sum dominating `p₁.eval n + p₂.eval n`. -/
def PolyBound.add (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff + p₂.coeff, max p₁.deg p₂.deg⟩

/-- Product equal to `p₁.eval n * p₂.eval n`. -/
def PolyBound.mul (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff * p₂.coeff, p₁.deg + p₂.deg⟩

/-- Composition dominating `p₁.eval (p₂.eval n)`. -/
def PolyBound.comp (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff * (p₂.coeff + 1) ^ p₁.deg, p₁.deg * p₂.deg⟩

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) :
    (PolyBound.linear c).eval n = c * (n + 1) := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Dominance of `PolyBound.add`. -/
theorem PolyBound.eval_add_le (p₁ p₂ : PolyBound) (n : Nat) :
    p₁.eval n + p₂.eval n ≤ (p₁.add p₂).eval n := by
  simp only [PolyBound.add, PolyBound.eval]
  have h1 : (n + 1) ^ p₁.deg ≤ (n + 1) ^ max p₁.deg p₂.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ p₂.deg ≤ (n + 1) ^ max p₁.deg p₂.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- Exact evaluation of `PolyBound.mul`. -/
theorem PolyBound.eval_mul (p₁ p₂ : PolyBound) (n : Nat) :
    (p₁.mul p₂).eval n = p₁.eval n * p₂.eval n := by
  simp only [PolyBound.mul, PolyBound.eval, pow_add]
  ring

/-- Dominance of `PolyBound.comp`. -/
theorem PolyBound.eval_comp_le (p₁ p₂ : PolyBound) (n : Nat) :
    p₁.eval (p₂.eval n) ≤ (p₁.comp p₂).eval n := by
  simp only [PolyBound.comp, PolyBound.eval]
  have h1 : p₂.coeff * (n + 1) ^ p₂.deg + 1 ≤ (p₂.coeff + 1) * (n + 1) ^ p₂.deg := by
    have hpos : 1 ≤ (n + 1) ^ p₂.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 : (p₂.coeff * (n + 1) ^ p₂.deg + 1) ^ p₁.deg ≤
      ((p₂.coeff + 1) * (n + 1) ^ p₂.deg) ^ p₁.deg :=
    Nat.pow_le_pow_left h1 p₁.deg
  rw [mul_pow, ← pow_mul, mul_comm p₂.deg p₁.deg] at h2
  calc p₁.coeff * (p₂.coeff * (n + 1) ^ p₂.deg + 1) ^ p₁.deg
      ≤ p₁.coeff * ((p₂.coeff + 1) ^ p₁.deg * (n + 1) ^ (p₁.deg * p₂.deg)) :=
        Nat.mul_le_mul_left _ h2
    _ = p₁.coeff * (p₂.coeff + 1) ^ p₁.deg * (n + 1) ^ (p₁.deg * p₂.deg) := by ring

/-- Explicit exponential resource bound `e.eval n = 2 ^ (e.exponent.eval n)`. -/
structure ExpBound where
  -- Polynomial exponent governing the `2 ^ poly(n)` bound.
  exponent : PolyBound
  deriving DecidableEq

/-- Evaluate `e : ExpBound` at input size `n`. -/
def ExpBound.eval (e : ExpBound) (n : Nat) : Nat :=
  2 ^ (e.exponent.eval n)

/-- Monotonicity of `ExpBound.eval`. -/
theorem ExpBound.eval_mono (e : ExpBound) {m n : Nat} (h : m ≤ n) :
    e.eval m ≤ e.eval n :=
  Nat.pow_le_pow_right (by omega) (e.exponent.eval_mono h)

/-- Exponential bound dominating the maximum of two exponential bounds. -/
def ExpBound.max (e₁ e₂ : ExpBound) : ExpBound :=
  ⟨e₁.exponent.add e₂.exponent⟩

/-- Dominance of `ExpBound.max` over its left argument. -/
theorem ExpBound.le_max_left (e₁ e₂ : ExpBound) (n : Nat) :
    e₁.eval n ≤ (e₁.max e₂).eval n :=
  Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_add_right _ _) (e₁.exponent.eval_add_le e₂.exponent n))

/-- Dominance of `ExpBound.max` over its right argument. -/
theorem ExpBound.le_max_right (e₁ e₂ : ExpBound) (n : Nat) :
    e₂.eval n ≤ (e₁.max e₂).eval n :=
  Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_add_left _ _) (e₁.exponent.eval_add_le e₂.exponent n))

/-- Elementary dominance `k ≤ 2 ^ k` for all natural numbers `k`. -/
theorem le_two_pow_self (k : Nat) : k ≤ 2 ^ k :=
  Nat.le_of_lt (Nat.lt_two_pow_self)

/-- Any polynomial applied to an exponential bound is bounded by an explicit `ExpBound`. -/
def ExpBound.polyComp (p : PolyBound) (e : ExpBound) : ExpBound :=
  ⟨(PolyBound.const p.coeff).add ((PolyBound.const p.deg).mul (e.exponent.add (PolyBound.const 1)))⟩

/-- Proof that `p.eval (e.eval n) ≤ (e.polyComp p).eval n` for all `n`. -/
theorem ExpBound.poly_of_exp_le (p : PolyBound) (e : ExpBound) (n : Nat) :
    p.eval (e.eval n) ≤ (e.polyComp p).eval n := by
  simp only [PolyBound.eval, ExpBound.eval, ExpBound.polyComp]
  have h1 : 2 ^ e.exponent.eval n + 1 ≤ 2 ^ (e.exponent.eval n + 1) := by
    have hpos : 1 ≤ 2 ^ e.exponent.eval n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h2 : (2 ^ e.exponent.eval n + 1) ^ p.deg ≤ 2 ^ ((e.exponent.eval n + 1) * p.deg) := by
    calc (2 ^ e.exponent.eval n + 1) ^ p.deg
        ≤ (2 ^ (e.exponent.eval n + 1)) ^ p.deg := Nat.pow_le_pow_left h1 p.deg
      _ = 2 ^ ((e.exponent.eval n + 1) * p.deg) := by rw [← pow_mul]
  have h3 : p.coeff ≤ 2 ^ p.coeff := le_two_pow_self p.coeff
  have h4 : p.coeff * (2 ^ e.exponent.eval n + 1) ^ p.deg ≤
      2 ^ (p.coeff + p.deg * (e.exponent.eval n + 1)) := by
    calc p.coeff * (2 ^ e.exponent.eval n + 1) ^ p.deg
        ≤ 2 ^ p.coeff * 2 ^ ((e.exponent.eval n + 1) * p.deg) := Nat.mul_le_mul h3 h2
      _ = 2 ^ (p.coeff + (e.exponent.eval n + 1) * p.deg) := by rw [← pow_add]
      _ = 2 ^ (p.coeff + p.deg * (e.exponent.eval n + 1)) := by rw [mul_comm p.deg]
  refine Nat.le_trans h4 (Nat.pow_le_pow_right (by omega) ?_)
  have ha := (PolyBound.const p.coeff).eval_add_le
    ((PolyBound.const p.deg).mul (e.exponent.add (PolyBound.const 1))) n
  have hm := (PolyBound.const p.deg).eval_mul (e.exponent.add (PolyBound.const 1)) n
  have ha2 := e.exponent.eval_add_le (PolyBound.const 1) n
  simp only [PolyBound.eval_const] at ha hm ha2
  calc p.coeff + p.deg * (e.exponent.eval n + 1)
      ≤ p.coeff + p.deg * (e.exponent.add (PolyBound.const 1)).eval n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ha2) _
    _ = p.coeff + ((PolyBound.const p.deg).mul (e.exponent.add (PolyBound.const 1))).eval n := by
        rw [hm]
    _ ≤ _ := ha

/-- Every `PolyBound` is dominated pointwise by an explicit `ExpBound`. -/
def PolyBound.toExpBound (p : PolyBound) : ExpBound :=
  ⟨p⟩

/-- Proof that `p.eval n ≤ p.toExpBound.eval n`. -/
theorem PolyBound.le_toExpBound (p : PolyBound) (n : Nat) :
    p.eval n ≤ p.toExpBound.eval n :=
  le_two_pow_self (p.eval n)

/-! ## Section 3: Concrete `CNF` Formulas and Word Encoding -/

/-- A propositional literal `(var, polarity)`, where `polarity = true` represents the positive
variable `x_var` and `polarity = false` represents `¬ x_var`. -/
structure Lit where
  -- Zero-based variable index.
  var : Nat
  -- `true` for positive literal `x_var`, `false` for negated literal `¬ x_var`.
  pol : Bool
  deriving DecidableEq

/-- A disjunctive clause of literals. -/
abbrev Clause := List Lit

/-- A concrete `CNF` formula with explicit declared variable count `numVars`. -/
structure SizedCNF where
  -- Number of propositional variables `0, ..., numVars - 1`.
  numVars : Nat
  -- List of clauses (conjunction).
  clauses : List Clause
  deriving DecidableEq

/-- Evaluate a literal under truth assignment `α : Word` (out-of-range variables default to
`false`). -/
def evalLit (α : Word) (l : Lit) : Bool :=
  (α.getD l.var false) == l.pol

/-- Evaluate a clause (disjunction of literals) under truth assignment `α : Word`. -/
def evalClause (α : Word) (c : Clause) : Bool :=
  c.any (evalLit α)

/-- Evaluate a `SizedCNF` formula (conjunction of clauses) under truth assignment `α : Word`. -/
def evalCNF (φ : SizedCNF) (α : Word) : Bool :=
  φ.clauses.all (evalClause α)

/-- Satisfiability predicate for a `SizedCNF`: there exists a truth assignment `α` of length
`φ.numVars` satisfying every clause of `φ`. -/
def IsSatisfiableCNF (φ : SizedCNF) : Prop :=
  ∃ α : Word, α.length = φ.numVars ∧ evalCNF φ α = true

/-- Unary encoding of a natural number as `1^k ++ [false]`. -/
def encodeUnary (k : Nat) : Word :=
  List.replicate k true ++ [false]

/-- Parse a leading unary block `1^k ++ [false]` from a word. -/
def decodeUnaryAux : Word → Nat → Option (Nat × Word)
  | true :: rest, acc => decodeUnaryAux rest (acc + 1)
  | false :: rest, acc => some (acc, rest)
  | [], _ => none

/-- Left inverse helper for `decodeUnaryAux`. -/
theorem decodeUnaryAux_replicate (k acc : Nat) (rest : Word) :
    decodeUnaryAux (List.replicate k true ++ false :: rest) acc = some (acc + k, rest) := by
  induction k generalizing acc with
  | zero => simp [decodeUnaryAux]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeUnaryAux]
    rw [ih (acc + 1)]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    omega

/-- Exact left inverse of `encodeUnary`. -/
theorem decodeUnaryAux_encodeUnary (k : Nat) (rest : Word) :
    decodeUnaryAux (encodeUnary k ++ rest) 0 = some (k, rest) := by
  unfold encodeUnary
  rw [List.append_assoc, List.singleton_append, decodeUnaryAux_replicate]
  simp

/-- Encode a single literal as `encodeUnary l.var ++ [l.pol]`. -/
def encodeLit (l : Lit) : Word :=
  encodeUnary l.var ++ [l.pol]

/-- Decode a single literal from the front of a word. -/
def decodeLit (w : Word) : Option (Lit × Word) :=
  match decodeUnaryAux w 0 with
  | some (v, pol :: rest) => some (⟨v, pol⟩, rest)
  | _ => none

/-- Exact left inverse of `encodeLit`. -/
theorem decodeLit_encodeLit (l : Lit) (rest : Word) :
    decodeLit (encodeLit l ++ rest) = some (l, rest) := by
  unfold decodeLit encodeLit
  rw [List.append_assoc, List.singleton_append, decodeUnaryAux_encodeUnary]

/-- Encode a clause with a leading unary length count. -/
def encodeClause (c : Clause) : Word :=
  encodeUnary c.length ++ (c.map encodeLit).flatten

/-- Decode `n` consecutive literals from a word. -/
def decodeLits : Nat → Word → Option (Clause × Word)
  | 0, w => some ([], w)
  | n + 1, w =>
    match decodeLit w with
    | some (l, rest) =>
      match decodeLits n rest with
      | some (ls, rest') => some (l :: ls, rest')
      | none => none
    | none => none

/-- Exact left inverse of `decodeLits` on flattened encoded literals. -/
theorem decodeLits_encode (c : Clause) (rest : Word) :
    decodeLits c.length ((c.map encodeLit).flatten ++ rest) = some (c, rest) := by
  induction c with
  | nil => simp [decodeLits]
  | cons l ls ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, decodeLits]
    rw [decodeLit_encodeLit]
    simp only [ih]

/-- Decode a single clause from the front of a word. -/
def decodeClause (w : Word) : Option (Clause × Word) :=
  match decodeUnaryAux w 0 with
  | some (len, rest) => decodeLits len rest
  | none => none

/-- Exact left inverse of `encodeClause`. -/
theorem decodeClause_encodeClause (c : Clause) (rest : Word) :
    decodeClause (encodeClause c ++ rest) = some (c, rest) := by
  unfold decodeClause encodeClause
  rw [List.append_assoc, decodeUnaryAux_encodeUnary]
  exact decodeLits_encode c rest

/-- Decode `n` consecutive clauses from a word. -/
def decodeClauses : Nat → Word → Option (List Clause × Word)
  | 0, w => some ([], w)
  | n + 1, w =>
    match decodeClause w with
    | some (c, rest) =>
      match decodeClauses n rest with
      | some (cs, rest') => some (c :: cs, rest')
      | none => none
    | none => none

/-- Exact left inverse of `decodeClauses`. -/
theorem decodeClauses_encode (cs : List Clause) (rest : Word) :
    decodeClauses cs.length ((cs.map encodeClause).flatten ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => simp [decodeClauses]
  | cons c cs ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, decodeClauses]
    rw [decodeClause_encodeClause]
    simp only [ih]

/-- Self-delimiting binary encoding of a `SizedCNF` formula.
Because `numVars` is encoded in unary at the front, `φ.numVars ≤ (encodeCNF φ).length` holds
unconditionally. -/
def encodeCNF (φ : SizedCNF) : Word :=
  encodeUnary φ.numVars ++ encodeUnary φ.clauses.length ++ (φ.clauses.map encodeClause).flatten

/-- Exact lower bound: `φ.numVars < (encodeCNF φ).length`. -/
theorem numVars_lt_encodeCNF_length (φ : SizedCNF) : φ.numVars < (encodeCNF φ).length := by
  simp [encodeCNF, encodeUnary]

/-- Partial inverse of `encodeCNF`, requiring no trailing garbage bits. -/
def decodeCNF (w : Word) : Option SizedCNF :=
  match decodeUnaryAux w 0 with
  | some (nv, r1) =>
    match decodeUnaryAux r1 0 with
    | some (nc, r2) =>
      match decodeClauses nc r2 with
      | some (cs, []) => some ⟨nv, cs⟩
      | _ => none
    | none => none
  | none => none

/-- Exact left inverse: `decodeCNF (encodeCNF φ) = some φ`. -/
@[simp] theorem decodeCNF_encodeCNF (φ : SizedCNF) : decodeCNF (encodeCNF φ) = some φ := by
  unfold decodeCNF encodeCNF
  rw [List.append_assoc, decodeUnaryAux_encodeUnary]
  simp only
  rw [decodeUnaryAux_encodeUnary]
  simp only
  have h := decodeClauses_encode φ.clauses []
  rw [List.append_nil] at h
  rw [h]

/-- Soundness helper for `decodeUnaryAux`: decoded value is strictly bounded by word length. -/
theorem decodeUnaryAux_le_length : ∀ (w : Word) (acc k : Nat) (rest : Word),
    decodeUnaryAux w acc = some (k, rest) → k ≤ acc + w.length
  | [], _, _, _, h => by simp [decodeUnaryAux] at h
  | false :: rest, acc, k, rest', h => by
    simp only [decodeUnaryAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | true :: rest, acc, k, rest', h => by
    simp only [decodeUnaryAux] at h
    have ih := decodeUnaryAux_le_length rest (acc + 1) k rest' h
    simp only [List.length_cons]; omega

/-- Whenever `decodeCNF w = some φ`, `φ.numVars ≤ w.length`. -/
theorem decodeCNF_numVars_le {w : Word} {φ : SizedCNF} (h : decodeCNF w = some φ) :
    φ.numVars ≤ w.length := by
  unfold decodeCNF at h
  cases h1 : decodeUnaryAux w 0 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨nv, r1⟩
    simp only [h1] at h
    cases h2 : decodeUnaryAux r1 0 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨nc, r2⟩
      simp only [h2] at h
      cases h3 : decodeClauses nc r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨cs, rem⟩
        cases rem with
        | cons _ _ => simp [h3] at h
        | nil =>
          simp only [h3, Option.some.injEq] at h
          subst h
          have hle := decodeUnaryAux_le_length w 0 nv r1 h1
          dsimp; omega

/-- Decidable check whether a `SizedCNF` is satisfiable by enumerating `List.range (2 ^ φ.numVars)`. -/
def decideCNF (φ : SizedCNF) : Bool :=
  (List.range (2 ^ φ.numVars)).any fun a =>
    evalCNF φ (natToBits φ.numVars a)

/-- Correctness of `decideCNF`: `decideCNF φ = true ↔ IsSatisfiableCNF φ`. -/
theorem decideCNF_iff (φ : SizedCNF) : decideCNF φ = true ↔ IsSatisfiableCNF φ := by
  unfold decideCNF IsSatisfiableCNF
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨natToBits φ.numVars a, natToBits_length _ _, ha⟩
  · rintro ⟨α, hlen, heval⟩
    refine ⟨bitsToNat α, by rw [← hlen]; exact bitsToNat_lt_two_pow α, ?_⟩
    simpa [← hlen, natToBits_bitsToNat] using heval

/-- Concrete `CNF-SAT` language over binary words: accepts `w` iff `w` decodes to a satisfiable
`SizedCNF`. -/
def cnfSATLang : Language := fun w =>
  match decodeCNF w with
  | some φ => decideCNF φ
  | none => false

/-- Characterization of `cnfSATLang` on encoded `SizedCNF` formulas. -/
theorem cnfSATLang_encodeCNF (φ : SizedCNF) :
    cnfSATLang (encodeCNF φ) = true ↔ IsSatisfiableCNF φ := by
  simp [cnfSATLang, decideCNF_iff]

/-! ## Section 4: Clocked Uniform Word-Program Model and Intrinsic Step Cost -/

/-- Run a concrete table-driven deterministic finite automaton on a word `w`. -/
def runDFATable (stepF stepT : List Nat) (accept : List Bool) (state : Nat) : Word → Bool
  | [] => accept.getD state false
  | false :: rest => runDFATable stepF stepT accept (stepF.getD state state) rest
  | true :: rest => runDFATable stepF stepT accept (stepT.getD state state) rest

/-- Concrete, countable, clocked word-program AST with structurally defined intrinsic step cost.
Every combinator charges real steps for its inputs, loops, and recursive subroutine calls, so
polynomial-time (`InP`) and exponential-time (`InEXP`) classes are non-trivial and closed under
the exact constructions used in Buhrman–Fortnow–Pavan (2005). -/
inductive WordProg where
  -- Constant Boolean output.
  | const (b : Bool)
  -- Read the `idx`-th bit of the input (default `false`).
  | bitAt (idx : Nat)
  -- Test whether the input length is at most `k`.
  | lenLe (k : Nat)
  -- Test exact equality against a literal word `w`.
  | eqWord (w : Word)
  -- Execute a finite-state DFA transition table in linear time.
  | dfaTable (init : Nat) (stepF stepT : List Nat) (accept : List Bool)
  -- Boolean negation of a subprogram.
  | not (p : WordProg)
  -- Boolean conjunction of two subprograms.
  | and (p q : WordProg)
  -- Boolean disjunction of two subprograms.
  | or (p q : WordProg)
  -- Conditional branch `if c then t else e`.
  | ite (c t e : WordProg)
  -- Decode `pairWord a b` and run `p` on `a` (returns `false` on malformed input).
  | fstProj (p : WordProg)
  -- Decode `pairWord a b` and run `p` on `b` (returns `false` on malformed input).
  | sndProj (p : WordProg)
  -- Prefix-extension verifier for `PrefixLang V wLen`: decodes `pairWord (pairWord x pref) u`,
  -- checks `pref.length ≤ wLen(|x|)` and `wLen(|x|) - pref.length ≤ u.length`, and runs `V` on
  -- `pairWord x (pref ++ u.take (wLen(|x|) - pref.length))`.
  | prefixVerify (wLen : PolyBound) (V : WordProg)
  -- Odd-trial majority amplification: runs `p` on `2 * kHalf(|x|) + 1` coin blocks of length
  -- `rPoly(|x|)` extracted from `R` in `pairWord x R`, returning `true` iff at least `kHalf(|x|) + 1`
  -- trials accept.
  | majRepeat (kHalf rPoly : PolyBound) (p : WordProg)
  -- `OR`-amplification over `kPoly(|x|)` coin blocks of length `rPoly(|x|)`.
  | orRepeat (kPoly rPoly : PolyBound) (p : WordProg)
  -- `AND`-amplification over `kPoly(|x|)` coin blocks of length `rPoly(|x|)`.
  | andRepeat (kPoly rPoly : PolyBound) (p : WordProg)
  -- Exponential unpadding wrapper: on `pairWord y R`, checks `y = encodePad x (2 ^ padPoly(|x|))`
  -- and runs `p` on `pairWord x (R.take (2 ^ rExpPoly(|x|)))`, rejecting malformed `y` with `false`.
  | unpadExp (padPoly rExpPoly : PolyBound) (p : WordProg)
  -- Exponential padding wrapper: on `x`, constructs `y = encodePad x (2 ^ padPoly(|x|))` (paying
  -- `y.length + 1` steps!) and runs `p` on `y`.
  | padExpCall (padPoly : PolyBound) (p : WordProg)
  -- Ko–Zachos bit-by-bit self-reducible witness search: on `pairWord x R`, iteratively builds a
  -- candidate witness `pref` of length `wLen(|x|)` by querying `M` on `pairWord x (pref ++ [true])`
  -- with fresh `bLen(|x|)`-bit coin blocks (truncated to `rM(|query|)`), then deterministically
  -- verifies `V (pairWord x pref)`.
  | prefixSearch (wLen bLen rM : PolyBound) (V M : WordProg)
  -- Concrete `CNF` evaluator: decodes `pairWord x w` and `decodeCNF x = some φ`, checks
  -- `φ.numVars ≤ w.length`, and returns `evalCNF φ (w.take φ.numVars)`.
  | cnfEval
  -- Witness-length guard for randomized verifiers: decodes `pairWord z r`, checks
  -- `unpairWord z = some (x, w)` with `w.length = wLen.eval x.length`, and runs `V` on
  -- `pairWord z r`; returns `false` otherwise.
  | pairLenGuardR (wLen : PolyBound) (V : WordProg)

/-- Helper iterating `m` steps of Ko–Zachos prefix witness construction, returning the final
candidate witness `pref` of length `pref₀.length + m`. -/
def runPrefixLoop (evalM : Word → Bool) (rM : PolyBound) (x R : Word) (b : Nat) :
    Nat → Nat → Word → Word
  | 0, _, pref => pref
  | m + 1, idx, pref =>
      let q := pairWord x (pref ++ [true])
      let rBlk := (R.drop (idx * b)).take b
      let bit := evalM (pairWord q (rBlk.take (rM.eval q.length)))
      runPrefixLoop evalM rM x R b m (idx + 1) (pref ++ [bit])

/-- Step-cost accumulator mirroring `runPrefixLoop`. -/
def stepsPrefixLoop (evalM : Word → Bool) (stepsM : Word → Nat) (rM : PolyBound)
    (x R : Word) (b : Nat) : Nat → Nat → Word → Nat
  | 0, _, _ => 0
  | m + 1, idx, pref =>
      let q := pairWord x (pref ++ [true])
      let rBlk := (R.drop (idx * b)).take b
      let rUsed := rBlk.take (rM.eval q.length)
      let bit := evalM (pairWord q rUsed)
      stepsM (pairWord q rUsed) + q.length + b + 1 +
        stepsPrefixLoop evalM stepsM rM x R b m (idx + 1) (pref ++ [bit])

/-- Executable Boolean semantics `WordProg.eval` for every clocked program `p`. -/
def WordProg.eval : WordProg → Word → Bool
  | .const b, _ => b
  | .bitAt idx, x => x.getD idx false
  | .lenLe k, x => decide (x.length ≤ k)
  | .eqWord w, x => decide (x = w)
  | .dfaTable init stepF stepT accept, x => runDFATable stepF stepT accept init x
  | .not p, x => !(p.eval x)
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x
  | .ite c t e, x => if c.eval x then t.eval x else e.eval x
  | .fstProj p, z =>
      match unpairWord z with
      | some (a, _) => p.eval a
      | none => false
  | .sndProj p, z =>
      match unpairWord z with
      | some (_, b) => p.eval b
      | none => false
  | .prefixVerify wLen V, z =>
      match unpairWord z with
      | some (z', u) =>
        match unpairWord z' with
        | some (x, pref) =>
          let m := wLen.eval x.length
          if pref.length ≤ m ∧ m - pref.length ≤ u.length then
            V.eval (pairWord x (pref ++ u.take (m - pref.length)))
          else false
        | none => false
      | none => false
  | .majRepeat kHalf rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kHalf.eval x.length
        let n := 2 * k + 1
        let m := rPoly.eval x.length
        let cnt := ((List.range n).filter fun j =>
          p.eval (pairWord x ((R.drop (j * m)).take m))).length
        decide (k < cnt)
      | none => false
  | .orRepeat kPoly rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kPoly.eval x.length
        let m := rPoly.eval x.length
        (List.range k).any fun j => p.eval (pairWord x ((R.drop (j * m)).take m))
      | none => false
  | .andRepeat kPoly rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kPoly.eval x.length
        let m := rPoly.eval x.length
        (List.range k).all fun j => p.eval (pairWord x ((R.drop (j * m)).take m))
      | none => false
  | .unpadExp padPoly rExpPoly p, z =>
      match unpairWord z with
      | some (y, R) =>
        match decodePad y with
        | some (x, m) =>
          if m = 2 ^ (padPoly.eval x.length) then
            p.eval (pairWord x (R.take (2 ^ (rExpPoly.eval x.length))))
          else false
        | none => false
      | none => false
  | .padExpCall padPoly p, x =>
      p.eval (encodePad x (2 ^ (padPoly.eval x.length)))
  | .prefixSearch wLen bLen rM V M, z =>
      match unpairWord z with
      | some (x, R) =>
        let m := wLen.eval x.length
        let b := bLen.eval x.length
        let pref := runPrefixLoop M.eval rM x R b m 0 []
        V.eval (pairWord x pref)
      | none => false
  | .cnfEval, z =>
      match unpairWord z with
      | some (x, w) =>
        match decodeCNF x with
        | some φ =>
          if φ.numVars ≤ w.length then evalCNF φ (w.take φ.numVars) else false
        | none => false
      | none => false
  | .pairLenGuardR wLen V, inp =>
      match unpairWord inp with
      | some (z, _) =>
        match unpairWord z with
        | some (x, w) =>
          if w.length = wLen.eval x.length then V.eval inp else false
        | none => false
      | none => false

/-- Intrinsic structural step cost `WordProg.steps` charging every bit read, loop iteration,
padding allocation, and subroutine invocation. -/
def WordProg.steps : WordProg → Word → Nat
  | .const _, _ => 1
  | .bitAt idx, _ => idx + 1
  | .lenLe _, x => x.length + 1
  | .eqWord w, x => x.length + w.length + 1
  | .dfaTable _ _ _ _, x => x.length + 1
  | .not p, x => p.steps x + 1
  | .and p q, x => p.steps x + q.steps x + 1
  | .or p q, x => p.steps x + q.steps x + 1
  | .ite c t e, x => c.steps x + (if c.eval x then t.steps x else e.steps x) + 1
  | .fstProj p, z =>
      match unpairWord z with
      | some (a, _) => z.length + 1 + p.steps a
      | none => z.length + 1
  | .sndProj p, z =>
      match unpairWord z with
      | some (_, b) => z.length + 1 + p.steps b
      | none => z.length + 1
  | .prefixVerify wLen V, z =>
      match unpairWord z with
      | some (z', u) =>
        match unpairWord z' with
        | some (x, pref) =>
          let m := wLen.eval x.length
          if pref.length ≤ m ∧ m - pref.length ≤ u.length then
            z.length + 1 + V.steps (pairWord x (pref ++ u.take (m - pref.length)))
          else z.length + 1
        | none => z.length + 1
      | none => z.length + 1
  | .majRepeat kHalf rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kHalf.eval x.length
        let n := 2 * k + 1
        let m := rPoly.eval x.length
        z.length + n * (m + 1) + 1 +
          ((List.range n).map fun j => p.steps (pairWord x ((R.drop (j * m)).take m))).sum
      | none => z.length + 1
  | .orRepeat kPoly rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kPoly.eval x.length
        let m := rPoly.eval x.length
        z.length + k * (m + 1) + 1 +
          ((List.range k).map fun j => p.steps (pairWord x ((R.drop (j * m)).take m))).sum
      | none => z.length + 1
  | .andRepeat kPoly rPoly p, z =>
      match unpairWord z with
      | some (x, R) =>
        let k := kPoly.eval x.length
        let m := rPoly.eval x.length
        z.length + k * (m + 1) + 1 +
          ((List.range k).map fun j => p.steps (pairWord x ((R.drop (j * m)).take m))).sum
      | none => z.length + 1
  | .unpadExp padPoly rExpPoly p, z =>
      match unpairWord z with
      | some (y, R) =>
        match decodePad y with
        | some (x, m) =>
          if m = 2 ^ (padPoly.eval x.length) then
            z.length + 1 + p.steps (pairWord x (R.take (2 ^ (rExpPoly.eval x.length))))
          else z.length + 1
        | none => z.length + 1
      | none => z.length + 1
  | .padExpCall padPoly p, x =>
      let y := encodePad x (2 ^ (padPoly.eval x.length))
      y.length + 1 + p.steps y
  | .prefixSearch wLen bLen rM V M, z =>
      match unpairWord z with
      | some (x, R) =>
        let m := wLen.eval x.length
        let b := bLen.eval x.length
        let pref := runPrefixLoop M.eval rM x R b m 0 []
        z.length + 1 + stepsPrefixLoop M.eval M.steps rM x R b m 0 [] + V.steps (pairWord x pref)
      | none => z.length + 1
  | .cnfEval, z => (z.length + 1) ^ 2
  | .pairLenGuardR wLen V, inp =>
      match unpairWord inp with
      | some (z, _) =>
        match unpairWord z with
        | some (x, w) =>
          if w.length = wLen.eval x.length then inp.length + 1 + V.steps inp else inp.length + 1
        | none => inp.length + 1
      | none => inp.length + 1

/-- Every `padExpCall` genuinely charges at least `2 ^ (padPoly.eval x.length)` steps. -/
theorem padExpCall_steps_ge_exp (padPoly : PolyBound) (p : WordProg) (x : Word) :
    2 ^ (padPoly.eval x.length) ≤ (WordProg.padExpCall padPoly p).steps x := by
  simp only [WordProg.steps, encodePad_length]
  omega

/-- Exact count of accepting `m`-bit random tapes for program `p` on input `x`. -/
def acceptCount (p : WordProg) (x : Word) (m : Nat) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ m) =>
    p.eval (pairWord x (natToBits m r.val)) = true).card

/-- Exact rational acceptance probability of program `p` on input `x` over uniform `m`-bit tapes. -/
def accProb (p : WordProg) (x : Word) (m : Nat) : ℚ :=
  (acceptCount p x m : ℚ) / (2 ^ m : ℚ)

/-- Acceptance count is at most `2 ^ m`. -/
theorem acceptCount_le (p : WordProg) (x : Word) (m : Nat) :
    acceptCount p x m ≤ 2 ^ m := by
  calc acceptCount p x m
      ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp

/-- Acceptance probability lies in `[0, 1]`. -/
theorem accProb_nonneg (p : WordProg) (x : Word) (m : Nat) : 0 ≤ accProb p x m := by
  unfold accProb
  positivity

/-- Acceptance probability is at most `1`. -/
theorem accProb_le_one (p : WordProg) (x : Word) (m : Nat) : accProb p x m ≤ 1 := by
  unfold accProb
  have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast acceptCount_le p x m

/-- Exact complement probability law: `accProb (WordProg.not p) x m = 1 - accProb p x m`. -/
theorem accProb_not (p : WordProg) (x : Word) (m : Nat) :
    accProb (WordProg.not p) x m = 1 - accProb p x m := by
  unfold accProb acceptCount
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  have hsum :
      (Finset.univ.filter fun r : Fin (2 ^ m) =>
        (WordProg.not p).eval (pairWord x (natToBits m r.val)) = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ m) =>
        p.eval (pairWord x (natToBits m r.val)) = true).card = 2 ^ m := by
    have hcomp :
        (Finset.univ.filter fun r : Fin (2 ^ m) =>
          (WordProg.not p).eval (pairWord x (natToBits m r.val)) = true) =
        (Finset.univ.filter fun r : Fin (2 ^ m) =>
          ¬ (p.eval (pairWord x (natToBits m r.val)) = true)) := by
      ext r
      simp [WordProg.eval]
    rw [hcomp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsumQ :
      ((Finset.univ.filter fun r : Fin (2 ^ m) =>
        (WordProg.not p).eval (pairWord x (natToBits m r.val)) = true).card : ℚ) +
      ((Finset.univ.filter fun r : Fin (2 ^ m) =>
        p.eval (pairWord x (natToBits m r.val)) = true).card : ℚ) = (2 ^ m : ℚ) := by
    exact_mod_cast hsum
  field_simp [hpos]
  linarith

/-- Zero-coin acceptance probability is `1` when `p` accepts `(x, [])` and `0` otherwise. -/
theorem accProb_zero_coins (p : WordProg) (x : Word) :
    accProb p x 0 = if p.eval (pairWord x []) = true then 1 else 0 := by
  unfold accProb acceptCount
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by simp⟩} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    have := r.isLt
    simp at this
    omega
  rw [huniv]
  by_cases h : p.eval (pairWord x []) = true
  · simp [natToBits, h]
  · simp [natToBits, h]

/-- If `p` accepts `(x, r)` for every `r` of length `m`, then `accProb p x m = 1`. -/
theorem accProb_eq_one_of_forall {p : WordProg} {x : Word} {m : Nat}
    (h : ∀ r : Word, r.length = m → p.eval (pairWord x r) = true) :
    accProb p x m = 1 := by
  unfold accProb acceptCount
  have hflt : (Finset.univ.filter fun r : Fin (2 ^ m) =>
      p.eval (pairWord x (natToBits m r.val)) = true) = Finset.univ := by
    ext r
    simp [h _ (natToBits_length m r.val)]
  rw [hflt, Finset.card_univ, Fintype.card_fin]
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  exact div_self hpos

/-- If `p` rejects `(x, r)` for every `r` of length `m`, then `accProb p x m = 0`. -/
theorem accProb_eq_zero_of_forall {p : WordProg} {x : Word} {m : Nat}
    (h : ∀ r : Word, r.length = m → p.eval (pairWord x r) = false) :
    accProb p x m = 0 := by
  unfold accProb acceptCount
  have hflt : (Finset.univ.filter fun r : Fin (2 ^ m) =>
      p.eval (pairWord x (natToBits m r.val)) = true) = ∅ := by
    ext r
    simp [h _ (natToBits_length m r.val)]
  rw [hflt]
  simp

/-- Exact invariance of `accProb` under extending the coin tape with unused random bits: if `q`
depends on the `M`-bit coin tape only through its first `m ≤ M` bits via `p` on `x'`, then
`accProb q y M = accProb p x' m`. -/
theorem accProb_eq_of_take {p q : WordProg} {x' y : Word} {m M : Nat} (hle : m ≤ M)
    (hagree : ∀ R : Word, R.length = M →
      q.eval (pairWord y R) = p.eval (pairWord x' (R.take m))) :
    accProb q y M = accProb p x' m := by
  unfold accProb acceptCount
  have hcard :
      (Finset.univ.filter fun r : Fin (2 ^ M) =>
        q.eval (pairWord y (natToBits M r.val)) = true).card =
      (Finset.univ.filter fun r : Fin (2 ^ m) =>
        p.eval (pairWord x' (natToBits m r.val)) = true).card * 2 ^ (M - m) := by
    have heq :
        (Finset.univ.filter fun r : Fin (2 ^ M) =>
          q.eval (pairWord y (natToBits M r.val)) = true) =
        (Finset.univ.filter fun r : Fin (2 ^ M) =>
          p.eval (pairWord x' (natToBits m (truncCoins hle r).val)) = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hagree _ (natToBits_length M r.val), natToBits_take hle]
      rfl
    rw [heq]
    exact card_filter_truncCoins hle (fun r => p.eval (pairWord x' (natToBits m r.val)))
  rw [hcard]
  have hpow : (2 ^ M : ℚ) = (2 ^ m : ℚ) * (2 ^ (M - m) : ℚ) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hpos1 : (2 ^ m : ℚ) ≠ 0 := by positivity
  have hpos2 : (2 ^ (M - m) : ℚ) ≠ 0 := by positivity
  push_cast
  rw [hpow]
  field_simp [hpos1, hpos2]

/-- Positive acceptance probability implies existence of an accepting coin string of length `m`. -/
theorem exists_accepting_coin_of_accProb_pos {p : WordProg} {x : Word} {m : Nat}
    (hpos : 0 < accProb p x m) :
    ∃ r : Word, r.length = m ∧ p.eval (pairWord x r) = true := by
  unfold accProb at hpos
  have hden : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hnum : (0 : ℚ) < (acceptCount p x m : ℚ) := (div_pos_iff_of_pos_right hden).mp hpos
  have hcnt : 0 < acceptCount p x m := by exact_mod_cast hnum
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcnt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact ⟨natToBits m r.val, natToBits_length m r.val, hr⟩

/-- Zero acceptance probability implies no coin string of length `m` is accepted. -/
theorem forall_reject_of_accProb_eq_zero {p : WordProg} {x : Word} {m : Nat}
    (hz : accProb p x m = 0) :
    ∀ r : Word, r.length = m → p.eval (pairWord x r) = false := by
  unfold accProb at hz
  have hden : (2 ^ m : ℚ) ≠ 0 := by positivity
  have hnum : (acceptCount p x m : ℚ) = 0 := (div_eq_zero_iff.mp hz).resolve_right hden
  have hcnt : acceptCount p x m = 0 := by exact_mod_cast hnum
  have hempty : (Finset.univ.filter fun r : Fin (2 ^ m) =>
      p.eval (pairWord x (natToBits m r.val)) = true) = ∅ :=
    Finset.card_eq_zero.mp hcnt
  intro r hr
  let idx : Fin (2 ^ m) := ⟨bitsToNat r, hr ▸ bitsToNat_lt_two_pow r⟩
  have hmem : idx ∉ (Finset.univ.filter fun r : Fin (2 ^ m) =>
      p.eval (pairWord x (natToBits m r.val)) = true) := by
    rw [hempty]; exact Finset.notMem_empty idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hmem
  have hbits : natToBits m (bitsToNat r) = r := by
    rw [← hr]; exact natToBits_bitsToNat r
  rw [hbits] at hmem
  cases h : p.eval (pairWord x r) with
  | false => rfl
  | true => exact absurd h hmem

/-- `PolyBound` is countable (equivalent to `Nat × Nat`). -/
instance : Countable PolyBound :=
  Function.Injective.countable (f := fun p : PolyBound => (p.coeff, p.deg)) fun a b h => by
    cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl

/-- Self-contained injective Gödel encoding of `List Nat` into `Nat`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Injectivity of `encodeNatList`. -/
theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [encodeNatList] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [encodeNatList] at h
    | cons b bs =>
      simp only [encodeNatList, Nat.add_right_cancel_iff] at h
      have hu := congrArg Nat.unpair h
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      rw [hu.1, ih hu.2]

/-- Encoding `WordProg` into `Nat` via a finitary Gödel code, proving `Countable WordProg`. -/
def WordProg.encodeNat : WordProg → Nat
  | .const b => Nat.pair 0 (if b then 1 else 0)
  | .bitAt idx => Nat.pair 1 idx
  | .lenLe k => Nat.pair 2 k
  | .eqWord w => Nat.pair 3 (Nat.pair w.length (bitsToNat w))
  | .dfaTable init stepF stepT accept =>
      Nat.pair 4 (Nat.pair init (Nat.pair (encodeNatList stepF)
        (Nat.pair (encodeNatList stepT) (Nat.pair accept.length (bitsToNat accept)))))
  | .not p => Nat.pair 5 p.encodeNat
  | .and p q => Nat.pair 6 (Nat.pair p.encodeNat q.encodeNat)
  | .or p q => Nat.pair 7 (Nat.pair p.encodeNat q.encodeNat)
  | .ite c t e => Nat.pair 8 (Nat.pair c.encodeNat (Nat.pair t.encodeNat e.encodeNat))
  | .fstProj p => Nat.pair 9 p.encodeNat
  | .sndProj p => Nat.pair 10 p.encodeNat
  | .prefixVerify wLen V => Nat.pair 11 (Nat.pair (Nat.pair wLen.coeff wLen.deg) V.encodeNat)
  | .majRepeat kHalf rPoly p =>
      Nat.pair 12 (Nat.pair (Nat.pair kHalf.coeff kHalf.deg)
        (Nat.pair (Nat.pair rPoly.coeff rPoly.deg) p.encodeNat))
  | .orRepeat kPoly rPoly p =>
      Nat.pair 13 (Nat.pair (Nat.pair kPoly.coeff kPoly.deg)
        (Nat.pair (Nat.pair rPoly.coeff rPoly.deg) p.encodeNat))
  | .andRepeat kPoly rPoly p =>
      Nat.pair 14 (Nat.pair (Nat.pair kPoly.coeff kPoly.deg)
        (Nat.pair (Nat.pair rPoly.coeff rPoly.deg) p.encodeNat))
  | .unpadExp padPoly rExpPoly p =>
      Nat.pair 15 (Nat.pair (Nat.pair padPoly.coeff padPoly.deg)
        (Nat.pair (Nat.pair rExpPoly.coeff rExpPoly.deg) p.encodeNat))
  | .padExpCall padPoly p =>
      Nat.pair 16 (Nat.pair (Nat.pair padPoly.coeff padPoly.deg) p.encodeNat)
  | .prefixSearch wLen bLen rM V M =>
      Nat.pair 17 (Nat.pair (Nat.pair wLen.coeff wLen.deg)
        (Nat.pair (Nat.pair bLen.coeff bLen.deg)
          (Nat.pair (Nat.pair rM.coeff rM.deg) (Nat.pair V.encodeNat M.encodeNat))))
  | .cnfEval => Nat.pair 18 0
  | .pairLenGuardR wLen V => Nat.pair 19 (Nat.pair (Nat.pair wLen.coeff wLen.deg) V.encodeNat)

/-- Helper: `PolyBound` pair encoding is injective. -/
private theorem poly_pair_inj {a b : PolyBound}
    (h : Nat.pair a.coeff a.deg = Nat.pair b.coeff b.deg) : a = b := by
  have h1 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
  cases a; cases b; rcases h1 with ⟨rfl, rfl⟩; rfl

/-- Helper: word `(length, bitsToNat)` pair encoding is injective. -/
private theorem word_pair_inj {a b : Word}
    (h : Nat.pair a.length (bitsToNat a) = Nat.pair b.length (bitsToNat b)) : a = b := by
  have h1 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
  rw [← natToBits_bitsToNat a, h1.1, h1.2, natToBits_bitsToNat]

/-- Injectivity of `WordProg.encodeNat`. -/
theorem WordProg.encodeNat_injective : Function.Injective WordProg.encodeNat := by
  intro p q h
  induction p generalizing q with
  | const b₁ =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rcases hu with ⟨_, hb⟩
    cases b₁ <;> cases ‹Bool› <;> simp_all
  | bitAt i₁ =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rcases hu with ⟨_, rfl⟩; rfl
  | lenLe k₁ =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rcases hu with ⟨_, rfl⟩; rfl
  | eqWord w₁ =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rw [word_pair_inj hu.2]
  | dfaTable i₁ sF₁ sT₁ a₁ =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    have h3 := congrArg Nat.unpair h2.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h3
    rw [h1.1, encodeNatList_injective h2.1, encodeNatList_injective h3.1, word_pair_inj h3.2]
  | not p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rw [ih hu.2]
  | and p₁ q₁ ihp ihq =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [ihp h1.1, ihq h1.2]
  | or p₁ q₁ ihp ihq =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [ihp h1.1, ihq h1.2]
  | ite c₁ t₁ e₁ ihc iht ihe =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [ihc h1.1, iht h2.1, ihe h2.2]
  | fstProj p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rw [ih hu.2]
  | sndProj p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    rw [ih hu.2]
  | prefixVerify w₁ V₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [poly_pair_inj h1.1, ih h1.2]
  | majRepeat k₁ r₁ p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [poly_pair_inj h1.1, poly_pair_inj h2.1, ih h2.2]
  | orRepeat k₁ r₁ p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [poly_pair_inj h1.1, poly_pair_inj h2.1, ih h2.2]
  | andRepeat k₁ r₁ p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [poly_pair_inj h1.1, poly_pair_inj h2.1, ih h2.2]
  | unpadExp pad₁ r₁ p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [poly_pair_inj h1.1, poly_pair_inj h2.1, ih h2.2]
  | padExpCall pad₁ p₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [poly_pair_inj h1.1, ih h1.2]
  | prefixSearch w₁ b₁ r₁ V₁ M₁ ihV ihM =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    have h3 := congrArg Nat.unpair h2.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h3
    have h4 := congrArg Nat.unpair h3.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h4
    rw [poly_pair_inj h1.1, poly_pair_inj h2.1, poly_pair_inj h3.1, ihV h4.1, ihM h4.2]
  | cnfEval =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      try (have hu := congrArg Nat.unpair h; simp only [Nat.unpair_pair, Prod.mk.injEq] at hu; omega)
    rfl
  | pairLenGuardR w₁ V₁ ih =>
    cases q <;> simp only [WordProg.encodeNat] at h <;>
      have hu := congrArg Nat.unpair h <;> simp only [Nat.unpair_pair, Prod.mk.injEq] at hu <;>
      try omega
    have h1 := congrArg Nat.unpair hu.2; simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    rw [poly_pair_inj h1.1, ih h1.2]

/-- `WordProg` is countable via `WordProg.encodeNat`. -/
instance : Countable WordProg :=
  Function.Injective.countable WordProg.encodeNat_injective

/-! ## Section 5: Randomized, Promise, Interactive, Exponential, and Advice Classes -/

/-- Uniform deterministic polynomial time (`P`): decided by a `WordProg` running within a
`PolyBound` step budget. -/
def InP (L : Language) : Prop :=
  ∃ (p : WordProg) (T : PolyBound),
    ∀ x : Word, p.steps x ≤ T.eval x.length ∧ p.eval x = L x

open Classical in
/-- Non-triviality of `InP`: by diagonalization against `WordProg.encodeNat`, there exists a
language `L : Language` outside `InP` (in fact not decided by any `WordProg` at all). -/
theorem exists_language_not_inP : ∃ L : Language, ¬ InP L := by
  let diag : Language := fun x =>
    if h : ∃ p : WordProg, p.encodeNat = x.length then
      !(Classical.choose h).eval x
    else false
  refine ⟨diag, ?_⟩
  rintro ⟨p, _, hp⟩
  let x : Word := List.replicate p.encodeNat true
  have hxlen : x.length = p.encodeNat := List.length_replicate
  have hex : ∃ q : WordProg, q.encodeNat = x.length := ⟨p, hxlen.symm⟩
  have hchoose : Classical.choose hex = p :=
    WordProg.encodeNat_injective ((Classical.choose_spec hex).trans hxlen)
  have heval := (hp x).2
  simp only [diag, hex, ↓reduceDIte, hchoose] at heval
  cases h : p.eval x <;> simp [h] at heval

/-- One-sided-error randomized polynomial time (`RP`): accepts YES instances with probability at
least `1 / 2` and rejects every NO instance with probability `1` (`accProb = 0`). -/
def InRP (L : Language) : Prop :=
  ∃ (p : WordProg) (rPoly T : PolyBound),
    (∀ x r : Word, r.length = rPoly.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → (1 : ℚ) / 2 ≤ accProb p x (rPoly.eval x.length)) ∧
      (L x = false → accProb p x (rPoly.eval x.length) = 0))

/-- Co-randomized polynomial time (`co-RP`): accepts every YES instance with probability `1` and
accepts NO instances with probability at most `1 / 2`. -/
def InCoRP (L : Language) : Prop :=
  ∃ (p : WordProg) (rPoly T : PolyBound),
    (∀ x r : Word, r.length = rPoly.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → accProb p x (rPoly.eval x.length) = 1) ∧
      (L x = false → accProb p x (rPoly.eval x.length) ≤ (1 : ℚ) / 2))

/-- Zero-error Las Vegas polynomial time (`LasVegasZPP`): represented by a disjoint pair of
certifying `WordProg`s `(pYes, pNo)` that never falsely certify an opposite answer and certify the
true answer with probability at least `1 / 2`. -/
def InLasVegasZPP (L : Language) : Prop :=
  ∃ (pYes pNo : WordProg) (rPoly T : PolyBound),
    (∀ x r : Word, r.length = rPoly.eval x.length →
      pYes.steps (pairWord x r) ≤ T.eval x.length ∧
      pNo.steps (pairWord x r) ≤ T.eval x.length ∧
      ¬ (pYes.eval (pairWord x r) = true ∧ pNo.eval (pairWord x r) = true)) ∧
    (∀ x : Word,
      (L x = true → (1 : ℚ) / 2 ≤ accProb pYes x (rPoly.eval x.length) ∧
        accProb pNo x (rPoly.eval x.length) = 0) ∧
      (L x = false → (1 : ℚ) / 2 ≤ accProb pNo x (rPoly.eval x.length) ∧
        accProb pYes x (rPoly.eval x.length) = 0))

/-- Zero-error probabilistic polynomial time (`ZPP = RP ∩ co-RP`). -/
def InZPP (L : Language) : Prop :=
  InRP L ∧ InCoRP L

/-- Bounded-error probabilistic polynomial time (`BPP`): two-sided error at most `1 / 3` on every
total input word. -/
def InBPP (L : Language) : Prop :=
  ∃ (p : WordProg) (rPoly T : PolyBound),
    (∀ x r : Word, r.length = rPoly.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → (2 : ℚ) / 3 ≤ accProb p x (rPoly.eval x.length)) ∧
      (L x = false → accProb p x (rPoly.eval x.length) ≤ (1 : ℚ) / 3))

/-- Promise deterministic polynomial time (`PromiseP`): a polynomial-time `WordProg` separating
`P.yes` and `P.no`. -/
def InPromiseP (P : PromiseProblem) : Prop :=
  ∃ (p : WordProg) (T : PolyBound),
    (∀ x : Word, p.steps x ≤ T.eval x.length) ∧ SolvesPromise p.eval P

/-- Promise bounded-error probabilistic polynomial time (`PromiseBPP`): a polynomial-time
randomized `WordProg` accepting `P.yes` with probability `≥ 2 / 3` and `P.no` with probability
`≤ 1 / 3`, with no gap requirement outside `P.yes ∪ P.no`. -/
def InPromiseBPP (P : PromiseProblem) : Prop :=
  ∃ (p : WordProg) (rPoly T : PolyBound),
    (∀ x r : Word, r.length = rPoly.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word, P.yes x → (2 : ℚ) / 3 ≤ accProb p x (rPoly.eval x.length)) ∧
    (∀ x : Word, P.no x → accProb p x (rPoly.eval x.length) ≤ (1 : ℚ) / 3)

/-- The promise derandomization hypothesis `PromiseBPP ⊆ PromiseP`. -/
def PromiseBPPInPromiseP : Prop :=
  ∀ P : PromiseProblem, InPromiseBPP P → InPromiseP P

/-- Nondeterministic polynomial time (`NP`): polynomial-length witness checked deterministically
in polynomial time. -/
def InNP (L : Language) : Prop :=
  ∃ (V : WordProg) (wLen T : PolyBound),
    (∀ x w : Word, w.length = wLen.eval x.length →
      V.steps (pairWord x w) ≤ T.eval x.length) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = wLen.eval x.length ∧ V.eval (pairWord x w) = true)

/-- Co-nondeterministic polynomial time (`co-NP`). -/
def InCoNP (L : Language) : Prop :=
  InNP (complLang L)

/-- Merlin–Arthur games (`MA`): Merlin supplies a polynomial-length witness `w` and Arthur runs a
polynomial-time randomized verifier `V` on `pairWord x w`. Note that on `L x = true`, invalid
witnesses `w'` are NOT constrained to obey the `2/3` vs. `1/3` gap! -/
def InMA (L : Language) : Prop :=
  ∃ (V : WordProg) (wLen rPoly T : PolyBound),
    (∀ x w r : Word, w.length = wLen.eval x.length →
      r.length = rPoly.eval (pairWord x w).length →
      V.steps (pairWord (pairWord x w) r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → ∃ w : Word, w.length = wLen.eval x.length ∧
        (2 : ℚ) / 3 ≤ accProb V (pairWord x w) (rPoly.eval (pairWord x w).length)) ∧
      (L x = false → ∀ w : Word, w.length = wLen.eval x.length →
        accProb V (pairWord x w) (rPoly.eval (pairWord x w).length) ≤ (1 : ℚ) / 3))

/-- Total-gap Merlin–Arthur (`TotalGapMA`): an `MA` verifier whose acceptance probability obeys
the `[0, 1/3] ∪ [2/3, 1]` gap on EVERY input word `z` (not only on valid witnesses). This models
witness systems with deterministic or `co-NP` validity checks eliminating cheated intermediate
acceptance probabilities. -/
def InTotalGapMA (L : Language) : Prop :=
  ∃ (V : WordProg) (wLen rPoly T : PolyBound),
    (∀ z r : Word, r.length = rPoly.eval z.length →
      V.steps (pairWord z r) ≤ T.eval z.length) ∧
    (∀ z : Word,
      (2 : ℚ) / 3 ≤ accProb V z (rPoly.eval z.length) ∨
      accProb V z (rPoly.eval z.length) ≤ (1 : ℚ) / 3) ∧
    (∀ x : Word,
      (L x = true → ∃ w : Word, w.length = wLen.eval x.length ∧
        (2 : ℚ) / 3 ≤ accProb V (pairWord x w) (rPoly.eval (pairWord x w).length)) ∧
      (L x = false → ∀ w : Word, w.length = wLen.eval x.length →
        accProb V (pairWord x w) (rPoly.eval (pairWord x w).length) ≤ (1 : ℚ) / 3))

/-- Deterministic exponential time (`EXP = DTIME(2^{poly(n)})`). -/
def InEXP (L : Language) : Prop :=
  ∃ (p : WordProg) (T : ExpBound),
    ∀ x : Word, p.steps x ≤ T.eval x.length ∧ p.eval x = L x

/-- One-sided-error randomized exponential time (`RPEXP`). -/
def InRPEXP (L : Language) : Prop :=
  ∃ (p : WordProg) (rExp T : ExpBound),
    (∀ x r : Word, r.length = rExp.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → (1 : ℚ) / 2 ≤ accProb p x (rExp.eval x.length)) ∧
      (L x = false → accProb p x (rExp.eval x.length) = 0))

/-- Co-randomized exponential time (`co-RPEXP`). -/
def InCoRPEXP (L : Language) : Prop :=
  ∃ (p : WordProg) (rExp T : ExpBound),
    (∀ x r : Word, r.length = rExp.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → accProb p x (rExp.eval x.length) = 1) ∧
      (L x = false → accProb p x (rExp.eval x.length) ≤ (1 : ℚ) / 2))

/-- Zero-error randomized exponential time (`ZPEXP = RPEXP ∩ co-RPEXP`). -/
def InZPEXP (L : Language) : Prop :=
  InRPEXP L ∧ InCoRPEXP L

/-- Bounded-error probabilistic exponential time (`BPEXP`). -/
def InBPEXP (L : Language) : Prop :=
  ∃ (p : WordProg) (rExp T : ExpBound),
    (∀ x r : Word, r.length = rExp.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true → (2 : ℚ) / 3 ≤ accProb p x (rExp.eval x.length)) ∧
      (L x = false → accProb p x (rExp.eval x.length) ≤ (1 : ℚ) / 3))

/-- Non-uniform polynomial time with polynomial advice (`P/poly`): a uniform polynomial-time
`WordProg` assisted by an advice string `advice n` depending only on the input length `n`. -/
def InPPoly (L : Language) : Prop :=
  ∃ (D : WordProg) (aLen T : PolyBound) (advice : Nat → Word),
    (∀ n : Nat, (advice n).length = aLen.eval n) ∧
    (∀ x : Word,
      D.steps (pairWord x (advice x.length)) ≤ T.eval x.length ∧
      D.eval (pairWord x (advice x.length)) = L x)

/-- Concrete `CNF-SAT` belongs to `InNP`, witnessed by `WordProg.cnfEval` with linear witness
length `n + 1` and quadratic evaluation time. -/
theorem cnfSATLang_inNP : InNP cnfSATLang := by
  refine ⟨.cnfEval, PolyBound.linear 1, ⟨16, 2⟩, ?_, ?_⟩
  · intro x w hw
    simp only [WordProg.steps, pairWord_length, PolyBound.eval, PolyBound.linear,
      one_mul, pow_one] at hw ⊢
    rw [hw]
    nlinarith
  · intro x
    simp only [cnfSATLang, WordProg.eval, unpairWord_pairWord]
    cases hd : decodeCNF x with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ h; exact False.elim h
    | some φ =>
      rw [decideCNF_iff]
      have hnv : φ.numVars ≤ x.length := decodeCNF_numVars_le hd
      constructor
      · rintro ⟨α, hlen, heval⟩
        refine ⟨α ++ List.replicate (x.length + 1 - φ.numVars) false, ?_, ?_⟩
        · simp [PolyBound.eval_linear, hlen]; omega
        · have hle : φ.numVars ≤ (α ++ List.replicate (x.length + 1 - φ.numVars) false).length := by
            simp [hlen]
          have htake : (α ++ List.replicate (x.length + 1 - φ.numVars) false).take φ.numVars = α := by
            rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
          simp only [hle, ↓reduceIte, htake, heval]
      · rintro ⟨w, hw, heval⟩
        simp only [PolyBound.eval_linear, one_mul] at hw
        have hle : φ.numVars ≤ w.length := by omega
        simp only [hle, ↓reduceIte] at heval
        exact ⟨w.take φ.numVars, by rw [List.length_take]; omega, heval⟩

/-! ## Section 6: Exact Rational Amplification Engine (`OR`, `AND`, and MGF-Chernoff Majority) -/

/-- Exact product-space counting identity for independent Boolean trials on `Fin k → Fin (2 ^ m)`:
if `S : Finset (Fin (2 ^ m))` has cardinality `c`, the number of tuples avoiding `S` in every
coordinate is `(2 ^ m - c) ^ k`. -/
theorem card_filter_forall_not_mem {k m : Nat} (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = false).card =
      (Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card ^ k := by
  let A : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => P r = false
  have hpi :
      (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = false) =
      Fintype.piFinset (fun _ : Fin k => A) := by
    ext f
    simp [A, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [Finset.prod_const, A]

/-- Exact product-space counting identity for `AND`-trials: the number of tuples where every
coordinate satisfies `P` is `c ^ k`. -/
theorem card_filter_forall_mem {k m : Nat} (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = true).card =
      (Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card ^ k := by
  let A : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => P r = true
  have hpi :
      (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = true) =
      Fintype.piFinset (fun _ : Fin k => A) := by
    ext f
    simp [A, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [Finset.prod_const, A]

/-- Exact `AND`-amplification formula: `accProb (andRepeat kPoly rPoly p) x (k * m) = (accProb p x m) ^ k`. -/
theorem andRepeat_accProb (kPoly rPoly : PolyBound) (p : WordProg) (x : Word) :
    accProb (WordProg.andRepeat kPoly rPoly p) x (kPoly.eval x.length * rPoly.eval x.length) =
      (accProb p x (rPoly.eval x.length)) ^ (kPoly.eval x.length) := by
  set k := kPoly.eval x.length
  set m := rPoly.eval x.length
  unfold accProb acceptCount
  let P : Fin (2 ^ m) → Bool := fun r => p.eval (pairWord x (natToBits m r.val))
  have hcard :
      (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        (WordProg.andRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = true).card =
      (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = true).card := by
    refine Finset.card_bij (fun r _ => splitCoinsEquiv k m r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        List.all_eq_true, List.mem_range] at hr ⊢
      intro j
      have hj := hr j.val j.isLt
      simpa [P, k, m, natToBits_slice_eq_splitCoins] using hj
    · intro r₁ _ r₂ _ heq
      exact (splitCoinsEquiv k m).injective heq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨(splitCoinsEquiv k m).symm f, ?_, (splitCoinsEquiv k m).apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        List.all_eq_true, List.mem_range]
      intro j hj
      have hfj := hf ⟨j, hj⟩
      have hslice := natToBits_slice_eq_splitCoins k m ((splitCoinsEquiv k m).symm f) ⟨j, hj⟩
      rw [(splitCoinsEquiv k m).apply_symm_apply] at hslice
      simpa [P, k, m, hslice] using hfj
  rw [hcard, card_filter_forall_mem]
  have hpow : (2 ^ (k * m) : ℚ) = ((2 ^ m : ℚ)) ^ k := by
    rw [← pow_mul, mul_comm]
  rw [hpow, div_pow]
  push_cast
  rfl

/-- Exact `OR`-amplification formula:
`accProb (orRepeat kPoly rPoly p) x (k * m) = 1 - (1 - accProb p x m) ^ k`. -/
theorem orRepeat_accProb (kPoly rPoly : PolyBound) (p : WordProg) (x : Word) :
    accProb (WordProg.orRepeat kPoly rPoly p) x (kPoly.eval x.length * rPoly.eval x.length) =
      1 - (1 - accProb p x (rPoly.eval x.length)) ^ (kPoly.eval x.length) := by
  set k := kPoly.eval x.length
  set m := rPoly.eval x.length
  unfold accProb acceptCount
  let P : Fin (2 ^ m) → Bool := fun r => p.eval (pairWord x (natToBits m r.val))
  have hneg :
      (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = false).card =
      (Finset.univ.filter fun f : Fin k → Fin (2 ^ m) => ∀ j : Fin k, P (f j) = false).card := by
    refine Finset.card_bij (fun r _ => splitCoinsEquiv k m r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        List.any_eq_false, List.mem_range, Bool.not_eq_true] at hr ⊢
      intro j
      have hj := hr j.val j.isLt
      simpa [P, k, m, natToBits_slice_eq_splitCoins] using hj
    · intro r₁ _ r₂ _ heq
      exact (splitCoinsEquiv k m).injective heq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨(splitCoinsEquiv k m).symm f, ?_, (splitCoinsEquiv k m).apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        List.any_eq_false, List.mem_range, Bool.not_eq_true]
      intro j hj
      have hfj := hf ⟨j, hj⟩
      have hslice := natToBits_slice_eq_splitCoins k m ((splitCoinsEquiv k m).symm f) ⟨j, hj⟩
      rw [(splitCoinsEquiv k m).apply_symm_apply] at hslice
      simpa [P, k, m, hslice] using hfj
  have hcomp_tot :
      (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = false).card =
      2 ^ (k * m) := by
    have hfl :
        (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
          (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = false) =
        (Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
          ¬ ((WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = true)) := by
      ext r; simp
    rw [hfl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hcomp_one :
      (Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card = 2 ^ m := by
    have hfl :
        (Finset.univ.filter fun r : Fin (2 ^ m) => P r = false) =
        (Finset.univ.filter fun r : Fin (2 ^ m) => ¬ (P r = true)) := by
      ext r; simp
    rw [hfl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [card_filter_forall_not_mem] at hneg
  have hpos_m : (2 ^ m : ℚ) ≠ 0 := by positivity
  have hpos_km : (2 ^ (k * m) : ℚ) ≠ 0 := by positivity
  have hpow : (2 ^ (k * m) : ℚ) = ((2 ^ m : ℚ)) ^ k := by
    rw [← pow_mul, mul_comm]
  have hq1 : ((Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
        (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = true).card : ℚ) =
      (2 ^ (k * m) : ℚ) - ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card : ℚ) ^ k := by
    have htmp : ((Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
          (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = true).card : ℚ) +
        ((Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
          (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = false).card : ℚ) =
        (2 ^ (k * m) : ℚ) := by exact_mod_cast hcomp_tot
    have hnegQ : ((Finset.univ.filter fun r : Fin (2 ^ (k * m)) =>
          (WordProg.orRepeat kPoly rPoly p).eval (pairWord x (natToBits (k * m) r.val)) = false).card : ℚ) =
        ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card : ℚ) ^ k := by
      exact_mod_cast hneg
    linarith
  have hq2 : ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card : ℚ) =
      (2 ^ m : ℚ) - ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ) := by
    have htmp : ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ) +
        ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = false).card : ℚ) = (2 ^ m : ℚ) := by
      exact_mod_cast hcomp_one
    linarith
  rw [hq1, hq2, sub_div, div_self hpos_km, hpow, ← div_pow]
  congr 2
  rw [sub_div, div_self hpos_m]

/-- Helper identity for the purely rational moment-generating function over `Fin n → Fin (2 ^ m)`:
`∑_{f} 2^{count(f)} = (2 ^ m + c) ^ n`, where `c` is the number of accepting tapes in one trial. -/
theorem sum_two_pow_hits {n m : Nat} (P : Fin (2 ^ m) → Bool) :
    (∑ f : Fin n → Fin (2 ^ m),
      (2 : ℚ) ^ ((Finset.univ.filter fun j : Fin n => P (f j) = true).card)) =
      ((2 ^ m : ℚ) + ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ)) ^ n := by
  have hfactor : ∀ f : Fin n → Fin (2 ^ m),
      (2 : ℚ) ^ ((Finset.univ.filter fun j : Fin n => P (f j) = true).card) =
        ∏ j : Fin n, (if P (f j) = true then (2 : ℚ) else 1) := by
    intro f
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Fin (2 ^ m)) => if P r = true then (2 : ℚ) else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hcomp :
      (Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ m) => ¬ (P r = true)).card = 2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hcompQ :
      ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ) +
      ((Finset.univ.filter fun r : Fin (2 ^ m) => ¬ (P r = true)).card : ℚ) = (2 ^ m : ℚ) := by
    exact_mod_cast hcomp
  linarith

/-- List-range hit count matches `Fin n` filter cardinality. -/
theorem range_filter_card_eq_fin_card {n : Nat} (Q : Fin n → Bool) :
    ((List.range n).filter fun j => if h : j < n then Q ⟨j, h⟩ else false).length =
      (Finset.univ.filter fun j : Fin n => Q j = true).card := by
  have h1 :
      ((List.range n).filter fun j => if h : j < n then Q ⟨j, h⟩ else false).length =
      ((Finset.range n).filter fun j => if h : j < n then Q ⟨j, h⟩ = true else False).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hj, hq⟩; refine ⟨hj, ?_⟩; simpa [hj] using hq
    · rintro ⟨hj, hq⟩; refine ⟨hj, ?_⟩; simpa [hj] using hq
  rw [h1]
  refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)⟩)
    ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hr, hq⟩
    have hlt := Finset.mem_range.mp hr
    simp only [hlt, ↓reduceDIte] at hq
    simp [hq]
  · intro j₁ _ j₂ _ heq
    exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.val, ?_, by ext; rfl⟩
    simp [Finset.mem_filter, Finset.mem_range, j.isLt, hj]

/-- **Purely Rational MGF-Chernoff Upper Bound for Odd Majority (`majRepeat`):**
If a single trial accepts with probability `p ≤ 1 / 3`, then `(2 * k + 1)`-trial majority accepts
with probability at most `(2 / 3) * (8 / 9) ^ k`. -/
theorem majRepeat_accProb_le (kHalf rPoly : PolyBound) (p : WordProg) (x : Word)
    (hle : accProb p x (rPoly.eval x.length) ≤ (1 : ℚ) / 3) :
    accProb (WordProg.majRepeat kHalf rPoly p) x
        ((2 * kHalf.eval x.length + 1) * rPoly.eval x.length) ≤
      ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (kHalf.eval x.length) := by
  set k := kHalf.eval x.length
  set n := 2 * k + 1
  set m := rPoly.eval x.length
  let P : Fin (2 ^ m) → Bool := fun r => p.eval (pairWord x (natToBits m r.val))
  let hits : (Fin n → Fin (2 ^ m)) → Nat := fun f =>
    (Finset.univ.filter fun j : Fin n => P (f j) = true).card
  have hcard :
      acceptCount (WordProg.majRepeat kHalf rPoly p) x (n * m) =
      (Finset.univ.filter fun f : Fin n → Fin (2 ^ m) => k < hits f).card := by
    unfold acceptCount
    refine Finset.card_bij (fun r _ => splitCoinsEquiv n m r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        decide_eq_true_eq] at hr ⊢
      have hcnt :
          ((List.range n).filter fun j =>
            p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))).length =
          hits (splitCoinsEquiv n m r) := by
        have hfl :
            (List.range n).filter (fun j =>
              p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))) =
            (List.range n).filter (fun j =>
              if h : j < n then P (splitCoinsEquiv n m r ⟨j, h⟩) else false) := by
          refine List.filter_congr ?_
          intro j hj
          have hlt : j < n := List.mem_range.mp hj
          simp only [hlt, ↓reduceDIte, P]
          rw [natToBits_slice_eq_splitCoins n m r ⟨j, hlt⟩]
        rw [hfl]
        exact range_filter_card_eq_fin_card (fun j => P (splitCoinsEquiv n m r j))
      simpa [k, n, m, hcnt] using hr
    · intro r₁ _ r₂ _ heq
      exact (splitCoinsEquiv n m).injective heq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨(splitCoinsEquiv n m).symm f, ?_, (splitCoinsEquiv n m).apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, unpairWord_pairWord,
        decide_eq_true_eq]
      have hcnt :
          ((List.range n).filter fun j =>
            p.eval (pairWord x (((natToBits (n * m) ((splitCoinsEquiv n m).symm f).val).drop
              (j * m)).take m))).length = hits f := by
        have hfl :
            (List.range n).filter (fun j =>
              p.eval (pairWord x (((natToBits (n * m) ((splitCoinsEquiv n m).symm f).val).drop
                (j * m)).take m))) =
            (List.range n).filter (fun j => if h : j < n then P (f ⟨j, h⟩) else false) := by
          refine List.filter_congr ?_
          intro j hj
          have hlt : j < n := List.mem_range.mp hj
          simp only [hlt, ↓reduceDIte, P]
          have hslice := natToBits_slice_eq_splitCoins n m ((splitCoinsEquiv n m).symm f) ⟨j, hlt⟩
          rw [(splitCoinsEquiv n m).apply_symm_apply] at hslice
          rw [hslice]
        rw [hfl]
        exact range_filter_card_eq_fin_card (fun j => P (f j))
      simpa [k, n, m, hcnt] using hf
  -- Markov's inequality on `2 ^ hits f`:
  have hmarkov :
      ((Finset.univ.filter fun f : Fin n → Fin (2 ^ m) => k < hits f).card : ℚ) * (2 : ℚ) ^ (k + 1) ≤
      ∑ f : Fin n → Fin (2 ^ m), (2 : ℚ) ^ (hits f) := by
    calc ((Finset.univ.filter fun f : Fin n → Fin (2 ^ m) => k < hits f).card : ℚ) * (2 : ℚ) ^ (k + 1)
        = ∑ _f ∈ Finset.univ.filter (fun f : Fin n → Fin (2 ^ m) => k < hits f), (2 : ℚ) ^ (k + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin (2 ^ m) => k < hits f), (2 : ℚ) ^ (hits f) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hlt : k + 1 ≤ hits f := (Finset.mem_filter.mp hf).2
          exact pow_le_pow_right₀ (by norm_num) hlt
      _ ≤ ∑ f : Fin n → Fin (2 ^ m), (2 : ℚ) ^ (hits f) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun f => by positivity
  rw [sum_two_pow_hits] at hmarkov
  have hbound_one :
      ((2 ^ m : ℚ) + ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ)) ≤
        ((4 : ℚ) / 3) * (2 ^ m : ℚ) := by
    unfold accProb acceptCount at hle
    have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    have h1 : ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ) ≤
        ((1 : ℚ) / 3) * (2 ^ m : ℚ) := (div_le_iff₀ hpos).mp hle
    linarith
  have hbound_pow :
      ((2 ^ m : ℚ) + ((Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card : ℚ)) ^ n ≤
        (((4 : ℚ) / 3) * (2 ^ m : ℚ)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbound_one n
  have hcombined :
      (acceptCount (WordProg.majRepeat kHalf rPoly p) x (n * m) : ℚ) * (2 : ℚ) ^ (k + 1) ≤
        (((4 : ℚ) / 3) ^ n) * (2 ^ (n * m) : ℚ) := by
    rw [hcard]
    have hpow2 : ((2 ^ m : ℚ)) ^ n = (2 ^ (n * m) : ℚ) := by
      rw [← pow_mul, mul_comm]
    calc ((Finset.univ.filter fun f : Fin n → Fin (2 ^ m) => k < hits f).card : ℚ) * (2 : ℚ) ^ (k + 1)
        ≤ (((4 : ℚ) / 3) * (2 ^ m : ℚ)) ^ n := le_trans hmarkov hbound_pow
      _ = ((4 : ℚ) / 3) ^ n * ((2 ^ m : ℚ)) ^ n := mul_pow _ _ _
      _ = ((4 : ℚ) / 3) ^ n * (2 ^ (n * m) : ℚ) := by rw [hpow2]
  have halg : ((4 : ℚ) / 3) ^ n / (2 : ℚ) ^ (k + 1) = ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ k := by
    have hn : n = 2 * k + 1 := rfl
    rw [hn, pow_succ, pow_succ, pow_mul]
    have hsq : ((4 : ℚ) / 3) ^ 2 = (16 : ℚ) / 9 := by norm_num
    rw [hsq]
    have hdiv : ((16 : ℚ) / 9) ^ k / (2 : ℚ) ^ k = ((8 : ℚ) / 9) ^ k := by
      rw [← div_pow]; norm_num
    calc ((16 : ℚ) / 9) ^ k * ((4 : ℚ) / 3) / ((2 : ℚ) ^ k * 2)
        = (((16 : ℚ) / 9) ^ k / (2 : ℚ) ^ k) * (((4 : ℚ) / 3) / 2) := by ring
      _ = ((8 : ℚ) / 9) ^ k * ((2 : ℚ) / 3) := by rw [hdiv]; norm_num
      _ = ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ k := by ring
  unfold accProb
  have hpos_nm : (0 : ℚ) < (2 ^ (n * m) : ℚ) := by positivity
  have hpos_k1 : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  rw [← halg, div_le_iff₀ hpos_nm]
  have hstep :
      (acceptCount (WordProg.majRepeat kHalf rPoly p) x (n * m) : ℚ) ≤
        (((4 : ℚ) / 3) ^ n * (2 ^ (n * m) : ℚ)) / (2 : ℚ) ^ (k + 1) :=
    (le_div_iff₀ hpos_k1).mpr hcombined
  calc (acceptCount (WordProg.majRepeat kHalf rPoly p) x (n * m) : ℚ)
      ≤ ((4 : ℚ) / 3) ^ n * (2 ^ (n * m) : ℚ) / (2 : ℚ) ^ (k + 1) := hstep
    _ = ((4 : ℚ) / 3) ^ n / (2 : ℚ) ^ (k + 1) * (2 ^ (n * m) : ℚ) := by ring

/-- Dual MGF-Chernoff lower bound for odd majority (`majRepeat`):
if a single trial accepts with probability `p ≥ 2 / 3`, then `(2 * k + 1)`-trial majority accepts
with probability at least `1 - (2 / 3) * (8 / 9) ^ k`. -/
theorem majRepeat_accProb_ge (kHalf rPoly : PolyBound) (p : WordProg) (x : Word)
    (hge : (2 : ℚ) / 3 ≤ accProb p x (rPoly.eval x.length)) :
    1 - ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (kHalf.eval x.length) ≤
      accProb (WordProg.majRepeat kHalf rPoly p) x
        ((2 * kHalf.eval x.length + 1) * rPoly.eval x.length) := by
  set k := kHalf.eval x.length
  set n := 2 * k + 1
  set m := rPoly.eval x.length
  have hnot_le : accProb (WordProg.not p) x m ≤ (1 : ℚ) / 3 := by
    rw [accProb_not]; linarith
  have hmaj_not := majRepeat_accProb_le kHalf rPoly (WordProg.not p) x hnot_le
  -- On an odd number `2k + 1` of trials, `majRepeat (not p) = !(majRepeat p)`.
  have hdual :
      accProb (WordProg.majRepeat kHalf rPoly (WordProg.not p)) x (n * m) =
        1 - accProb (WordProg.majRepeat kHalf rPoly p) x (n * m) := by
    rw [← accProb_not]
    unfold accProb acceptCount
    congr 3
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [WordProg.eval, WordProg.eval, WordProg.eval, unpairWord_pairWord]
    have hfl :
        (List.range n).filter (fun j =>
          p.not.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))) =
        (List.range n).filter (fun j =>
          !(p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m)))) := rfl
    change decide (k < ((List.range n).filter fun j =>
        p.not.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))).length) = true ↔
      Bool.not (decide (k < ((List.range n).filter fun j =>
        p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))).length)) = true
    rw [hfl, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    have hsum :
        ((List.range n).filter fun j =>
          !(p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m)))).length +
        ((List.range n).filter fun j =>
          p.eval (pairWord x (((natToBits (n * m) r.val).drop (j * m)).take m))).length = n := by
      have hlen : ∀ (l : List Nat) (f : Nat → Bool),
          (l.filter (fun a => !f a)).length + (l.filter f).length = l.length := by
        intro l f
        induction l with
        | nil => simp
        | cons a tl ih =>
          cases hfa : f a <;> simp [hfa] <;> omega
      rw [hlen, List.length_range]
    have hn : n = 2 * k + 1 := rfl
    omega
  rw [hdual] at hmaj_not
  linarith

/-- Concrete rational decay: `(2 / 3) * (8 / 9) ^ (6 * s) < (1 / 2) ^ s` for every `s : Nat`.
Indeed `(8 / 9) ^ 6 = 262144 / 531441 < 1 / 2`. -/
theorem chernoff_decay_lt_half_pow (s : Nat) :
    ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * s) < ((1 : ℚ) / 2) ^ s := by
  have h6 : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by norm_num
  have hpow : ((8 : ℚ) / 9) ^ (6 * s) ≤ ((1 : ℚ) / 2) ^ s := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h6 s
  have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ s := by positivity
  calc ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * s)
      ≤ ((2 : ℚ) / 3) * ((1 : ℚ) / 2) ^ s := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ < 1 * ((1 : ℚ) / 2) ^ s := mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = ((1 : ℚ) / 2) ^ s := one_mul _

/-- Helper bounding the sum of step costs of `majRepeat`, `orRepeat`, and `andRepeat`. -/
theorem sum_map_range_le {n B : Nat} {f : Nat → Nat} (hf : ∀ j < n, f j ≤ B) :
    ((List.range n).map f).sum ≤ n * B := by
  have h1 : ∀ (l : List Nat), (∀ j ∈ l, f j ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hl a (by simp)
      have htl := ih (fun j hj => hl j (by simp [hj]))
      nlinarith
  simpa [List.length_range] using h1 (List.range n) (fun j hj => hf j (List.mem_range.mp hj))

/-! ## Section 7: Fundamental Lattice Inclusions and Adleman's Theorem (`BPP ⊆ P/poly`) -/

/-- Complement closure of `InP`. -/
theorem inP_compl {L : Language} (h : InP L) : InP (complLang L) := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.not p, T.add (PolyBound.const 1), fun x => ?_⟩
  have hx := hp x
  refine ⟨?_, ?_⟩
  · simp only [WordProg.steps]
    have ha := T.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at ha
    omega
  · simp [WordProg.eval, complLang, hx.2]

/-- Complement closure of `InBPP`. -/
theorem inBPP_compl {L : Language} (h : InBPP L) : InBPP (complLang L) := by
  rcases h with ⟨p, rPoly, T, hsteps, hprob⟩
  refine ⟨.not p, rPoly, T.add (PolyBound.const 1), ?_, ?_⟩
  · intro x r hr
    simp only [WordProg.steps]
    have hs := hsteps x r hr
    have ha := T.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at ha
    omega
  · intro x
    rcases hprob x with ⟨ht, hf⟩
    rw [accProb_not]
    constructor
    · intro hct
      have hlf : L x = false := by
        cases hL : L x <;> simp [complLang, hL] at hct ⊢
      linarith [hf hlf]
    · intro hcf
      have hlt : L x = true := by
        cases hL : L x <;> simp [complLang, hL] at hcf ⊢
      linarith [ht hlt]

/-- Exact complement duality: `InRP L ↔ InCoRP (complLang L)`. -/
theorem inRP_iff_coRP_compl (L : Language) : InRP L ↔ InCoRP (complLang L) := by
  constructor
  · rintro ⟨p, rPoly, T, hsteps, hprob⟩
    refine ⟨.not p, rPoly, T.add (PolyBound.const 1), ?_, ?_⟩
    · intro x r hr
      simp only [WordProg.steps]
      have hs := hsteps x r hr
      have ha := T.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      omega
    · intro x
      rcases hprob x with ⟨ht, hf⟩
      rw [accProb_not]
      constructor
      · intro hct
        have hlf : L x = false := by
          cases hL : L x <;> simp [complLang, hL] at hct ⊢
        rw [hf hlf]; norm_num
      · intro hcf
        have hlt : L x = true := by
          cases hL : L x <;> simp [complLang, hL] at hcf ⊢
        linarith [ht hlt]
  · rintro ⟨p, rPoly, T, hsteps, hprob⟩
    refine ⟨.not p, rPoly, T.add (PolyBound.const 1), ?_, ?_⟩
    · intro x r hr
      simp only [WordProg.steps]
      have hs := hsteps x r hr
      have ha := T.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      omega
    · intro x
      rcases hprob x with ⟨ht, hf⟩
      rw [accProb_not]
      constructor
      · intro hlt
        have hcf : complLang L x = false := by simp [complLang, hlt]
        linarith [hf hcf]
      · intro hlf
        have hct : complLang L x = true := by simp [complLang, hlf]
        rw [ht hct]; norm_num

/-- Exact complement duality: `InCoRP L ↔ InRP (complLang L)`. -/
theorem inCoRP_iff_rp_compl (L : Language) : InCoRP L ↔ InRP (complLang L) := by
  have hcomp : complLang (complLang L) = L := by
    funext x; simp [complLang]
  rw [inRP_iff_coRP_compl, hcomp]

/-- Complement closure of `InZPP`. -/
theorem inZPP_compl {L : Language} (h : InZPP L) : InZPP (complLang L) :=
  ⟨(inCoRP_iff_rp_compl L).mp h.2, (inRP_iff_coRP_compl L).mp h.1⟩

/-- Inclusion `P ⊆ RP`: wrap any deterministic `WordProg` via `fstProj` using `0` coins. -/
theorem inP_subset_inRP {L : Language} (h : InP L) : InRP L := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.fstProj p, PolyBound.const 0, (PolyBound.linear 3).add T, ?_, ?_⟩
  · intro x r hr
    simp only [PolyBound.eval_const] at hr
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    have hx := (hp x).1
    have ha := (PolyBound.linear 3).eval_add_le T x.length
    simp only [PolyBound.eval_linear] at ha
    omega
  · intro x
    simp only [PolyBound.eval_const, accProb_zero_coins, WordProg.eval, unpairWord_pairWord,
      (hp x).2]
    constructor
    · intro ht; simp [ht]; norm_num
    · intro hf; simp [hf]

/-- Inclusion `P ⊆ co-RP`. -/
theorem inP_subset_inCoRP {L : Language} (h : InP L) : InCoRP L :=
  (inCoRP_iff_rp_compl L).mpr (inP_subset_inRP (inP_compl h))

/-- Inclusion `P ⊆ ZPP`. -/
theorem inP_subset_inZPP {L : Language} (h : InP L) : InZPP L :=
  ⟨inP_subset_inRP h, inP_subset_inCoRP h⟩

/-- Inclusion `RP ⊆ BPP`: two independent `OR`-trials raise completeness from `1 / 2` to
`1 - (1 / 2) ^ 2 = 3 / 4 ≥ 2 / 3` while preserving `0 ≤ 1 / 3` on NO instances. -/
theorem inRP_subset_inBPP {L : Language} (h : InRP L) : InBPP L := by
  rcases h with ⟨p, rPoly, T, hsteps, hprob⟩
  let kPoly := PolyBound.const 2
  let rNew := kPoly.mul rPoly
  let TNew :=
    ((PolyBound.linear 3).add ((PolyBound.const 5).mul rPoly)).add
      ((PolyBound.const 2).mul (T.add (PolyBound.const 1)))
  refine ⟨.orRepeat kPoly rPoly p, rNew, TNew, ?_, ?_⟩
  · intro x R hR
    have hrlen : R.length = 2 * rPoly.eval x.length := by
      simpa [rNew, kPoly, PolyBound.eval_mul, PolyBound.eval_const] using hR
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hrlen, kPoly,
      PolyBound.eval_const]
    have hsum :
        ((List.range 2).map fun j =>
          p.steps (pairWord x ((R.drop (j * rPoly.eval x.length)).take (rPoly.eval x.length)))).sum ≤
        2 * T.eval x.length := by
      refine sum_map_range_le fun j hj => ?_
      refine hsteps x _ ?_
      rw [List.length_take, List.length_drop, hrlen]
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl <;> omega
    have h1 := ((PolyBound.linear 3).add ((PolyBound.const 5).mul rPoly)).eval_add_le
      ((PolyBound.const 2).mul (T.add (PolyBound.const 1))) x.length
    have h2 := (PolyBound.linear 3).eval_add_le ((PolyBound.const 5).mul rPoly) x.length
    have h3 := (PolyBound.const 5).eval_mul rPoly x.length
    have h4 := (PolyBound.const 2).eval_mul (T.add (PolyBound.const 1)) x.length
    have h5 := T.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2 h3 h4 h5
    dsimp only [TNew]
    omega
  · intro x
    have hmul : rNew.eval x.length = kPoly.eval x.length * rPoly.eval x.length := by
      simp [rNew, PolyBound.eval_mul]
    rw [hmul, orRepeat_accProb]
    rcases hprob x with ⟨ht, hf⟩
    simp only [kPoly, PolyBound.eval_const]
    constructor
    · intro hLx
      have hp := ht hLx
      have hsq : (1 - accProb p x (rPoly.eval x.length)) ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
        nlinarith [accProb_le_one p x (rPoly.eval x.length)]
      linarith
    · intro hLx
      rw [hf hLx]
      norm_num

/-- Inclusion `co-RP ⊆ BPP`. -/
theorem inCoRP_subset_inBPP {L : Language} (h : InCoRP L) : InBPP L := by
  have h1 : InBPP (complLang L) := inRP_subset_inBPP ((inCoRP_iff_rp_compl L).mp h)
  have h2 := inBPP_compl h1
  have hcc : complLang (complLang L) = L := by funext x; simp [complLang]
  rwa [hcc] at h2

/-- Inclusion `ZPP ⊆ BPP`. -/
theorem inZPP_subset_inBPP {L : Language} (h : InZPP L) : InBPP L :=
  inRP_subset_inBPP h.1

/-- Inclusion `RP ⊆ NP`: every accepting coin string of an `RP` decider is an `NP` certificate. -/
theorem inRP_subset_inNP {L : Language} (h : InRP L) : InNP L := by
  rcases h with ⟨p, rPoly, T, hsteps, hprob⟩
  refine ⟨p, rPoly, T, hsteps, fun x => ?_⟩
  rcases hprob x with ⟨ht, hf⟩
  constructor
  · intro hLx
    exact exists_accepting_coin_of_accProb_pos (by linarith [ht hLx])
  · rintro ⟨r, hr, heval⟩
    cases hLx : L x with
    | true => rfl
    | false =>
      have hrej := forall_reject_of_accProb_eq_zero (hf hLx) r hr
      rw [heval] at hrej
      exact Bool.noConfusion hrej

/-- Inclusion `co-RP ⊆ co-NP`. -/
theorem inCoRP_subset_inCoNP {L : Language} (h : InCoRP L) : InCoNP L :=
  inRP_subset_inNP ((inCoRP_iff_rp_compl L).mp h)

/-- Inclusion `NP ⊆ TotalGapMA`: wrap a deterministic `NP` verifier with `pairLenGuardR` and
`0` random coins so its acceptance probability is `0` or `1` on every word `z`. -/
theorem inNP_subset_inTotalGapMA {L : Language} (h : InNP L) : InTotalGapMA L := by
  rcases h with ⟨V, wLen, T, hsteps, hspec⟩
  let V' := WordProg.pairLenGuardR wLen (.fstProj V)
  let T' := (PolyBound.linear 6).add T
  refine ⟨V', wLen, PolyBound.const 0, T', ?_, ?_, ?_⟩
  · intro z r hr
    simp only [PolyBound.eval_const] at hr
    simp only [V', WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    cases hu : unpairWord z with
    | none =>
      have ha := (PolyBound.linear 6).eval_add_le T z.length
      simp only [PolyBound.eval_linear] at ha
      dsimp only [T']
      omega
    | some p =>
      rcases p with ⟨x, w⟩
      by_cases hw : w.length = wLen.eval x.length
      · simp only [hw, ↓reduceIte]
        have hxle : x.length ≤ (pairWord x w).length := fst_le_pairWord_length x w
        have hz : z = pairWord x w := unpairWord_sound z x w hu
        have hst : V.steps z ≤ T.eval z.length := by
          rw [hz]
          exact Nat.le_trans (hsteps x w hw) (T.eval_mono hxle)
        have ha := (PolyBound.linear 6).eval_add_le T z.length
        simp only [PolyBound.eval_linear] at ha
        dsimp only [T']
        omega
      · simp only [hw, ↓reduceIte]
        have ha := (PolyBound.linear 6).eval_add_le T z.length
        simp only [PolyBound.eval_linear] at ha
        dsimp only [T']
        omega
  · intro z
    simp only [PolyBound.eval_const, accProb_zero_coins]
    split_ifs <;> [left; right] <;> norm_num
  · intro x
    constructor
    · intro hLx
      obtain ⟨w, hw, hv⟩ := (hspec x).mp hLx
      refine ⟨w, hw, ?_⟩
      simp only [PolyBound.eval_const, accProb_zero_coins, V', WordProg.eval,
        unpairWord_pairWord, hw, ↓reduceIte, hv]
      norm_num
    · intro hLx w hw
      have hvf : V.eval (pairWord x w) = false := by
        cases hve : V.eval (pairWord x w) with
        | false => rfl
        | true =>
          have htrue := (hspec x).mpr ⟨w, hw, hve⟩
          rw [hLx] at htrue
          exact Bool.noConfusion htrue
      simp only [PolyBound.eval_const, accProb_zero_coins, V', WordProg.eval,
        unpairWord_pairWord, hw, ↓reduceIte, hvf, Bool.false_eq_true]
      norm_num

/-- Inclusion `TotalGapMA ⊆ MA`: forgetting the total-gap guarantee yields a standard `MA`
verifier. -/
theorem inTotalGapMA_subset_inMA {L : Language} (h : InTotalGapMA L) : InMA L := by
  rcases h with ⟨V, wLen, rPoly, T, hsteps, _, hspec⟩
  let lenBound : PolyBound := (PolyBound.linear 2).add (wLen.add (PolyBound.const 2))
  refine ⟨V, wLen, rPoly, T.comp lenBound, ?_, hspec⟩
  intro x w r hw hr
  have h1 := hsteps (pairWord x w) r hr
  have hlen : (pairWord x w).length ≤ lenBound.eval x.length := by
    rw [pairWord_length, hw]
    have ha1 := (PolyBound.linear 2).eval_add_le (wLen.add (PolyBound.const 2)) x.length
    have ha2 := wLen.eval_add_le (PolyBound.const 2) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
    dsimp only [lenBound]
    omega
  exact Nat.le_trans h1 (Nat.le_trans (T.eval_mono hlen) (T.eval_comp_le lenBound x.length))

/-- Inclusion `NP ⊆ MA`. -/
theorem inNP_subset_inMA {L : Language} (h : InNP L) : InMA L :=
  inTotalGapMA_subset_inMA (inNP_subset_inTotalGapMA h)

/-- Inclusion `P ⊆ EXP`. -/
theorem inP_subset_inEXP {L : Language} (h : InP L) : InEXP L := by
  rcases h with ⟨p, T, hp⟩
  exact ⟨p, T.toExpBound, fun x => ⟨Nat.le_trans (hp x).1 (T.le_toExpBound x.length), (hp x).2⟩⟩

/-- Inclusion `EXP ⊆ RPEXP`. -/
theorem inEXP_subset_inRPEXP {L : Language} (h : InEXP L) : InRPEXP L := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.fstProj p, ⟨PolyBound.const 0⟩,
    ⟨(PolyBound.linear 3).add (T.exponent.add (PolyBound.const 1))⟩, ?_, ?_⟩
  · intro x r hr
    simp only [ExpBound.eval, PolyBound.eval_const, pow_zero] at hr ⊢
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    have hpx := (hp x).1
    simp only [ExpBound.eval] at hpx
    have hlin : 2 * x.length + 2 + 1 + 1 ≤ 2 ^ (3 * (x.length + 1)) := by
      calc 2 * x.length + 2 + 1 + 1 ≤ 3 * (x.length + 1) + 1 := by omega
        _ ≤ 2 ^ (3 * (x.length + 1)) := by
            have hlt : 3 * (x.length + 1) < 2 ^ (3 * (x.length + 1)) := Nat.lt_two_pow_self
            omega
    have hsum_le :
        2 ^ (3 * (x.length + 1)) + 2 ^ (T.exponent.eval x.length) ≤
          2 ^ (3 * (x.length + 1) + T.exponent.eval x.length + 1) := by
      have hle1 : 2 ^ (3 * (x.length + 1)) ≤ 2 ^ (3 * (x.length + 1) + T.exponent.eval x.length) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : 2 ^ (T.exponent.eval x.length) ≤
          2 ^ (3 * (x.length + 1) + T.exponent.eval x.length) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ]; omega
    have ha1 := (PolyBound.linear 3).eval_add_le (T.exponent.add (PolyBound.const 1)) x.length
    have ha2 := T.exponent.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
    have hexp_le : 3 * (x.length + 1) + T.exponent.eval x.length + 1 ≤
        ((PolyBound.linear 3).add (T.exponent.add (PolyBound.const 1))).eval x.length := by omega
    exact Nat.le_trans (by omega) (Nat.le_trans hsum_le (Nat.pow_le_pow_right (by omega) hexp_le))
  · intro x
    simp only [ExpBound.eval, PolyBound.eval_const, pow_zero]
    have hprob : accProb (WordProg.fstProj p) x 1 = if L x = true then 1 else 0 := by
      cases hLx : L x with
      | true =>
        simp only [↓reduceIte]
        exact accProb_eq_one_of_forall fun r _ => by simp [WordProg.eval, (hp x).2, hLx]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact accProb_eq_zero_of_forall fun r _ => by simp [WordProg.eval, (hp x).2, hLx]
    rw [hprob]
    constructor
    · intro ht; simp [ht]; norm_num
    · intro hf; simp [hf]

/-- Complement closure of `InEXP`. -/
theorem inEXP_compl {L : Language} (h : InEXP L) : InEXP (complLang L) := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.not p, ⟨T.exponent.add (PolyBound.const 1)⟩, fun x => ?_⟩
  refine ⟨?_, by simp [WordProg.eval, complLang, (hp x).2]⟩
  simp only [WordProg.steps, ExpBound.eval]
  have hx := (hp x).1
  simp only [ExpBound.eval] at hx
  have h1 : 2 ^ T.exponent.eval x.length + 1 ≤ 2 ^ (T.exponent.eval x.length + 1) := by
    have hpos : 1 ≤ 2 ^ T.exponent.eval x.length := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have ha := T.exponent.eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at ha
  exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) ha))

/-- Complement duality for exponential one-sided classes: `InCoRPEXP L ↔ InRPEXP (complLang L)`. -/
theorem inCoRPEXP_iff_rpexp_compl (L : Language) : InCoRPEXP L ↔ InRPEXP (complLang L) := by
  constructor
  · rintro ⟨p, rExp, T, hsteps, hprob⟩
    refine ⟨.not p, rExp, ⟨T.exponent.add (PolyBound.const 1)⟩, ?_, ?_⟩
    · intro x r hr
      simp only [WordProg.steps, ExpBound.eval]
      have hs := hsteps x r hr
      simp only [ExpBound.eval] at hs
      have h1 : 2 ^ T.exponent.eval x.length + 1 ≤ 2 ^ (T.exponent.eval x.length + 1) := by
        have hpos : 1 ≤ 2 ^ T.exponent.eval x.length := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have ha := T.exponent.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) ha))
    · intro x
      rcases hprob x with ⟨ht, hf⟩
      rw [accProb_not]
      constructor
      · intro hct
        have hlf : L x = false := by cases hL : L x <;> simp [complLang, hL] at hct ⊢
        linarith [hf hlf]
      · intro hcf
        have hlt : L x = true := by cases hL : L x <;> simp [complLang, hL] at hcf ⊢
        rw [ht hlt]; norm_num
  · rintro ⟨p, rExp, T, hsteps, hprob⟩
    refine ⟨.not p, rExp, ⟨T.exponent.add (PolyBound.const 1)⟩, ?_, ?_⟩
    · intro x r hr
      simp only [WordProg.steps, ExpBound.eval]
      have hs := hsteps x r hr
      simp only [ExpBound.eval] at hs
      have h1 : 2 ^ T.exponent.eval x.length + 1 ≤ 2 ^ (T.exponent.eval x.length + 1) := by
        have hpos : 1 ≤ 2 ^ T.exponent.eval x.length := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have ha := T.exponent.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) ha))
    · intro x
      rcases hprob x with ⟨ht, hf⟩
      rw [accProb_not]
      constructor
      · intro hlt
        have hcf : complLang L x = false := by simp [complLang, hlt]
        rw [hf hcf]; norm_num
      · intro hlf
        have hct : complLang L x = true := by simp [complLang, hlf]
        linarith [ht hct]

/-- Inclusion `EXP ⊆ co-RPEXP`. -/
theorem inEXP_subset_inCoRPEXP {L : Language} (h : InEXP L) : InCoRPEXP L :=
  (inCoRPEXP_iff_rpexp_compl L).mpr (inEXP_subset_inRPEXP (inEXP_compl h))

/-- Inclusion `EXP ⊆ ZPEXP`. -/
theorem inEXP_subset_inZPEXP {L : Language} (h : InEXP L) : InZPEXP L :=
  ⟨inEXP_subset_inRPEXP h, inEXP_subset_inCoRPEXP h⟩

/-- Inclusion `EXP ⊆ BPEXP`. -/
theorem inEXP_subset_inBPEXP {L : Language} (h : InEXP L) : InBPEXP L := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.fstProj p, ⟨PolyBound.const 0⟩,
    ⟨(PolyBound.linear 3).add (T.exponent.add (PolyBound.const 1))⟩, ?_, ?_⟩
  · intro x r hr
    simp only [ExpBound.eval, PolyBound.eval_const, pow_zero] at hr ⊢
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    have hpx := (hp x).1
    simp only [ExpBound.eval] at hpx
    have hlin : 2 * x.length + 2 + 1 + 1 ≤ 2 ^ (3 * (x.length + 1)) := by
      calc 2 * x.length + 2 + 1 + 1 ≤ 3 * (x.length + 1) + 1 := by omega
        _ ≤ 2 ^ (3 * (x.length + 1)) := by
            have hlt : 3 * (x.length + 1) < 2 ^ (3 * (x.length + 1)) := Nat.lt_two_pow_self
            omega
    have hsum_le :
        2 ^ (3 * (x.length + 1)) + 2 ^ (T.exponent.eval x.length) ≤
          2 ^ (3 * (x.length + 1) + T.exponent.eval x.length + 1) := by
      have hle1 : 2 ^ (3 * (x.length + 1)) ≤ 2 ^ (3 * (x.length + 1) + T.exponent.eval x.length) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : 2 ^ (T.exponent.eval x.length) ≤
          2 ^ (3 * (x.length + 1) + T.exponent.eval x.length) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ]; omega
    have ha1 := (PolyBound.linear 3).eval_add_le (T.exponent.add (PolyBound.const 1)) x.length
    have ha2 := T.exponent.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
    have hexp_le : 3 * (x.length + 1) + T.exponent.eval x.length + 1 ≤
        ((PolyBound.linear 3).add (T.exponent.add (PolyBound.const 1))).eval x.length := by omega
    exact Nat.le_trans (by omega) (Nat.le_trans hsum_le (Nat.pow_le_pow_right (by omega) hexp_le))
  · intro x
    simp only [ExpBound.eval, PolyBound.eval_const, pow_zero]
    have hprob : accProb (WordProg.fstProj p) x 1 = if L x = true then 1 else 0 := by
      cases hLx : L x with
      | true =>
        simp only [↓reduceIte]
        exact accProb_eq_one_of_forall fun r _ => by simp [WordProg.eval, (hp x).2, hLx]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact accProb_eq_zero_of_forall fun r _ => by simp [WordProg.eval, (hp x).2, hLx]
    rw [hprob]
    constructor
    · intro ht; simp [ht]; norm_num
    · intro hf; simp [hf]

/-- Helper: slicing a padded word `r ++ pad` at an offset inside `r` ignores `pad`. -/
theorem take_drop_append_of_le {α : Type} (r pad : List α) {off len : Nat}
    (h : off + len ≤ r.length) :
    ((r ++ pad).drop off).take len = (r.drop off).take len := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- **Adleman's Theorem (`bfp05_bpp_subset_ppoly`, `BPP ⊆ P/poly`):**
Every `L ∈ InBPP` is decided in non-uniform polynomial time with polynomial-length advice.
Amplifying via `majRepeat` with `kHalf(n) = 6 * (n + 1)` reduces the error probability on each
input `x ∈ {0, 1}^n` strictly below `2 ^ (-(n + 1)) < 2 ^ (-n)`. Summing the bad coin counts
across all `2 ^ n` inputs of length `n` yields strictly fewer than `2 ^ M` bad coin strings, so a
single universal deterministic advice string `advice n` of length `aLen n` decides every `x` of
length `n`. -/
theorem bfp05_bpp_subset_ppoly {L : Language} (h : InBPP L) : InPPoly L := by
  rcases h with ⟨p, rPoly, T, hsteps, hprob⟩
  let kHalf : PolyBound := PolyBound.linear 6
  let nCap : PolyBound := PolyBound.linear 13
  let aLen : PolyBound := nCap.mul rPoly
  let D : WordProg := WordProg.majRepeat kHalf rPoly p
  let TNew : PolyBound :=
    ((PolyBound.linear 2).add ((PolyBound.const 2).mul aLen)).add
      ((nCap.mul (rPoly.add (PolyBound.const 1))).add
        ((PolyBound.const 3).add (nCap.mul T)))
  have hcap : ∀ n : Nat, 2 * kHalf.eval n + 1 ≤ nCap.eval n := by
    intro n
    simp only [kHalf, nCap, PolyBound.eval_linear]
    omega
  have hexists_seed : ∀ n : Nat,
      ∃ r : Word, r.length = aLen.eval n ∧
        ∀ x : Word, x.length = n → D.eval (pairWord x r) = L x := by
    intro n
    set M := (2 * kHalf.eval n + 1) * rPoly.eval n
    have hMle : M ≤ aLen.eval n := by
      simp only [M, aLen, PolyBound.eval_mul]
      exact Nat.mul_le_mul_right _ (hcap n)
    let badSet : Fin (2 ^ n) → Finset (Fin (2 ^ M)) := fun xIdx =>
      Finset.univ.filter fun r : Fin (2 ^ M) =>
        D.eval (pairWord (natToBits n xIdx.val) (natToBits M r.val)) ≠ L (natToBits n xIdx.val)
    have hbad_lt : ∀ xIdx : Fin (2 ^ n), ((badSet xIdx).card : ℚ) < (2 ^ M : ℚ) / (2 ^ n : ℚ) := by
      intro xIdx
      set x := natToBits n xIdx.val
      have hxlen : x.length = n := natToBits_length n xIdx.val
      have hposM : (0 : ℚ) < (2 ^ M : ℚ) := by positivity
      have hdecay : ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * (n + 1)) < ((1 : ℚ) / 2) ^ (n + 1) :=
        chernoff_decay_lt_half_pow (n + 1)
      have hhalf_le : ((1 : ℚ) / 2) ^ (n + 1) < (1 : ℚ) / (2 ^ n : ℚ) := by
        rw [one_div_pow, pow_succ]
        have hpos2n : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
        have hgt : (2 ^ n : ℚ) < (2 ^ n : ℚ) * 2 := by linarith
        exact one_div_lt_one_div_of_lt hpos2n hgt
      cases hLx : L x with
      | false =>
        have hle := majRepeat_accProb_le kHalf rPoly p x ((hprob x).2 hLx)
        have hcard_eq : (badSet xIdx).card = acceptCount D x M := by
          unfold badSet acceptCount
          congr 1; ext r
          simp [x, hLx]
        rw [hcard_eq]
        have hacc : (acceptCount D x M : ℚ) / (2 ^ M : ℚ) ≤
            ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * (n + 1)) := by
          have hm' : M = (2 * kHalf.eval x.length + 1) * rPoly.eval x.length := by rw [hxlen]
          have hprob_eq : accProb D x M = (acceptCount D x M : ℚ) / (2 ^ M : ℚ) := rfl
          rw [← hprob_eq, hm']
          simpa [D, hxlen, kHalf, PolyBound.eval_linear] using hle
        have hlt1 : (acceptCount D x M : ℚ) / (2 ^ M : ℚ) < (1 : ℚ) / (2 ^ n : ℚ) :=
          lt_of_le_of_lt hacc (lt_trans hdecay hhalf_le)
        calc (acceptCount D x M : ℚ)
            = ((acceptCount D x M : ℚ) / (2 ^ M : ℚ)) * (2 ^ M : ℚ) := by
              field_simp [ne_of_gt hposM]
          _ < ((1 : ℚ) / (2 ^ n : ℚ)) * (2 ^ M : ℚ) := mul_lt_mul_of_pos_right hlt1 hposM
          _ = (2 ^ M : ℚ) / (2 ^ n : ℚ) := by ring
      | true =>
        have hge := majRepeat_accProb_ge kHalf rPoly p x ((hprob x).1 hLx)
        have hcard_add : (badSet xIdx).card + acceptCount D x M = 2 ^ M := by
          unfold badSet acceptCount
          rw [add_comm]
          have heq : (Finset.univ.filter fun r : Fin (2 ^ M) =>
                D.eval (pairWord x (natToBits M r.val)) ≠ true) =
              (Finset.univ.filter fun r : Fin (2 ^ M) =>
                ¬ (D.eval (pairWord x (natToBits M r.val)) = true)) := by
            ext r; simp
          simpa [x, hLx, heq] using
            (Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin (2 ^ M))))
              (p := fun r : Fin (2 ^ M) => D.eval (pairWord x (natToBits M r.val)) = true))
        have hbad_div : ((badSet xIdx).card : ℚ) / (2 ^ M : ℚ) = 1 - accProb D x M := by
          unfold accProb
          have hq : ((badSet xIdx).card : ℚ) + (acceptCount D x M : ℚ) = (2 ^ M : ℚ) := by
            exact_mod_cast hcard_add
          field_simp [ne_of_gt hposM]
          linarith
        have hacc : 1 - ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * (n + 1)) ≤ accProb D x M := by
          have hm' : M = (2 * kHalf.eval x.length + 1) * rPoly.eval x.length := by rw [hxlen]
          rw [hm']
          simpa [D, hxlen, kHalf, PolyBound.eval_linear] using hge
        have hlt1 : ((badSet xIdx).card : ℚ) / (2 ^ M : ℚ) < (1 : ℚ) / (2 ^ n : ℚ) := by
          rw [hbad_div]
          linarith [lt_trans hdecay hhalf_le]
        calc ((badSet xIdx).card : ℚ)
            = (((badSet xIdx).card : ℚ) / (2 ^ M : ℚ)) * (2 ^ M : ℚ) := by
              field_simp [ne_of_gt hposM]
          _ < ((1 : ℚ) / (2 ^ n : ℚ)) * (2 ^ M : ℚ) := mul_lt_mul_of_pos_right hlt1 hposM
          _ = (2 ^ M : ℚ) / (2 ^ n : ℚ) := by ring
    let allBad : Finset (Fin (2 ^ M)) := Finset.univ.biUnion badSet
    have hunion_le : (allBad.card : ℚ) ≤ ∑ xIdx : Fin (2 ^ n), ((badSet xIdx).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_lt : (∑ xIdx : Fin (2 ^ n), ((badSet xIdx).card : ℚ)) < (2 ^ M : ℚ) := by
      have hne : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
        ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
      calc (∑ xIdx : Fin (2 ^ n), ((badSet xIdx).card : ℚ))
          < ∑ _xIdx : Fin (2 ^ n), ((2 ^ M : ℚ) / (2 ^ n : ℚ)) :=
            Finset.sum_lt_sum_of_nonempty hne fun xIdx _ => hbad_lt xIdx
        _ = (2 ^ n : ℚ) * ((2 ^ M : ℚ) / (2 ^ n : ℚ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        _ = (2 ^ M : ℚ) := by
            have hposN : (2 ^ n : ℚ) ≠ 0 := by positivity
            field_simp [hposN]
    have hall_lt : allBad.card < (Finset.univ : Finset (Fin (2 ^ M))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast lt_of_le_of_lt hunion_le hsum_lt
    have hssub : allBad ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun hEq => by rw [hEq] at hall_lt; exact Nat.lt_irrefl _ hall_lt⟩
    obtain ⟨rGood, _, hrNotBad⟩ := Finset.exists_of_ssubset hssub
    let rFull : Word := natToBits M rGood.val ++ List.replicate (aLen.eval n - M) false
    refine ⟨rFull, by simp [rFull]; omega, fun x hxlen => ?_⟩
    let xIdx : Fin (2 ^ n) := ⟨bitsToNat x, hxlen ▸ bitsToNat_lt_two_pow x⟩
    have hxbits : natToBits n xIdx.val = x := by
      simp only [xIdx, ← hxlen, natToBits_bitsToNat]
    have hnot : rGood ∉ badSet xIdx := fun hmem =>
      hrNotBad (Finset.mem_biUnion.mpr ⟨xIdx, Finset.mem_univ _, hmem⟩)
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hxbits] at hnot
    have hpad_eq : D.eval (pairWord x rFull) = D.eval (pairWord x (natToBits M rGood.val)) := by
      simp only [D, WordProg.eval, unpairWord_pairWord, hxlen]
      congr 3
      refine List.filter_congr fun j hj => ?_
      have hlt : j < 2 * kHalf.eval n + 1 := List.mem_range.mp hj
      have hbound : j * rPoly.eval n + rPoly.eval n ≤ (natToBits M rGood.val).length := by
        rw [natToBits_length]
        have hj1 : j + 1 ≤ 2 * kHalf.eval n + 1 := hlt
        calc j * rPoly.eval n + rPoly.eval n = (j + 1) * rPoly.eval n := by ring
          _ ≤ (2 * kHalf.eval n + 1) * rPoly.eval n := Nat.mul_le_mul_right _ hj1
      rw [take_drop_append_of_le _ _ hbound]
    rw [hpad_eq, hnot]
  let advice : Nat → Word := fun n => Classical.choose (hexists_seed n)
  refine ⟨D, aLen, TNew, advice, fun n => (Classical.choose_spec (hexists_seed n)).1, fun x => ?_⟩
  have hadv := Classical.choose_spec (hexists_seed x.length)
  refine ⟨?_, hadv.2 x rfl⟩
  have hal : (advice x.length).length = aLen.eval x.length := hadv.1
  have htr : 2 * kHalf.eval x.length + 1 ≤ nCap.eval x.length := hcap x.length
  simp only [D, WordProg.steps, unpairWord_pairWord, pairWord_length, hal]
  have hsum :
      ((List.range (2 * kHalf.eval x.length + 1)).map fun j =>
        p.steps (pairWord x (((advice x.length).drop (j * rPoly.eval x.length)).take
          (rPoly.eval x.length)))).sum ≤ nCap.eval x.length * T.eval x.length := by
    have hsum1 :
        ((List.range (2 * kHalf.eval x.length + 1)).map fun j =>
          p.steps (pairWord x (((advice x.length).drop (j * rPoly.eval x.length)).take
            (rPoly.eval x.length)))).sum ≤
          (2 * kHalf.eval x.length + 1) * T.eval x.length := by
      refine sum_map_range_le fun j hj => ?_
      refine hsteps x _ ?_
      rw [List.length_take, List.length_drop, hal]
      simp only [aLen, PolyBound.eval_mul]
      have hj1 : j + 1 ≤ nCap.eval x.length := Nat.le_trans hj htr
      have hmul1 : (j + 1) * rPoly.eval x.length ≤ nCap.eval x.length * rPoly.eval x.length :=
        Nat.mul_le_mul_right _ hj1
      have hmul2 : j * rPoly.eval x.length + rPoly.eval x.length = (j + 1) * rPoly.eval x.length := by
        ring
      omega
    exact Nat.le_trans hsum1 (Nat.mul_le_mul_right _ htr)
  have h1 := ((PolyBound.linear 2).add ((PolyBound.const 2).mul aLen)).eval_add_le
    ((nCap.mul (rPoly.add (PolyBound.const 1))).add
      ((PolyBound.const 3).add (nCap.mul T))) x.length
  have h2 := (PolyBound.linear 2).eval_add_le ((PolyBound.const 2).mul aLen) x.length
  have h3 := (PolyBound.const 2).eval_mul aLen x.length
  have h4 := (nCap.mul (rPoly.add (PolyBound.const 1))).eval_add_le
    ((PolyBound.const 3).add (nCap.mul T)) x.length
  have h5 := nCap.eval_mul (rPoly.add (PolyBound.const 1)) x.length
  have h6 := rPoly.eval_add_le (PolyBound.const 1) x.length
  have h7 := (PolyBound.const 3).eval_add_le (nCap.mul T) x.length
  have h8 := nCap.eval_mul T x.length
  simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2 h3 h4 h5 h6 h7 h8
  have hmul_le : (2 * kHalf.eval x.length + 1) * (rPoly.eval x.length + 1) ≤
      nCap.eval x.length * (rPoly.add (PolyBound.const 1)).eval x.length :=
    Nat.mul_le_mul htr h6
  dsimp only [TNew]
  omega

end BFP05RandomizedAndPromiseModelCore

end PNP
