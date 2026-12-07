/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kurtz–Mahaney–Royer (1989/1995) Core: Clocked Oracle Machines, Cantor Measure, and Scramblers

This module builds the concrete complexity-theoretic and measure-theoretic foundation for
Stuart A. Kurtz, Stephen R. Mahaney, and James S. Royer,
*"The isomorphism conjecture fails relative to a random oracle"*,
*Journal of the ACM* **42**(2):401–420 (March 1995, `doi:10.1145/201019.201030`; preliminary
version in *21st ACM STOC '89*, pp. 157–166, `doi:10.1145/73007.73022`).

## Module Architecture

1. **Section 1 (Binary Words, Pairing, and Bijective Indexing `Word ≃ ℕ`):**
   Length-monotone bijection `wordToNat` / `natToWord` identifying binary strings `{0,1}*` with
   `ℕ`, plus self-delimiting pairing `pairWord` / `unpairWord` and finite length-enumeration
   utilities.
2. **Section 2 (Cantor Dyadic Cylinders, Outer Measure Zero, Borel–Cantelli, and Martingale):**
   Concrete rational-weight dyadic cylinders `Cylinder`, outer measure zero `CantorMeasureZero`,
   measure-`1` random-oracle events `RandomOracleEvent`, countable additivity, finite prefix-cube
   covers, summable-tail Borel–Cantelli, and a martingale non-emptiness proof showing no cylinder
   (and hence not `Set.univ`) has Cantor measure zero.
3. **Section 3 (Concrete Clocked Polynomial-Time Oracle Machines `OracleWExpr` / `OracleWProg`):**
   Countable syntactic AST `OracleWExpr` with step-clocked operational semantics `evalWExpr`,
   explicit self-delimiting serialization `encodeWExpr` / `decodeWExpr`, charged universal
   simulation `sim`, fuel monotonicity, polynomial query-count and query-length bounds, and
   exact prefix-before-hit oracle congruence (`evalWExpr_prefixBeforeHit_eq`).
4. **Section 4 (Relativized Classes `OracleInP`, `OracleInNP`, `OracleInUP`, Completeness, and
   `PolyIsoRel`):**
   Clocked oracle classes `OracleInP`, `OracleInNP`, `OracleInUP`, `PolyFnRel`, `PolyRedRel`,
   `HasRelNPCompleteness`, and `PolyIsoRel`, together with concrete `OracleWExpr` combinators
   (reversal, concatenation, unary length, pairing/unpairing, polynomial counters).
5. **Section 5 (Indexed KMR Scramblers, Witness Languages, Prefix-Patch Immunity, and
   Non-Invertibility):**
   Disjointly addressed length-increasing scrambling functions `scramblerSliceFunc` and
   `scramblerFunc`, witness language `kmrWitnessLang`, bounded prefix-patch immunity, measure-`1`
   global injectivity via Borel–Cantelli, and the finite block-swap injection proving
   `kmr89_random_oracle_uninvertible`.
-/

set_option autoImplicit false

namespace PNP.KMR89RandomOracleAndScramblerCore

open scoped BigOperators

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Bijective Indexing -/

/-- Binary words `{0,1}*` represented as lists of Booleans. -/
abbrev Word := List Bool

/-- Oracles represented as infinite binary streams `ℕ → Bool` in Cantor space `{0,1}^ℕ`. -/
abbrev Oracle := Nat → Bool

/-- Length-monotone bijection from binary words to natural numbers (`[] ↦ 0`, `false :: w ↦ 2n+1`,
`true :: w ↦ 2n+2`). -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: w => 2 * wordToNat w + if b then 2 else 1

/-- Inverse bijection from natural numbers to binary words. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 =>
      let b := decide (n % 2 = 1)
      b :: natToWord (n / 2)

/-- Left inverse: `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: w => by
      simp only [wordToNat]
      change natToWord (2 * wordToNat w + 1) = false :: w
      simp only [natToWord]
      have hmod : (2 * wordToNat w) % 2 = 0 := Nat.mul_mod_right 2 (wordToNat w)
      have hdiv : (2 * wordToNat w) / 2 = wordToNat w :=
        Nat.mul_div_right (wordToNat w) (by decide)
      simp [hmod, hdiv, natToWord_wordToNat w]
  | true :: w => by
      simp only [wordToNat]
      change natToWord ((2 * wordToNat w + 1) + 1) = true :: w
      simp only [natToWord]
      have hmod : (2 * wordToNat w + 1) % 2 = 1 := by omega
      have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
      simp [hmod, hdiv, natToWord_wordToNat w]

/-- Right inverse: `wordToNat (natToWord n) = n`. -/
@[simp] theorem wordToNat_natToWord : ∀ n : Nat, wordToNat (natToWord n) = n
  | 0 => by simp [wordToNat, natToWord]
  | n + 1 => by
      simp only [natToWord, wordToNat]
      have ih := wordToNat_natToWord (n / 2)
      rw [ih]
      by_cases h : n % 2 = 1
      · simp only [h, decide_true, ↓reduceIte]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  have := congrArg natToWord h
  simpa using this

/-- Lower bound: `2 ^ w.length - 1 ≤ wordToNat w`. -/
theorem wordToNat_lower : ∀ w : Word, 2 ^ w.length - 1 ≤ wordToNat w
  | [] => by simp [wordToNat]
  | b :: w => by
      have ih := wordToNat_lower w
      have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
      simp only [List.length_cons, wordToNat, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Upper bound: `wordToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordToNat_upper : ∀ w : Word, wordToNat w + 1 < 2 ^ (w.length + 1)
  | [] => by simp [wordToNat]
  | b :: w => by
      have ih := wordToNat_upper w
      simp only [List.length_cons, wordToNat, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Every word of length at most `L` maps strictly below `2 ^ (L + 1)`. -/
theorem wordToNat_lt_pow_of_le {w : Word} {L : Nat} (h : w.length ≤ L) :
    wordToNat w < 2 ^ (L + 1) := by
  have h1 := wordToNat_upper w
  have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)
  omega

/-- Evaluates oracle `A` on a binary word query `w` via `wordToNat`. -/
def evalOracleWord (A : Oracle) (w : Word) : Bool := A (wordToNat w)

/-- Unary encoding of a natural number `n` as `true^n ++ [false]`. -/
def unaryWord (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unaryWord n` is `n + 1`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n + 1 := by
  simp [unaryWord]

/-- Parses a leading unary prefix `true^n ++ [false]` from a binary word. -/
def parseUnaryWord : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnaryWord rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law for `parseUnaryWord` on `unaryWord n ++ rest`. -/
@[simp] theorem parseUnaryWord_append (n : Nat) (rest : Word) :
    parseUnaryWord (unaryWord n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unaryWord, parseUnaryWord]
  | succ n ih =>
      simp only [unaryWord, List.replicate_succ, List.cons_append, parseUnaryWord]
      rw [show List.replicate n true ++ [false] ++ rest = unaryWord n ++ rest by rfl]
      simp [ih]

/-- Soundness of `parseUnaryWord`: if `parseUnaryWord xs = some (n, rest)` then
`xs = unaryWord n ++ rest`. -/
theorem parseUnaryWord_sound : ∀ {xs : Word} {n : Nat} {rest : Word},
    parseUnaryWord xs = some (n, rest) → xs = unaryWord n ++ rest
  | [], _, _, h => by simp [parseUnaryWord] at h
  | false :: tl, n, rest, h => by
      simp only [parseUnaryWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [unaryWord]
  | true :: tl, n, rest, h => by
      simp only [parseUnaryWord, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨m, r⟩, hm, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have htl := parseUnaryWord_sound hm
      simp [unaryWord, List.replicate_succ, htl]

/-- Self-delimiting pairing of two binary words `x` and `w` as `unaryWord x.length ++ x ++ w`. -/
def pairWord (x w : Word) : Word := unaryWord x.length ++ x ++ w

/-- Length of `pairWord x w` is `2 * x.length + w.length + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp [pairWord]
  omega

/-- Decodes a self-delimiting pair `pairWord x w` back into `some (x, w)`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  (parseUnaryWord xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  simp [unpairWord, pairWord, List.append_assoc]

/-- Soundness of `unpairWord`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  unfold unpairWord at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨n, rest⟩, hp, hif⟩
  split_ifs at hif with hle
  rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, rfl⟩
  have hlen : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
  rw [parseUnaryWord_sound hp, pairWord, hlen, List.append_assoc, List.take_append_drop]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Converts a length-`n` Boolean vector `Fin n → Bool` into a binary word of length `n`. -/
def finVecToWord {n : Nat} (v : Fin n → Bool) : Word := List.ofFn v

/-- Length of `finVecToWord v` equals `n`. -/
@[simp] theorem finVecToWord_length {n : Nat} (v : Fin n → Bool) :
    (finVecToWord v).length = n := List.length_ofFn

/-- `finVecToWord` is injective on `Fin n → Bool`. -/
theorem finVecToWord_injective {n : Nat} : Function.Injective (@finVecToWord n) := by
  intro v₁ v₂ h
  funext i
  have hget : (finVecToWord v₁)[i.val]'(by simp) = (finVecToWord v₂)[i.val]'(by simp) := by
    simp [h]
  simpa [finVecToWord] using hget

/-- Converts any word `w` of length `n` to a vector `Fin n → Bool`. -/
def wordToFinVec (w : Word) : Fin w.length → Bool := fun i => w[i.val]

/-- Round-trip: `finVecToWord (wordToFinVec w) = w`. -/
@[simp] theorem finVecToWord_wordToFinVec (w : Word) :
    finVecToWord (wordToFinVec w) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [finVecToWord, wordToFinVec]

/-- Enumerates all `2 ^ n` binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Membership characterization for `allWordsOfLen n`. -/
theorem mem_allWordsOfLen : ∀ {n : Nat} {w : Word}, w ∈ allWordsOfLen n ↔ w.length = n
  | 0, [] => by simp [allWordsOfLen]
  | 0, _ :: _ => by simp [allWordsOfLen]
  | n + 1, [] => by simp [allWordsOfLen]
  | n + 1, b :: w => by
      cases b <;> simp [allWordsOfLen, mem_allWordsOfLen]

/-- Length of `allWordsOfLen n` is `2 ^ n`. -/
@[simp] theorem allWordsOfLen_length : ∀ n : Nat, (allWordsOfLen n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp [allWordsOfLen, allWordsOfLen_length n, Nat.pow_succ]
      omega

/-- Enumerates all binary words of length strictly less than `m`. -/
def allWordsOfLenLt : Nat → List Word
  | 0 => []
  | m + 1 => allWordsOfLenLt m ++ allWordsOfLen m

/-- Membership characterization for `allWordsOfLenLt m`. -/
theorem mem_allWordsOfLenLt : ∀ {m : Nat} {w : Word}, w ∈ allWordsOfLenLt m ↔ w.length < m
  | 0, w => by simp [allWordsOfLenLt]
  | m + 1, w => by
      simp only [allWordsOfLenLt, List.mem_append, mem_allWordsOfLenLt, mem_allWordsOfLen]
      omega

/-- Cardinality of `allWordsOfLenLt m` is `2 ^ m - 1`. -/
theorem allWordsOfLenLt_length : ∀ m : Nat, (allWordsOfLenLt m).length = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
      have ih := allWordsOfLenLt_length m
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [allWordsOfLenLt, List.length_append, ih, allWordsOfLen_length, Nat.pow_succ]
      omega

/-! ## Section 2: Dyadic Cylinders, Cantor Measure Zero, Borel–Cantelli, and Martingale -/

/-- A dyadic cylinder in Cantor space `{0,1}^ℕ`, given by a finite duplicate-free list of
`(coordinate, bit)` constraints. -/
structure Cylinder where
  -- List of `(index, bit)` coordinate constraints.
  constraints : List (Nat × Bool)
  -- Coordinate indices in `constraints` are pairwise distinct.
  nodupKeys : (constraints.map Prod.fst).Nodup

/-- An oracle `A` lies in cylinder `c` iff `A` satisfies every constraint in `c`. -/
def Cylinder.mem (c : Cylinder) (A : Oracle) : Prop :=
  ∀ kv ∈ c.constraints, A kv.1 = kv.2

/-- Exact dyadic rational measure `2 ^ (-|dom|)` of cylinder `c`. -/
def Cylinder.weight (c : Cylinder) : ℚ :=
  (1 / 2 : ℚ) ^ c.constraints.length

/-- Every cylinder has strictly positive rational weight. -/
theorem Cylinder.weight_pos (c : Cylinder) : 0 < c.weight := by
  unfold Cylinder.weight
  positivity

/-- Every cylinder has nonnegative rational weight. -/
theorem Cylinder.weight_nonneg (c : Cylinder) : 0 ≤ c.weight :=
  le_of_lt c.weight_pos

/-- The trivial empty cylinder covering all of Cantor space `{0,1}^ℕ`. -/
def Cylinder.empty : Cylinder where
  constraints := []
  nodupKeys := List.nodup_nil

/-- Every oracle belongs to `Cylinder.empty`. -/
theorem Cylinder.mem_empty (A : Oracle) : Cylinder.empty.mem A := by
  intro kv hkv
  cases hkv

/-- `Cylinder.empty` has weight `1`. -/
theorem Cylinder.weight_empty : Cylinder.empty.weight = 1 := by
  simp [Cylinder.weight, Cylinder.empty]

/-- Prefix cylinder fixing the first `m` bits of an oracle to `false`. -/
def Cylinder.prefixFalse (m : Nat) : Cylinder where
  constraints := (List.range m).map fun i => (i, false)
  nodupKeys := by
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun i : Nat => (i, false)) = id := rfl
    rw [hcomp, List.map_id]
    exact List.nodup_range

/-- Weight of `Cylinder.prefixFalse m` is `(1/2) ^ m`. -/
theorem Cylinder.weight_prefixFalse (m : Nat) :
    (Cylinder.prefixFalse m).weight = (1 / 2 : ℚ) ^ m := by
  simp [Cylinder.weight, Cylinder.prefixFalse]

/-- Prefix cylinder fixing the first `N` bits of an oracle to `f : Fin N → Bool`. -/
def Cylinder.ofFin (N : Nat) (f : Fin N → Bool) : Cylinder where
  constraints := (List.finRange N).map fun i => (i.val, f i)
  nodupKeys := by
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun i : Fin N => (i.val, f i)) = Fin.val := rfl
    rw [hcomp]
    exact (List.nodup_finRange N).map Fin.val_injective

/-- Membership in `Cylinder.ofFin N f` is equivalent to prefix agreement with `f`. -/
theorem Cylinder.mem_ofFin {N : Nat} {f : Fin N → Bool} {A : Oracle} :
    (Cylinder.ofFin N f).mem A ↔ ∀ i : Fin N, A i.val = f i := by
  constructor
  · intro h i
    exact h (i.val, f i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro h kv hkv
    rcases List.mem_map.mp hkv with ⟨i, _, rfl⟩
    exact h i

/-- Weight of `Cylinder.ofFin N f` is `(1/2) ^ N`. -/
theorem Cylinder.weight_ofFin (N : Nat) (f : Fin N → Bool) :
    (Cylinder.ofFin N f).weight = (1 / 2 : ℚ) ^ N := by
  simp [Cylinder.weight, Cylinder.ofFin]

/-- Dyadic outer measure zero in Cantor space `{0,1}^ℕ`: for every rational `ε > 0`, there is a
countable sequence of dyadic cylinders covering `S` whose partial weight sums stay strictly below
`ε`. -/
def CantorMeasureZero (S : Set Oracle) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ cover : Nat → Cylinder,
      (∀ A ∈ S, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) < ε)

/-- A Cantor measure-`1` random-oracle event is a set whose complement has `CantorMeasureZero`. -/
def RandomOracleEvent (S : Set Oracle) : Prop :=
  CantorMeasureZero Sᶜ

/-- Finite geometric sum `∑_{i < N} (1/2)^(i+1) = 1 - (1/2)^N`. -/
theorem geom_half_sum (N : Nat) :
    (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) = 1 - (1 / 2 : ℚ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Every finite partial sum of `(1/2)^(i+1)` is strictly less than `1`. -/
theorem geom_half_sum_lt_one (N : Nat) :
    (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) < 1 := by
  rw [geom_half_sum]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ N := by positivity
  linarith

/-- Archimedean property on `ℚ`: for every rational `q`, some natural `n` satisfies `q < n`. -/
theorem exists_nat_gt_rat (q : ℚ) : ∃ n : Nat, q < (n : ℚ) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hnum_le : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have h : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
    calc (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr h
      _ = (q.num.natAbs : ℚ) := by simp
  have h1 : q ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
    by_cases hnum : (0 : ℚ) ≤ (q.num : ℚ)
    · exact le_trans (div_le_self hnum hden) hnum_le
    · push Not at hnum
      have hdiv : (q.num : ℚ) / (q.den : ℚ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_lt hnum) (by positivity)
      have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := by positivity
      linarith
  have h3 : (q.num.natAbs : ℚ) < ((q.num.natAbs + 1 : Nat) : ℚ) := by
    push_cast
    linarith
  linarith

/-- Sum of `f (l[i])` over `Finset.range l.length` equals `(l.map f).sum`. -/
theorem sum_range_getElem_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (Finset.range l.length).sum (fun i => if h : i < l.length then f l[i] else 0) =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      change (Finset.range (t.length + 1)).sum
          (fun i => if h : i < (a :: t).length then f (a :: t)[i] else 0) =
        f a + (t.map f).sum
      rw [Finset.sum_range_succ']
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
        List.getElem_cons_succ, Nat.succ_lt_succ_iff]
      rw [ih, add_comm]

/-- For every `ε > 0`, some natural `M` satisfies `(1/2)^M < ε`. -/
theorem exists_pow_half_lt {ε : ℚ} (hε : 0 < ε) : ∃ M : Nat, (1 / 2 : ℚ) ^ M < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt_rat (1 / ε)
  refine ⟨M, ?_⟩
  have h2M : (M : ℚ) < (2 : ℚ) ^ M := by
    have hnat : M < 2 ^ M := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hinv : (1 / ε) < (2 : ℚ) ^ M := lt_trans hM h2M
  have hpow : (1 / 2 : ℚ) ^ M = 1 / (2 : ℚ) ^ M := by rw [one_div_pow]
  rw [hpow, div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ M)]
  have hmul := mul_lt_mul_of_pos_right hinv hε
  rw [div_mul_cancel₀ 1 (ne_of_gt hε)] at hmul
  linarith

/-- Elementary quadratic-vs-exponential bound: `m * m ≤ 2 ^ m` for all `m ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four : ∀ m : Nat, 4 ≤ m → m * m ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 1, h => by
      by_cases hm : m = 3
      · subst hm; decide
      · have hm4 : 4 ≤ m := by omega
        have ih := sq_le_two_pow_of_ge_four m hm4
        have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Exponential dominance over polynomials: for every `C, d : Nat` and `ε > 0`, there is `K`
such that `(C * (k + 1) ^ d : ℚ) / 2 ^ k < ε` for all `k ≥ K`. -/
theorem exists_poly_div_two_pow_lt (C d : Nat) {ε : ℚ} (hε : 0 < ε) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ((C : ℚ) * ((k + 1 : Nat) : ℚ) ^ d) / (2 : ℚ) ^ k < ε := by
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε
  let r : Nat := 2 * (d + 1)
  let m0 : Nat := max 4 (2 * r + 1)
  let K : Nat := max (r * m0) (2 * (C + M + 1))
  refine ⟨K, fun k hk => ?_⟩
  have hkr : r * m0 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 * (C + M + 1) ≤ k := le_trans (le_max_right _ _) hk
  have hr_pos : 0 < r := by positivity
  have hm_ge : m0 ≤ k / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [Nat.mul_comm]; exact hkr)
  have hm4 : 4 ≤ k / r := le_trans (le_max_left _ _) hm_ge
  have hmr : 2 * r + 1 ≤ k / r := le_trans (le_max_right _ _) hm_ge
  have hk_lt : k + 1 ≤ r * (k / r + 1) := by
    have hdiv := Nat.div_add_mod k r
    have hmod := Nat.mod_lt k hr_pos
    nlinarith
  have hlin_le_sq : r * (k / r + 1) ≤ (k / r) * (k / r) := by nlinarith
  have hkp1_le : k + 1 ≤ 2 ^ (k / r) :=
    le_trans hk_lt (le_trans hlin_le_sq (sq_le_two_pow_of_ge_four (k / r) hm4))
  have hpow_d : (k + 1) ^ d ≤ 2 ^ ((k / r) * d) := by
    calc (k + 1) ^ d ≤ (2 ^ (k / r)) ^ d := Nat.pow_le_pow_left hkp1_le d
      _ = 2 ^ ((k / r) * d) := (Nat.pow_mul 2 (k / r) d).symm
  have hexp_le : (k / r) * d ≤ k / 2 := by
    have h1 : (k / r) * r ≤ k := Nat.div_mul_le_self k r
    have h2 : 2 * ((k / r) * d) ≤ (k / r) * r := by
      have : 2 * d ≤ r := by dsimp [r]; omega
      calc 2 * ((k / r) * d) = (k / r) * (2 * d) := by ring
        _ ≤ (k / r) * r := Nat.mul_le_mul_left (k / r) this
    omega
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hnat_bound : C * (k + 1) ^ d ≤ 2 ^ (C + k / 2) := by
    calc C * (k + 1) ^ d ≤ 2 ^ C * 2 ^ ((k / r) * d) := Nat.mul_le_mul hC_le hpow_d
      _ ≤ 2 ^ C * 2 ^ (k / 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = 2 ^ (C + k / 2) := (Nat.pow_add 2 C (k / 2)).symm
  have hgap : C + k / 2 + M + 1 ≤ k := by omega
  have hmul_pow : (C * (k + 1) ^ d) * 2 ^ (M + 1) ≤ 2 ^ k := by
    calc (C * (k + 1) ^ d) * 2 ^ (M + 1)
        ≤ 2 ^ (C + k / 2) * 2 ^ (M + 1) := Nat.mul_le_mul_right _ hnat_bound
      _ = 2 ^ (C + k / 2 + (M + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hrat_bound : ((C : ℚ) * ((k + 1 : Nat) : ℚ) ^ d) * (2 : ℚ) ^ (M + 1) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast hmul_pow
  have hdiv_le : ((C : ℚ) * ((k + 1 : Nat) : ℚ) ^ d) / (2 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ (M + 1) := by
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hstrict : (1 / 2 : ℚ) ^ (M + 1) < (1 / 2 : ℚ) ^ M := by
    rw [pow_succ]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
    linarith
  linarith

/-- The empty set has Cantor measure zero. -/
theorem cantorMeasureZero_empty : CantorMeasureZero (∅ : Set Oracle) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε
  refine ⟨fun i => Cylinder.prefixFalse (M + i + 1), fun _ hA => False.elim hA, fun N => ?_⟩
  have hsum : (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) =
      (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Cylinder.weight_prefixFalse, show M + i + 1 = M + (i + 1) by omega, pow_add]
  rw [hsum]
  have hlt1 := geom_half_sum_lt_one N
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
  calc (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1))
      < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left hlt1 hpos
    _ = (1 / 2 : ℚ) ^ M := mul_one _
    _ < ε := hM

/-- Monotonicity of `CantorMeasureZero` under set inclusion. -/
theorem cantorMeasureZero_mono {S T : Set Oracle} (hST : S ⊆ T) (hT : CantorMeasureZero T) :
    CantorMeasureZero S := fun ε hε => by
  obtain ⟨cover, hcov, hwt⟩ := hT ε hε
  exact ⟨cover, fun A hA => hcov A (hST hA), hwt⟩

/-- Finite-cover criterion for `CantorMeasureZero`: if for every `ε > 0`, `S` can be covered by a
finite list of cylinders of total weight `< ε`, then `CantorMeasureZero S`. -/
theorem cantorMeasureZero_of_finite_covers {S : Set Oracle}
    (hfin : ∀ ε : ℚ, 0 < ε →
      ∃ cs : List Cylinder,
        (∀ A ∈ S, ∃ c ∈ cs, c.mem A) ∧
        (cs.map Cylinder.weight).sum < ε) :
    CantorMeasureZero S := by
  intro ε hε
  obtain ⟨cs, hcov, hsum⟩ := hfin (ε / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_pow_half_lt (show (0 : ℚ) < ε / 2 by linarith)
  let cover : Nat → Cylinder := fun i =>
    if h : i < cs.length then cs[i]
    else Cylinder.prefixFalse (M + (i - cs.length) + 1)
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    obtain ⟨c, hc_mem, hcA⟩ := hcov A hA
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc_mem
    refine ⟨idx, ?_⟩
    simp [cover, hidx, hcA]
  · intro N
    have hsplit : (Finset.range N).sum (fun i => (cover i).weight) ≤
        (cs.map Cylinder.weight).sum +
        (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) := by
      let headSum := (Finset.range N).sum (fun i => if h : i < cs.length then cs[i].weight else 0)
      let tailSum := (Finset.range N).sum (fun i =>
        if _ : i < cs.length then (0 : ℚ)
        else (Cylinder.prefixFalse (M + (i - cs.length) + 1)).weight)
      have heq : (Finset.range N).sum (fun i => (cover i).weight) = headSum + tailSum := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i < cs.length <;> simp [cover, hi]
      rw [heq]
      have hhead : headSum ≤ (cs.map Cylinder.weight).sum := by
        dsimp only [headSum]
        rw [← sum_range_getElem_eq_list_map_sum cs Cylinder.weight]
        by_cases hle : N ≤ cs.length
        · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          intro i _ _
          split_ifs
          · exact Cylinder.weight_nonneg _
          · exact le_refl 0
        · push Not at hle
          have hsub : Finset.range cs.length ⊆ Finset.range N := Finset.range_mono (le_of_lt hle)
          have heqSum : (Finset.range cs.length).sum
              (fun i => if h : i < cs.length then cs[i].weight else 0) =
              (Finset.range N).sum (fun i => if h : i < cs.length then cs[i].weight else 0) := by
            apply Finset.sum_subset hsub
            intro i _ hnot
            have hge : cs.length ≤ i := Nat.not_lt.mp (by simpa [Finset.mem_range] using hnot)
            simp [Nat.not_lt.mpr hge]
          exact le_of_eq heqSum.symm
      have htail : tailSum ≤
          (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) := by
        rw [Finset.mul_sum]
        have hstep : tailSum ≤ (Finset.range N).sum (fun i =>
            if _ : i < cs.length then (0 : ℚ)
            else (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ ((i - cs.length) + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i < cs.length
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Cylinder.weight_prefixFalse]
            rw [show M + (i - cs.length) + 1 = M + ((i - cs.length) + 1) by omega, pow_add]
        refine le_trans hstep ?_
        by_cases hle : N ≤ cs.length
        · have hzero : (Finset.range N).sum (fun i =>
              if _ : i < cs.length then (0 : ℚ)
              else (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ ((i - cs.length) + 1)) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hilt : i < cs.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hle
            simp [hilt]
          rw [hzero]
          exact Finset.sum_nonneg fun j _ => by positivity
        · push Not at hle
          have hshift : (Finset.range N).sum (fun i =>
              if _ : i < cs.length then (0 : ℚ)
              else (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ ((i - cs.length) + 1)) =
              (Finset.range (N - cs.length)).sum (fun j =>
                (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ (j + 1)) := by
            have hdecomp : N = cs.length + (N - cs.length) := by omega
            conv_lhs => rw [hdecomp]
            rw [Finset.sum_range_add]
            have hleft : (Finset.range cs.length).sum (fun i =>
                if _ : i < cs.length then (0 : ℚ)
                else (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ ((i - cs.length) + 1)) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              simp [Finset.mem_range.mp hi]
            rw [hleft, zero_add]
            apply Finset.sum_congr rfl
            intro j _
            have hnotlt : ¬ (cs.length + j < cs.length) := by omega
            simp [hnotlt]
          rw [hshift]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N cs.length))
          intro j _ _
          positivity
      linarith
    have hlt1 := geom_half_sum_lt_one N
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
    have htail_lt : (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) <
        ε / 2 := by
      calc (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1))
          < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left hlt1 hpos
        _ = (1 / 2 : ℚ) ^ M := mul_one _
        _ < ε / 2 := hM
    linarith

/-- Prefix-cube criterion for `CantorMeasureZero`: if for every `ε > 0` there is a horizon `N`
and a finite subset `bad ⊆ (Fin N → Bool)` covering `S` with `|bad| / 2^N < ε`, then
`CantorMeasureZero S`. -/
theorem cantorMeasureZero_of_prefix_cubes {S : Set Oracle}
    (h : ∀ ε : ℚ, 0 < ε →
      ∃ (N : Nat) (bad : Finset (Fin N → Bool)),
        (∀ A ∈ S, (fun i : Fin N => A i.val) ∈ bad) ∧
        (bad.card : ℚ) / (2 : ℚ) ^ N < ε) :
    CantorMeasureZero S := by
  apply cantorMeasureZero_of_finite_covers
  intro ε hε
  obtain ⟨N, bad, hcov, hbound⟩ := h ε hε
  let cs : List Cylinder := bad.toList.map (Cylinder.ofFin N)
  refine ⟨cs, ?_, ?_⟩
  · intro A hA
    let f : Fin N → Bool := fun i => A i.val
    have hf : f ∈ bad := hcov A hA
    refine ⟨Cylinder.ofFin N f, List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩, ?_⟩
    exact Cylinder.mem_ofFin.mpr (fun _ => rfl)
  · have hmap : cs.map Cylinder.weight = bad.toList.map (fun _ => (1 / 2 : ℚ) ^ N) := by
      simp [cs, List.map_map, Function.comp_def, Cylinder.weight_ofFin]
    rw [hmap, List.map_const', List.sum_replicate, Finset.length_toList, nsmul_eq_mul]
    have hpow : (bad.card : ℚ) * (1 / 2 : ℚ) ^ N = (bad.card : ℚ) / (2 : ℚ) ^ N := by
      rw [one_div_pow, div_eq_mul_inv]; ring
    rw [hpow]
    exact hbound

/-- Countable additivity of `CantorMeasureZero`: a countable union of measure-zero sets has
measure zero. -/
theorem cantorMeasureZero_iUnion {S : Nat → Set Oracle}
    (hS : ∀ k : Nat, CantorMeasureZero (S k)) :
    CantorMeasureZero (⋃ k : Nat, S k) := by
  intro ε hε
  have hcov_k : ∀ k : Nat, ∃ cover : Nat → Cylinder,
      (∀ A ∈ S k, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) <
        ε * (1 / 2 : ℚ) ^ (k + 1)) := fun k =>
    hS k (ε * (1 / 2 : ℚ) ^ (k + 1)) (by positivity)
  choose covers hcovers_mem hcovers_wt using hcov_k
  let diag : Nat → Cylinder := fun m =>
    let p := Nat.unpair m
    covers p.1 p.2
  refine ⟨diag, ?_, ?_⟩
  · intro A hA
    rcases Set.mem_iUnion.mp hA with ⟨k, hAk⟩
    obtain ⟨j, hj⟩ := hcovers_mem k A hAk
    refine ⟨Nat.pair k j, ?_⟩
    simp [diag, Nat.unpair_pair, hj]
  · intro N
    have hsub : (Finset.range N).sum (fun m => (diag m).weight) ≤
        (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun j => (covers k j).weight)) := by
      let fPair : Nat → Nat × Nat := Nat.unpair
      have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, fPair a = fPair b → a = b := by
        intro a _ b _ hab
        have := congrArg (fun p : Nat × Nat => Nat.pair p.1 p.2) hab
        simpa [fPair, Nat.pair_unpair] using this
      have hmaps : ∀ m ∈ Finset.range N,
          fPair m ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)) := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have h1 : (Nat.unpair m).1 ≤ m := Nat.unpair_left_le m
        have h2 : (Nat.unpair m).2 ≤ m := Nat.unpair_right_le m
        dsimp only [fPair]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.sum_product']
      calc (Finset.range N).sum (fun m => (diag m).weight)
          = ((Finset.range N).image fPair).sum (fun p => (covers p.1 p.2).weight) := by
              rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
        _ ≤ ((Finset.range (N + 1)).product (Finset.range (N + 1))).sum
              (fun p => (covers p.1 p.2).weight) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp
                rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
                exact hmaps m hm
              · intro p _ _
                exact Cylinder.weight_nonneg _
    have hinner : (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun j => (covers k j).weight)) <
        (Finset.range (N + 1)).sum (fun k => ε * (1 / 2 : ℚ) ^ (k + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      intro k _
      exact hcovers_wt k (N + 1)
    have hgeom : (Finset.range (N + 1)).sum (fun k => ε * (1 / 2 : ℚ) ^ (k + 1)) < ε := by
      rw [← Finset.mul_sum]
      calc ε * (Finset.range (N + 1)).sum (fun k => (1 / 2 : ℚ) ^ (k + 1))
          < ε * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one (N + 1)) hε
        _ = ε := mul_one ε
    linarith

/-- Binary union of two measure-zero sets has measure zero. -/
theorem cantorMeasureZero_union {S T : Set Oracle}
    (hS : CantorMeasureZero S) (hT : CantorMeasureZero T) :
    CantorMeasureZero (S ∪ T) := by
  let fam : Nat → Set Oracle := fun k => if k = 0 then S else T
  have hsub : S ∪ T ⊆ ⋃ k : Nat, fam k := by
    intro A hA
    rcases hA with hAS | hAT
    · exact Set.mem_iUnion.mpr ⟨0, hAS⟩
    · exact Set.mem_iUnion.mpr ⟨1, hAT⟩
  refine cantorMeasureZero_mono hsub (cantorMeasureZero_iUnion fun k => ?_)
  by_cases hk : k = 0 <;> simp [fam, hk, hS, hT]

/-- Summable-tail Borel–Cantelli criterion: if for every `ε > 0`, `S` is covered by a countable
sequence of cylinder lists whose partial total weights stay below `ε`, then `CantorMeasureZero S`. -/
theorem cantorMeasureZero_of_tail_covers {S : Set Oracle}
    (htail : ∀ ε : ℚ, 0 < ε →
      ∃ pieces : Nat → List Cylinder,
        (∀ A ∈ S, ∃ k : Nat, ∃ c ∈ pieces k, c.mem A) ∧
        (∀ K : Nat, (Finset.range K).sum (fun k => ((pieces k).map Cylinder.weight).sum) < ε)) :
    CantorMeasureZero S := by
  intro ε hε
  obtain ⟨pieces, hcov, hwt⟩ := htail (ε / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_pow_half_lt (show (0 : ℚ) < ε / 2 by linarith)
  let grid : Nat → Nat → Cylinder := fun k j =>
    if h : j < (pieces k).length then (pieces k)[j]
    else Cylinder.prefixFalse (M + Nat.pair k j + 1)
  let cover : Nat → Cylinder := fun m =>
    let p := Nat.unpair m
    grid p.1 p.2
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    obtain ⟨k, c, hc_mem, hcA⟩ := hcov A hA
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
    refine ⟨Nat.pair k j, ?_⟩
    simp [cover, grid, Nat.unpair_pair, hj, hcA]
  · intro N
    let piecePart := (Finset.range N).sum (fun m =>
      let p := Nat.unpair m
      if h : p.2 < (pieces p.1).length then ((pieces p.1)[p.2]).weight else 0)
    let padPart := (Finset.range N).sum (fun m =>
      let p := Nat.unpair m
      if _ : p.2 < (pieces p.1).length then (0 : ℚ)
      else (1 / 2 : ℚ) ^ (M + m + 1))
    have hsplit : (Finset.range N).sum (fun m => (cover m).weight) = piecePart + padPart := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [cover, grid]
      by_cases hlt : (Nat.unpair m).2 < (pieces (Nat.unpair m).1).length
      · simp [hlt]
      · simp [hlt, Cylinder.weight_prefixFalse, Nat.pair_unpair]
    rw [hsplit]
    have hpiece_lt : piecePart < ε / 2 := by
      let fPair : Nat → Nat × Nat := Nat.unpair
      have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, fPair a = fPair b → a = b := by
        intro a _ b _ hab
        have := congrArg (fun p : Nat × Nat => Nat.pair p.1 p.2) hab
        simpa [fPair, Nat.pair_unpair] using this
      have hmaps : ∀ m ∈ Finset.range N,
          fPair m ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)) := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have h1 : (Nat.unpair m).1 ≤ m := Nat.unpair_left_le m
        have h2 : (Nat.unpair m).2 ≤ m := Nat.unpair_right_le m
        dsimp only [fPair]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hle1 : piecePart ≤ (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun j =>
            if h : j < (pieces k).length then ((pieces k)[j]).weight else 0)) := by
        rw [← Finset.sum_product']
        calc piecePart
            = ((Finset.range N).image fPair).sum (fun p =>
                if h : p.2 < (pieces p.1).length then ((pieces p.1)[p.2]).weight else 0) := by
                rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
          _ ≤ ((Finset.range (N + 1)).product (Finset.range (N + 1))).sum (fun p =>
                if h : p.2 < (pieces p.1).length then ((pieces p.1)[p.2]).weight else 0) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
                  exact hmaps m hm
                · intro p _ _
                  split_ifs
                  · exact Cylinder.weight_nonneg _
                  · exact le_refl 0
      have hle2 : (Finset.range (N + 1)).sum (fun k =>
          (Finset.range (N + 1)).sum (fun j =>
            if h : j < (pieces k).length then ((pieces k)[j]).weight else 0)) ≤
          (Finset.range (N + 1)).sum (fun k => ((pieces k).map Cylinder.weight).sum) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sum_range_getElem_eq_list_map_sum (pieces k) Cylinder.weight]
        by_cases hlen : N + 1 ≤ (pieces k).length
        · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
          intro j _ _
          split_ifs
          · exact Cylinder.weight_nonneg _
          · exact le_refl 0
        · push Not at hlen
          have hsub : Finset.range (pieces k).length ⊆ Finset.range (N + 1) :=
            Finset.range_mono (le_of_lt hlen)
          rw [← Finset.sum_subset hsub]
          intro j _ hnot
          have hge : (pieces k).length ≤ j := Nat.not_lt.mp (by simpa [Finset.mem_range] using hnot)
          simp [Nat.not_lt.mpr hge]
      exact lt_of_le_of_lt (le_trans hle1 hle2) (hwt (N + 1))
    have hpad_lt : padPart < ε / 2 := by
      have hpad_le : padPart ≤
          (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun m => (1 / 2 : ℚ) ^ (m + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m _
        by_cases hlt : (Nat.unpair m).2 < (pieces (Nat.unpair m).1).length
        · simp only [hlt, ↓reduceDIte]
          positivity
        · simp only [hlt, ↓reduceDIte]
          rw [show M + m + 1 = M + (m + 1) by omega, pow_add]
      have hlt1 := geom_half_sum_lt_one N
      have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
      calc padPart
          ≤ (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun m => (1 / 2 : ℚ) ^ (m + 1)) := hpad_le
        _ < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left hlt1 hpos
        _ = (1 / 2 : ℚ) ^ M := mul_one _
        _ < ε / 2 := hM
    linarith

/-- Countable intersection of measure-`1` random-oracle events has measure `1`. -/
theorem randomOracleEvent_iInter {S : Nat → Set Oracle}
    (hS : ∀ k : Nat, RandomOracleEvent (S k)) :
    RandomOracleEvent (⋂ k : Nat, S k) := by
  unfold RandomOracleEvent
  rw [Set.compl_iInter]
  exact cantorMeasureZero_iUnion hS

/-- Binary intersection of two measure-`1` random-oracle events has measure `1`. -/
theorem randomOracleEvent_inter {S T : Set Oracle}
    (hS : RandomOracleEvent S) (hT : RandomOracleEvent T) :
    RandomOracleEvent (S ∩ T) := by
  unfold RandomOracleEvent
  rw [Set.compl_inter]
  exact cantorMeasureZero_union hS hT

/-- Monotonicity of `RandomOracleEvent` under set inclusion. -/
theorem randomOracleEvent_mono {S T : Set Oracle} (hST : S ⊆ T) (hS : RandomOracleEvent S) :
    RandomOracleEvent T :=
  cantorMeasureZero_mono (Set.compl_subset_compl.mpr hST) hS

/-- Checks whether a finite prefix `p : List Bool` is consistent with cylinder `c`. -/
def prefixConsistent (p : List Bool) (c : Cylinder) : Bool :=
  c.constraints.all fun kv =>
    match p[kv.1]? with
    | none => true
    | some b => b == kv.2

/-- Counts constraints in cylinder `c` whose indices lie at or beyond `p.length`. -/
def prefixRemCount (p : List Bool) (c : Cylinder) : Nat :=
  (c.constraints.filter fun kv => decide (p.length ≤ kv.1)).length

/-- Conditional dyadic measure of cylinder `c` given oracle prefix `p`. -/
def condWeight (p : List Bool) (c : Cylinder) : ℚ :=
  if prefixConsistent p c then (1 / 2 : ℚ) ^ prefixRemCount p c else 0

/-- Conditional weight is always nonnegative. -/
theorem condWeight_nonneg (p : List Bool) (c : Cylinder) : 0 ≤ condWeight p c := by
  unfold condWeight
  split_ifs
  · positivity
  · exact le_refl 0

/-- Martingale averaging identity: `(condWeight (p ++ [false]) c + condWeight (p ++ [true]) c) / 2
= condWeight p c`. -/
theorem condWeight_martingale (p : List Bool) (c : Cylinder) :
    (condWeight (p ++ [false]) c + condWeight (p ++ [true]) c) / 2 = condWeight p c := by
  have hget_lt : ∀ (b : Bool) (i : Nat), i < p.length →
      (p ++ [b])[i]? = p[i]? := fun b i hi => by
    rw [List.getElem?_append_left hi]
  have hget_eq : ∀ (b : Bool), (p ++ [b])[p.length]? = some b := fun b => by
    rw [List.getElem?_append_right (le_refl _)]
    simp
  have hget_gt : ∀ (b : Bool) (i : Nat), p.length < i →
      (p ++ [b])[i]? = none := fun b i hi => by
    apply List.getElem?_eq_none
    simp only [List.length_append, List.length_singleton]
    omega
  by_cases hcons : prefixConsistent p c = false
  · have hcons_b : ∀ b : Bool, prefixConsistent (p ++ [b]) c = false := by
      intro b
      unfold prefixConsistent at hcons ⊢
      rw [List.all_eq_false] at hcons ⊢
      rcases hcons with ⟨kv, hkv, hbad⟩
      refine ⟨kv, hkv, ?_⟩
      by_cases hlt : kv.1 < p.length
      · rwa [hget_lt b kv.1 hlt]
      · have hnone : p[kv.1]? = none := List.getElem?_eq_none (Nat.not_lt.mp hlt)
        simp [hnone] at hbad
    simp [condWeight, hcons, hcons_b false, hcons_b true]
  · have hcons_true : prefixConsistent p c = true := Bool.eq_true_of_not_eq_false hcons
    have hcons_all : ∀ kv ∈ c.constraints,
        (match p[kv.1]? with | none => true | some b => b == kv.2) = true :=
      List.all_eq_true.mp hcons_true
    by_cases hex : ∃ v : Bool, (p.length, v) ∈ c.constraints
    · rcases hex with ⟨v, hv_mem⟩
      have huniq : ∀ kv ∈ c.constraints, kv.1 = p.length → kv = (p.length, v) := by
        intro kv hkv hkey
        have hnd := c.nodupKeys
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hkv
        obtain ⟨i2, hi2, hv_eq⟩ := List.getElem_of_mem hv_mem
        have hsame : (c.constraints.map Prod.fst)[i1]'(by simp [hi1]) =
            (c.constraints.map Prod.fst)[i2]'(by simp [hi2]) := by
          simp [hv_eq, hkey]
        have hi_eq : i1 = i2 := by
          have hfin : (⟨i1, by simp [hi1]⟩ : Fin (c.constraints.map Prod.fst).length) =
              ⟨i2, by simp [hi2]⟩ := (List.nodup_iff_injective_getElem.mp hnd) hsame
          exact congrArg Fin.val hfin
        subst hi_eq
        exact hv_eq
      have hcons_match : prefixConsistent (p ++ [v]) c = true := by
        unfold prefixConsistent
        apply List.all_eq_true.mpr
        intro kv hkv
        by_cases hlt : kv.1 < p.length
        · rw [hget_lt v kv.1 hlt]; exact hcons_all kv hkv
        · by_cases heq : kv.1 = p.length
          · have hkv_eq := huniq kv hkv heq
            rw [hkv_eq, hget_eq v]; simp
          · have hgt : p.length < kv.1 := by omega
            rw [hget_gt v kv.1 hgt]
      have hcons_opp : prefixConsistent (p ++ [!v]) c = false := by
        unfold prefixConsistent
        rw [List.all_eq_false]
        refine ⟨(p.length, v), hv_mem, ?_⟩
        rw [hget_eq (!v)]
        cases v <;> simp
      have hrem_drop : prefixRemCount p c = prefixRemCount (p ++ [v]) c + 1 := by
        unfold prefixRemCount
        simp only [List.length_append, List.length_singleton]
        have haux : ∀ l : List (Nat × Bool), (l.map Prod.fst).Nodup →
            ((p.length, v) ∈ l →
              (l.filter fun kv => decide (p.length ≤ kv.1)).length =
              (l.filter fun kv => decide (p.length + 1 ≤ kv.1)).length + 1) ∧
            ((∀ w, (p.length, w) ∉ l) →
              (l.filter fun kv => decide (p.length ≤ kv.1)).length =
              (l.filter fun kv => decide (p.length + 1 ≤ kv.1)).length) := by
          intro l
          induction l with
          | nil => intro _; exact ⟨fun h => (by cases h), fun _ => rfl⟩
          | cons a t ih =>
              intro hnd
              simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
              rcases hnd with ⟨hnotmem, hnd_t⟩
              obtain ⟨ih1, ih2⟩ := ih hnd_t
              constructor
              · intro hmem
                rcases List.mem_cons.mp hmem with rfl | hmem_t
                · have hnot_t : ∀ w, (p.length, w) ∉ t := by
                    intro w hw
                    exact hnotmem ⟨(p.length, w), hw, rfl⟩
                  simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte,
                    show ¬ (p.length + 1 ≤ p.length) by omega, decide_false,
                    Bool.false_eq_true, List.length_cons]
                  rw [ih2 hnot_t]
                · have hne : a.1 ≠ p.length := by
                    intro heq
                    exact hnotmem ⟨(p.length, v), hmem_t, heq.symm⟩
                  have hiff : (p.length ≤ a.1) ↔ (p.length + 1 ≤ a.1) := by omega
                  by_cases ha : p.length ≤ a.1
                  · have ha' : p.length + 1 ≤ a.1 := hiff.mp ha
                    simp only [List.filter_cons, ha, ha', decide_true, ↓reduceIte,
                      List.length_cons]
                    rw [ih1 hmem_t]
                  · have ha' : ¬ (p.length + 1 ≤ a.1) := mt hiff.mpr ha
                    simp only [List.filter_cons, ha, ha', decide_false, Bool.false_eq_true,
                      ↓reduceIte]
                    exact ih1 hmem_t
              · intro hnone
                have hne : a.1 ≠ p.length := by
                  intro heq
                  exact hnone a.2 (by rw [← heq]; exact List.mem_cons_self)
                have hnone_t : ∀ w, (p.length, w) ∉ t :=
                  fun w hw => hnone w (List.mem_cons_of_mem a hw)
                have hiff : (p.length ≤ a.1) ↔ (p.length + 1 ≤ a.1) := by omega
                by_cases ha : p.length ≤ a.1
                · have ha' : p.length + 1 ≤ a.1 := hiff.mp ha
                  simp only [List.filter_cons, ha, ha', decide_true, ↓reduceIte, List.length_cons]
                  rw [ih2 hnone_t]
                · have ha' : ¬ (p.length + 1 ≤ a.1) := mt hiff.mpr ha
                  simp only [List.filter_cons, ha, ha', decide_false, Bool.false_eq_true,
                    ↓reduceIte]
                  exact ih2 hnone_t
        exact (haux c.constraints c.nodupKeys).1 hv_mem
      cases v
      · simp only [Bool.not_false] at hcons_opp
        simp only [condWeight, hcons_true, hcons_match, hcons_opp, ↓reduceIte,
          Bool.false_eq_true, add_zero, hrem_drop, pow_succ]
        ring
      · simp only [Bool.not_true] at hcons_opp
        simp only [condWeight, hcons_true, hcons_match, hcons_opp, ↓reduceIte,
          Bool.false_eq_true, zero_add, hrem_drop, pow_succ]
        ring
    · push Not at hex
      have hcons_b : ∀ b : Bool, prefixConsistent (p ++ [b]) c = true := by
        intro b
        unfold prefixConsistent
        apply List.all_eq_true.mpr
        intro kv hkv
        by_cases hlt : kv.1 < p.length
        · rw [hget_lt b kv.1 hlt]; exact hcons_all kv hkv
        · have hne : kv.1 ≠ p.length := fun heq => hex kv.2 (heq ▸ hkv)
          have hgt : p.length < kv.1 := by omega
          rw [hget_gt b kv.1 hgt]
      have hrem_eq : ∀ b : Bool, prefixRemCount (p ++ [b]) c = prefixRemCount p c := by
        intro b
        unfold prefixRemCount
        simp only [List.length_append, List.length_singleton]
        congr 1
        apply List.filter_congr
        intro kv hkv
        have hne : kv.1 ≠ p.length := fun heq => hex kv.2 (heq ▸ hkv)
        have hiff : (p.length + 1 ≤ kv.1) ↔ (p.length ≤ kv.1) := by omega
        simp [hiff]
      simp only [condWeight, hcons_true, hcons_b false, hcons_b true,
        hrem_eq false, hrem_eq true, ↓reduceIte]
      ring

/-- Conditional weight satisfies `condWeight p c ≤ 2 ^ p.length * c.weight`. -/
theorem condWeight_le_pow_mul_weight (p : List Bool) (c : Cylinder) :
    condWeight p c ≤ (2 : ℚ) ^ p.length * c.weight := by
  induction p using List.reverseRecOn with
  | nil => simp [condWeight, Cylinder.weight, prefixConsistent, prefixRemCount]
  | append_singleton p b ih =>
      have hm := condWeight_martingale p c
      have h0 := condWeight_nonneg (p ++ [false]) c
      have h1 := condWeight_nonneg (p ++ [true]) c
      have hstep : condWeight (p ++ [b]) c ≤ 2 * condWeight p c := by
        cases b <;> linarith
      simp only [List.length_append, List.length_singleton, pow_succ]
      linarith

/-- If cylinder `c` covers oracle `A` and prefix `p` agrees with `A` past all constrained indices
of `c`, then `condWeight p c = 1`. -/
theorem condWeight_eq_one_of_mem {A : Oracle} {c : Cylinder} (hA : c.mem A)
    {p : List Bool} (hp_agree : ∀ i : Nat, (hi : i < p.length) → p[i] = A i)
    (hp_long : ∀ kv ∈ c.constraints, kv.1 < p.length) :
    condWeight p c = 1 := by
  unfold condWeight
  have hcons : prefixConsistent p c = true := by
    unfold prefixConsistent
    apply List.all_eq_true.mpr
    intro kv hkv
    have hlt := hp_long kv hkv
    rw [List.getElem?_eq_getElem hlt, hp_agree kv.1 hlt, hA kv hkv]
    simp
  have hrem : prefixRemCount p c = 0 := by
    unfold prefixRemCount
    have hnil : c.constraints.filter (fun kv => decide (p.length ≤ kv.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro kv hkv
      have hlt := hp_long kv hkv
      simp [Nat.not_le.mpr hlt]
    simp [hnil]
  simp [hcons, hrem]

/-- No dyadic cylinder has Cantor measure zero. -/
theorem not_cantorMeasureZero_cylinder (c₀ : Cylinder) :
    ¬ CantorMeasureZero {A : Oracle | c₀.mem A} := by
  intro hzero
  let L : Nat := c₀.constraints.foldl (fun acc kv => max acc (kv.1 + 1)) 0
  have hL : ∀ kv ∈ c₀.constraints, kv.1 < L := by
    have haux : ∀ (l : List (Nat × Bool)) (init : Nat),
        (∀ kv ∈ l, kv.1 < l.foldl (fun acc kv => max acc (kv.1 + 1)) init) ∧
        init ≤ l.foldl (fun acc kv => max acc (kv.1 + 1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
      | cons kv t ih =>
          intro init
          obtain ⟨ht1, ht2⟩ := ih (max init (kv.1 + 1))
          refine ⟨?_, le_trans (le_max_left _ _) ht2⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) ht2)
          · exact ht1 x hx'
    exact (haux c₀.constraints 0).1
  let p₀ : List Bool := List.ofFn (fun i : Fin L =>
    match c₀.constraints.find? (fun kv => kv.1 == i.val) with
    | some kv => kv.2
    | none => false)
  have hp₀_len : p₀.length = L := List.length_ofFn
  have hp₀_c₀ : ∀ kv (hkv : kv ∈ c₀.constraints),
      p₀[kv.1]'(by rw [hp₀_len]; exact hL kv hkv) = kv.2 := by
    intro kv hkv
    simp only [p₀, List.getElem_ofFn]
    have hfind : c₀.constraints.find? (fun x => x.1 == kv.1) = some kv := by
      have hmem_some : (c₀.constraints.find? (fun x => x.1 == kv.1)).isSome := by
        rw [List.find?_isSome]
        exact ⟨kv, hkv, by simp⟩
      rcases Option.isSome_iff_exists.mp hmem_some with ⟨x, hx⟩
      have hx_in : x ∈ c₀.constraints := List.mem_of_find?_eq_some hx
      have hx_key : x.1 = kv.1 := of_decide_eq_true (by simpa using List.find?_some hx)
      have heq : x = kv := by
        have hnd := c₀.nodupKeys
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hx_in
        obtain ⟨i2, hi2, hkv_eq⟩ := List.getElem_of_mem hkv
        have hsame : (c₀.constraints.map Prod.fst)[i1]'(by simp [hi1]) =
            (c₀.constraints.map Prod.fst)[i2]'(by simp [hi2]) := by
          simp [hkv_eq, hx_key]
        have hi_eq : i1 = i2 := by
          have hfin : (⟨i1, by simp [hi1]⟩ : Fin (c₀.constraints.map Prod.fst).length) =
              ⟨i2, by simp [hi2]⟩ := (List.nodup_iff_injective_getElem.mp hnd) hsame
          exact congrArg Fin.val hfin
        subst hi_eq
        exact hkv_eq
      rw [hx, heq]
    simp [hfind]
  obtain ⟨cover, hcov, hwt⟩ :=
    hzero ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ L) (by positivity)
  have hbase : ∀ N : Nat, (Finset.range N).sum (fun i => condWeight p₀ (cover i)) ≤ 1 / 2 := by
    intro N
    calc (Finset.range N).sum (fun i => condWeight p₀ (cover i))
        ≤ (Finset.range N).sum (fun i => (2 : ℚ) ^ L * (cover i).weight) := by
            apply Finset.sum_le_sum
            intro i _
            simpa [hp₀_len] using condWeight_le_pow_mul_weight p₀ (cover i)
      _ = (2 : ℚ) ^ L * (Finset.range N).sum (fun i => (cover i).weight) := by
            rw [← Finset.mul_sum]
      _ ≤ (2 : ℚ) ^ L * ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ L) :=
            mul_le_mul_of_nonneg_left (le_of_lt (hwt N)) (by positivity)
      _ = (1 / 2 : ℚ) * ((2 : ℚ) * (1 / 2 : ℚ)) ^ L := by rw [mul_pow]; ring
      _ = 1 / 2 := by norm_num
  have hstep_exists : ∀ p : List Bool,
      (∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2) →
      ∃ b : Bool,
        ∀ N : Nat, (Finset.range N).sum (fun i => condWeight (p ++ [b]) (cover i)) ≤ 1 / 2 := by
    intro p hp
    by_contra hnone
    push Not at hnone
    obtain ⟨N0, hN0⟩ := hnone false
    obtain ⟨N1, hN1⟩ := hnone true
    let N := max N0 N1
    have h0 : 1 / 2 < (Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) :=
      lt_of_lt_of_le hN0 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left _ _)) (fun i _ _ => condWeight_nonneg _ _))
    have h1 : 1 / 2 < (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i)) :=
      lt_of_lt_of_le hN1 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_right _ _)) (fun i _ _ => condWeight_nonneg _ _))
    have havg : ((Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) +
        (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i))) / 2 =
        (Finset.range N).sum (fun i => condWeight p (cover i)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      exact condWeight_martingale p (cover i)
    have hle := hp N
    linarith
  let Good := { p : List Bool //
    L ≤ p.length ∧ ∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2 }
  let nextGood : Good → Good := fun g =>
    let b := Classical.choose (hstep_exists g.1 g.2.2)
    ⟨g.1 ++ [b], by simp; omega, Classical.choose_spec (hstep_exists g.1 g.2.2)⟩
  let seq : Nat → Good := fun n => Nat.rec ⟨p₀, by omega, hbase⟩ (fun _ cur => nextGood cur) n
  have hseq_len : ∀ n : Nat, (seq n).1.length = L + n := by
    intro n
    induction n with
    | zero => simpa [seq] using hp₀_len
    | succ n ih =>
        change ((seq n).1 ++ [_]).length = L + (n + 1)
        simp [ih]
        omega
  have hseq_prefix : ∀ n m : Nat, (hnm : n ≤ m) →
      ∀ i : Nat, (hi : i < (seq n).1.length) →
        (seq m).1[i]'(by have h1 := hseq_len n; have h2 := hseq_len m; omega) = (seq n).1[i] := by
    intro n m hnm
    induction hnm with
    | refl => intro i _; rfl
    | @step m hle ih =>
        intro i hi
        have hnm' : n ≤ m := hle
        have hi_m : i < (seq m).1.length := by
          have h1 := hseq_len n; have h2 := hseq_len m; omega
        change ((seq m).1 ++ [_])[i]'_ = (seq n).1[i]
        rw [List.getElem_append_left hi_m]
        exact ih i hi
  let A : Oracle := fun i => (seq (i + 1)).1[i]'(by have h := hseq_len (i + 1); omega)
  have hA_agree : ∀ n i : Nat, (hi : i < (seq n).1.length) → (seq n).1[i] = A i := by
    intro n i hi
    dsimp only [A]
    by_cases hle : n ≤ i + 1
    · exact (hseq_prefix n (i + 1) hle i hi).symm
    · push Not at hle
      exact hseq_prefix (i + 1) n (le_of_lt hle) i (by have h := hseq_len (i + 1); omega)
  have hA_c₀ : c₀.mem A := by
    intro kv hkv
    have h1 := hA_agree 0 kv.1 (by rw [hseq_len 0]; exact hL kv hkv)
    rw [← h1]
    exact hp₀_c₀ kv hkv
  obtain ⟨idx, hidx⟩ := hcov A hA_c₀
  let K : Nat := (cover idx).constraints.foldl (fun acc kv => max acc (kv.1 + 1)) 0
  have hK : ∀ kv ∈ (cover idx).constraints, kv.1 < K := by
    have haux : ∀ (l : List (Nat × Bool)) (init : Nat),
        (∀ kv ∈ l, kv.1 < l.foldl (fun acc kv => max acc (kv.1 + 1)) init) ∧
        init ≤ l.foldl (fun acc kv => max acc (kv.1 + 1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
      | cons kv t ih =>
          intro init
          obtain ⟨ht1, ht2⟩ := ih (max init (kv.1 + 1))
          refine ⟨?_, le_trans (le_max_left _ _) ht2⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) ht2)
          · exact ht1 x hx'
    exact (haux (cover idx).constraints 0).1
  have hcw1 : condWeight (seq K).1 (cover idx) = 1 :=
    condWeight_eq_one_of_mem hidx (hA_agree K) (fun kv hkv => by
      have hlen := hseq_len K
      have hlt := hK kv hkv
      omega)
  have hsum_le := (seq K).2.2 (idx + 1)
  have hterm_le : condWeight (seq K).1 (cover idx) ≤
      (Finset.range (idx + 1)).sum (fun i => condWeight (seq K).1 (cover i)) :=
    Finset.single_le_sum (fun i _ => condWeight_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  linarith

/-- Cantor space `{0,1}^ℕ` does not have Cantor measure zero. -/
theorem not_cantorMeasureZero_univ : ¬ CantorMeasureZero (Set.univ : Set Oracle) := by
  have heq : (Set.univ : Set Oracle) = {A : Oracle | Cylinder.empty.mem A} := by
    ext A; simp [Cylinder.mem_empty]
  rw [heq]
  exact not_cantorMeasureZero_cylinder Cylinder.empty

/-- Every measure-zero set has an oracle outside it. -/
theorem exists_not_mem_of_cantorMeasureZero {S : Set Oracle} (hS : CantorMeasureZero S) :
    ∃ A : Oracle, A ∉ S := by
  by_contra h
  push Not at h
  exact not_cantorMeasureZero_univ (cantorMeasureZero_mono (fun A _ => h A) hS)

/-- Every measure-`1` random-oracle event is nonempty. -/
theorem exists_mem_of_randomOracleEvent {S : Set Oracle} (hS : RandomOracleEvent S) :
    ∃ A : Oracle, A ∈ S := by
  obtain ⟨A, hA⟩ := exists_not_mem_of_cantorMeasureZero hS
  exact ⟨A, by simpa using hA⟩

/-! ## Section 3: Concrete Clocked Polynomial-Time Oracle Machines (`OracleWExpr`, `OracleWProg`) -/

/-- Syntactic AST for concrete clocked polynomial-time oracle machines operating on binary words.
Each evaluation step charges `1` unit of fuel; word lengths and query lengths grow linearly with
consumed fuel, and `sim` performs step-charged universal simulation of serialized programs. -/
inductive OracleWExpr : Type where
  -- Read register `i` from the current word environment (`[]` if out of bounds).
  | var (i : Nat)
  -- Emit a fixed binary word literal.
  | constWord (w : Word)
  -- Prepend bit `b` to the word returned by `e`.
  | consBit (b : Bool) (e : OracleWExpr)
  -- Drop the leading bit of the word returned by `e` (`[]` on `[]`).
  | tailWord (e : OracleWExpr)
  -- Extract the leading bit as a singleton word (`[]` on `[]`).
  | headWord (e : OracleWExpr)
  -- Word equality test returning `[true]` if equal and `[]` otherwise.
  | eqWord (e₁ e₂ : OracleWExpr)
  -- Conditional branch testing non-emptiness of `c`.
  | ite (c t e : OracleWExpr)
  -- Local `let` binding prepending `e₁`'s value onto `env` for `e₂`.
  | letIn (e₁ e₂ : OracleWExpr)
  -- Adaptive oracle query: evaluate `e` to `q`, query `A (wordToNat q)`, record `q`,
  -- and return `[A (wordToNat q)]`.
  | query (e : OracleWExpr)
  -- Clean subroutine call evaluating `body` in the 1-word environment `[vArg]`.
  | call (eArg body : OracleWExpr)
  -- Bounded two-accumulator loop iterating `|cnt|` times with environment `acc1 :: acc2 :: env`,
  -- returning the final `acc1`.
  | iter (cnt init1 init2 step1 step2 : OracleWExpr)
  -- Charged universal simulation: decode `eCode`, run it on `[eInp]` for `|eBud|` steps.
  | sim (eCode eInp eBud : OracleWExpr)
  deriving DecidableEq, Repr

/-- Maximum length of any word in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Every register lookup in `env` has length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen : ∀ (env : List Word) (i : Nat),
    (env.getD i []).length ≤ maxEnvLen env
  | [], _ => by simp [maxEnvLen]
  | w :: _, 0 => by simp [maxEnvLen]
  | _ :: ws, i + 1 => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, maxEnvLen]
      exact le_trans (getD_length_le_maxEnvLen ws i) (le_max_right _ _)

/-- Maximum constant-literal length occurring in an `OracleWExpr` (at least `1`). -/
def maxConstLen : OracleWExpr → Nat
  | .var _ => 1
  | .constWord w => max 1 w.length
  | .consBit _ e => maxConstLen e
  | .tailWord e => maxConstLen e
  | .headWord e => maxConstLen e
  | .eqWord e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .ite c t e => max (maxConstLen c) (max (maxConstLen t) (maxConstLen e))
  | .letIn e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .query e => maxConstLen e
  | .call eArg body => max (maxConstLen eArg) (maxConstLen body)
  | .iter cnt i1 i2 s1 s2 =>
      max (maxConstLen cnt)
        (max (maxConstLen i1) (max (maxConstLen i2) (max (maxConstLen s1) (maxConstLen s2))))
  | .sim c i b => max (maxConstLen c) (max (maxConstLen i) (maxConstLen b))

/-- `maxConstLen` is always at least `1`. -/
theorem one_le_maxConstLen : ∀ e : OracleWExpr, 1 ≤ maxConstLen e
  | .var _ => le_refl 1
  | .constWord _ => le_max_left 1 _
  | .consBit _ e => one_le_maxConstLen e
  | .tailWord e => one_le_maxConstLen e
  | .headWord e => one_le_maxConstLen e
  | .eqWord e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .ite c _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .letIn e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .query e => one_le_maxConstLen e
  | .call eArg _ => le_trans (one_le_maxConstLen eArg) (le_max_left _ _)
  | .iter cnt _ _ _ _ => le_trans (one_le_maxConstLen cnt) (le_max_left _ _)
  | .sim c _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)

/-- Prefix-free binary serialization of an `OracleWExpr`. Each constructor uses a unary opcode tag
followed by its serialized fields, so every literal word appears verbatim inside the encoding. -/
def encodeWExpr : OracleWExpr → Word
  | .var i => unaryWord 0 ++ unaryWord i
  | .constWord w => unaryWord 1 ++ unaryWord w.length ++ w
  | .consBit false e => unaryWord 2 ++ encodeWExpr e
  | .consBit true e => unaryWord 3 ++ encodeWExpr e
  | .tailWord e => unaryWord 4 ++ encodeWExpr e
  | .headWord e => unaryWord 5 ++ encodeWExpr e
  | .eqWord e₁ e₂ => unaryWord 6 ++ encodeWExpr e₁ ++ encodeWExpr e₂
  | .ite c t e => unaryWord 7 ++ encodeWExpr c ++ encodeWExpr t ++ encodeWExpr e
  | .letIn e₁ e₂ => unaryWord 8 ++ encodeWExpr e₁ ++ encodeWExpr e₂
  | .query e => unaryWord 9 ++ encodeWExpr e
  | .call eArg body => unaryWord 10 ++ encodeWExpr eArg ++ encodeWExpr body
  | .iter cnt i1 i2 s1 s2 =>
      unaryWord 11 ++ encodeWExpr cnt ++ encodeWExpr i1 ++ encodeWExpr i2 ++
        encodeWExpr s1 ++ encodeWExpr s2
  | .sim c i b => unaryWord 12 ++ encodeWExpr c ++ encodeWExpr i ++ encodeWExpr b

/-- Fueled prefix-free parser returning the decoded `OracleWExpr` and unconsumed suffix. -/
def decodeWExprAux : Nat → Word → Option (OracleWExpr × Word)
  | 0, _ => none
  | fuel + 1, xs =>
      (parseUnaryWord xs).bind fun ⟨tag, r0⟩ =>
        match tag with
        | 0 => (parseUnaryWord r0).map fun ⟨i, r1⟩ => (.var i, r1)
        | 1 =>
            (parseUnaryWord r0).bind fun ⟨len, r1⟩ =>
              if len ≤ r1.length then some (.constWord (r1.take len), r1.drop len) else none
        | 2 => (decodeWExprAux fuel r0).map fun ⟨e, r1⟩ => (.consBit false e, r1)
        | 3 => (decodeWExprAux fuel r0).map fun ⟨e, r1⟩ => (.consBit true e, r1)
        | 4 => (decodeWExprAux fuel r0).map fun ⟨e, r1⟩ => (.tailWord e, r1)
        | 5 => (decodeWExprAux fuel r0).map fun ⟨e, r1⟩ => (.headWord e, r1)
        | 6 =>
            (decodeWExprAux fuel r0).bind fun ⟨e₁, r1⟩ =>
              (decodeWExprAux fuel r1).map fun ⟨e₂, r2⟩ => (.eqWord e₁ e₂, r2)
        | 7 =>
            (decodeWExprAux fuel r0).bind fun ⟨c, r1⟩ =>
              (decodeWExprAux fuel r1).bind fun ⟨t, r2⟩ =>
                (decodeWExprAux fuel r2).map fun ⟨e, r3⟩ => (.ite c t e, r3)
        | 8 =>
            (decodeWExprAux fuel r0).bind fun ⟨e₁, r1⟩ =>
              (decodeWExprAux fuel r1).map fun ⟨e₂, r2⟩ => (.letIn e₁ e₂, r2)
        | 9 => (decodeWExprAux fuel r0).map fun ⟨e, r1⟩ => (.query e, r1)
        | 10 =>
            (decodeWExprAux fuel r0).bind fun ⟨eArg, r1⟩ =>
              (decodeWExprAux fuel r1).map fun ⟨body, r2⟩ => (.call eArg body, r2)
        | 11 =>
            (decodeWExprAux fuel r0).bind fun ⟨cnt, r1⟩ =>
              (decodeWExprAux fuel r1).bind fun ⟨i1, r2⟩ =>
                (decodeWExprAux fuel r2).bind fun ⟨i2, r3⟩ =>
                  (decodeWExprAux fuel r3).bind fun ⟨s1, r4⟩ =>
                    (decodeWExprAux fuel r4).map fun ⟨s2, r5⟩ => (.iter cnt i1 i2 s1 s2, r5)
        | 12 =>
            (decodeWExprAux fuel r0).bind fun ⟨c, r1⟩ =>
              (decodeWExprAux fuel r1).bind fun ⟨i, r2⟩ =>
                (decodeWExprAux fuel r2).map fun ⟨b, r3⟩ => (.sim c i b, r3)
        | _ => none

/-- Decodes a full serialized `OracleWExpr` word, succeeding only if all bits are consumed. -/
def decodeWExpr (xs : Word) : Option OracleWExpr :=
  match decodeWExprAux (xs.length + 1) xs with
  | some (e, []) => some e
  | _ => none

/-- Structural recursion depth of an `OracleWExpr`. -/
def exprDepth : OracleWExpr → Nat
  | .var _ => 1
  | .constWord _ => 1
  | .consBit _ e => exprDepth e + 1
  | .tailWord e => exprDepth e + 1
  | .headWord e => exprDepth e + 1
  | .eqWord e₁ e₂ => max (exprDepth e₁) (exprDepth e₂) + 1
  | .ite c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e)) + 1
  | .letIn e₁ e₂ => max (exprDepth e₁) (exprDepth e₂) + 1
  | .query e => exprDepth e + 1
  | .call eArg body => max (exprDepth eArg) (exprDepth body) + 1
  | .iter cnt i1 i2 s1 s2 =>
      max (exprDepth cnt) (max (exprDepth i1) (max (exprDepth i2)
        (max (exprDepth s1) (exprDepth s2)))) + 1
  | .sim c i b => max (exprDepth c) (max (exprDepth i) (exprDepth b)) + 1

/-- Every serialized `OracleWExpr` has length at least its structural depth. -/
theorem exprDepth_le_encodeWExpr_length : ∀ e : OracleWExpr, exprDepth e ≤ (encodeWExpr e).length
  | .var _ => by simp [exprDepth, encodeWExpr]
  | .constWord _ => by simp [exprDepth, encodeWExpr]; omega
  | .consBit b e => by
      have ih := exprDepth_le_encodeWExpr_length e
      cases b <;> simp [exprDepth, encodeWExpr] <;> omega
  | .tailWord e => by
      have ih := exprDepth_le_encodeWExpr_length e
      simp [exprDepth, encodeWExpr]; omega
  | .headWord e => by
      have ih := exprDepth_le_encodeWExpr_length e
      simp [exprDepth, encodeWExpr]; omega
  | .eqWord e₁ e₂ => by
      have h1 := exprDepth_le_encodeWExpr_length e₁
      have h2 := exprDepth_le_encodeWExpr_length e₂
      simp [exprDepth, encodeWExpr]; omega
  | .ite c t e => by
      have h1 := exprDepth_le_encodeWExpr_length c
      have h2 := exprDepth_le_encodeWExpr_length t
      have h3 := exprDepth_le_encodeWExpr_length e
      simp [exprDepth, encodeWExpr]; omega
  | .letIn e₁ e₂ => by
      have h1 := exprDepth_le_encodeWExpr_length e₁
      have h2 := exprDepth_le_encodeWExpr_length e₂
      simp [exprDepth, encodeWExpr]; omega
  | .query e => by
      have ih := exprDepth_le_encodeWExpr_length e
      simp [exprDepth, encodeWExpr]; omega
  | .call e₁ e₂ => by
      have h1 := exprDepth_le_encodeWExpr_length e₁
      have h2 := exprDepth_le_encodeWExpr_length e₂
      simp [exprDepth, encodeWExpr]; omega
  | .iter cnt i1 i2 s1 s2 => by
      have h1 := exprDepth_le_encodeWExpr_length cnt
      have h2 := exprDepth_le_encodeWExpr_length i1
      have h3 := exprDepth_le_encodeWExpr_length i2
      have h4 := exprDepth_le_encodeWExpr_length s1
      have h5 := exprDepth_le_encodeWExpr_length s2
      simp [exprDepth, encodeWExpr]; omega
  | .sim c i b => by
      have h1 := exprDepth_le_encodeWExpr_length c
      have h2 := exprDepth_le_encodeWExpr_length i
      have h3 := exprDepth_le_encodeWExpr_length b
      simp [exprDepth, encodeWExpr]; omega

/-- Prefix-free round-trip law for `decodeWExprAux`. -/
theorem decodeWExprAux_encodeWExpr : ∀ (e : OracleWExpr) (fuel : Nat) (rest : Word),
    exprDepth e ≤ fuel → decodeWExprAux fuel (encodeWExpr e ++ rest) = some (e, rest)
  | e, 0, _, hf => by cases e <;> simp [exprDepth] at hf
  | .var i, fuel + 1, rest, _ => by simp [encodeWExpr, decodeWExprAux, List.append_assoc]
  | .constWord w, fuel + 1, rest, _ => by simp [encodeWExpr, decodeWExprAux, List.append_assoc]
  | .consBit b e, fuel + 1, rest, hf => by
      have h1 : exprDepth e ≤ fuel := by simp [exprDepth] at hf; omega
      cases b <;> simp [encodeWExpr, decodeWExprAux, List.append_assoc,
        decodeWExprAux_encodeWExpr e fuel rest h1]
  | .tailWord e, fuel + 1, rest, hf => by
      have h1 : exprDepth e ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc, decodeWExprAux_encodeWExpr e fuel rest h1]
  | .headWord e, fuel + 1, rest, hf => by
      have h1 : exprDepth e ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc, decodeWExprAux_encodeWExpr e fuel rest h1]
  | .eqWord e₁ e₂, fuel + 1, rest, hf => by
      have h1 : exprDepth e₁ ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth e₂ ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc,
        decodeWExprAux_encodeWExpr e₁ fuel _ h1, decodeWExprAux_encodeWExpr e₂ fuel rest h2]
  | .ite c t e, fuel + 1, rest, hf => by
      have h1 : exprDepth c ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth t ≤ fuel := by simp [exprDepth] at hf; omega
      have h3 : exprDepth e ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc, decodeWExprAux_encodeWExpr c fuel _ h1,
        decodeWExprAux_encodeWExpr t fuel _ h2, decodeWExprAux_encodeWExpr e fuel rest h3]
  | .letIn e₁ e₂, fuel + 1, rest, hf => by
      have h1 : exprDepth e₁ ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth e₂ ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc,
        decodeWExprAux_encodeWExpr e₁ fuel _ h1, decodeWExprAux_encodeWExpr e₂ fuel rest h2]
  | .query e, fuel + 1, rest, hf => by
      have h1 : exprDepth e ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc, decodeWExprAux_encodeWExpr e fuel rest h1]
  | .call eArg body, fuel + 1, rest, hf => by
      have h1 : exprDepth eArg ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth body ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc,
        decodeWExprAux_encodeWExpr eArg fuel _ h1, decodeWExprAux_encodeWExpr body fuel rest h2]
  | .iter cnt i1 i2 s1 s2, fuel + 1, rest, hf => by
      have h1 : exprDepth cnt ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth i1 ≤ fuel := by simp [exprDepth] at hf; omega
      have h3 : exprDepth i2 ≤ fuel := by simp [exprDepth] at hf; omega
      have h4 : exprDepth s1 ≤ fuel := by simp [exprDepth] at hf; omega
      have h5 : exprDepth s2 ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc,
        decodeWExprAux_encodeWExpr cnt fuel _ h1, decodeWExprAux_encodeWExpr i1 fuel _ h2,
        decodeWExprAux_encodeWExpr i2 fuel _ h3, decodeWExprAux_encodeWExpr s1 fuel _ h4,
        decodeWExprAux_encodeWExpr s2 fuel rest h5]
  | .sim c i b, fuel + 1, rest, hf => by
      have h1 : exprDepth c ≤ fuel := by simp [exprDepth] at hf; omega
      have h2 : exprDepth i ≤ fuel := by simp [exprDepth] at hf; omega
      have h3 : exprDepth b ≤ fuel := by simp [exprDepth] at hf; omega
      simp [encodeWExpr, decodeWExprAux, List.append_assoc, decodeWExprAux_encodeWExpr c fuel _ h1,
        decodeWExprAux_encodeWExpr i fuel _ h2, decodeWExprAux_encodeWExpr b fuel rest h3]

/-- Exact round-trip law: `decodeWExpr (encodeWExpr e) = some e`. -/
@[simp] theorem decodeWExpr_encodeWExpr (e : OracleWExpr) :
    decodeWExpr (encodeWExpr e) = some e := by
  unfold decodeWExpr
  have hlen := exprDepth_le_encodeWExpr_length e
  have h := decodeWExprAux_encodeWExpr e ((encodeWExpr e).length + 1) [] (by omega)
  simp only [List.append_nil] at h
  rw [h]

/-- `encodeWExpr` is injective. -/
theorem encodeWExpr_injective : Function.Injective encodeWExpr := fun _ _ h => by
  have h' := congrArg decodeWExpr h
  simpa using h'

/-- Any word successfully parsed by `decodeWExprAux` satisfies suffix length monotonicity and
`maxConstLen e ≤ xs.length + 1`. -/
theorem decodeWExprAux_bounds : ∀ (fuel : Nat) {xs rest : Word} {e : OracleWExpr},
    decodeWExprAux fuel xs = some (e, rest) →
    rest.length ≤ xs.length ∧ maxConstLen e ≤ xs.length + 1
  | 0, _, _, _, h => by simp [decodeWExprAux] at h
  | fuel + 1, xs, rest, e, h => by
      unfold decodeWExprAux at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨tag, r0⟩, htag, hbody⟩
      have hr0_len : r0.length ≤ xs.length := by
        have hx := parseUnaryWord_sound htag
        rw [hx]; simp
      match tag with
      | 0 =>
          rcases Option.map_eq_some_iff.mp hbody with ⟨⟨i, r1⟩, hi, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨le_trans (by rw [parseUnaryWord_sound hi]; simp) hr0_len, by simp [maxConstLen]⟩
      | 1 =>
          rcases Option.bind_eq_some_iff.mp hbody with ⟨⟨len, r1⟩, hlen, hif⟩
          dsimp only at hif; split_ifs at hif with hle
          rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, rfl⟩
          have hr1 : r1.length ≤ r0.length := by rw [parseUnaryWord_sound hlen]; simp
          refine ⟨le_trans (by simp) (le_trans hr1 hr0_len), ?_⟩
          simp only [maxConstLen, List.length_take]; omega
      | 2 | 3 | 4 | 5 | 9 =>
          rcases Option.map_eq_some_iff.mp hbody with ⟨⟨e1, r1⟩, h1, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          obtain ⟨h1l, h1c⟩ := decodeWExprAux_bounds fuel h1
          exact ⟨le_trans h1l hr0_len, by simp [maxConstLen]; omega⟩
      | 6 | 8 | 10 =>
          rcases Option.bind_eq_some_iff.mp hbody with ⟨⟨e1, r1⟩, h1, h2'⟩
          rcases Option.map_eq_some_iff.mp h2' with ⟨⟨e2, r2⟩, h2, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          obtain ⟨h1l, h1c⟩ := decodeWExprAux_bounds fuel h1
          obtain ⟨h2l, h2c⟩ := decodeWExprAux_bounds fuel h2
          exact ⟨le_trans h2l (le_trans h1l hr0_len), by simp [maxConstLen]; omega⟩
      | 7 | 12 =>
          rcases Option.bind_eq_some_iff.mp hbody with ⟨⟨e1, r1⟩, h1, h2'⟩
          rcases Option.bind_eq_some_iff.mp h2' with ⟨⟨e2, r2⟩, h2, h3'⟩
          rcases Option.map_eq_some_iff.mp h3' with ⟨⟨e3, r3⟩, h3, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          obtain ⟨h1l, h1c⟩ := decodeWExprAux_bounds fuel h1
          obtain ⟨h2l, h2c⟩ := decodeWExprAux_bounds fuel h2
          obtain ⟨h3l, h3c⟩ := decodeWExprAux_bounds fuel h3
          exact ⟨le_trans h3l (le_trans h2l (le_trans h1l hr0_len)), by simp [maxConstLen]; omega⟩
      | 11 =>
          rcases Option.bind_eq_some_iff.mp hbody with ⟨⟨e1, r1⟩, h1, h2'⟩
          rcases Option.bind_eq_some_iff.mp h2' with ⟨⟨e2, r2⟩, h2, h3'⟩
          rcases Option.bind_eq_some_iff.mp h3' with ⟨⟨e3, r3⟩, h3, h4'⟩
          rcases Option.bind_eq_some_iff.mp h4' with ⟨⟨e4, r4⟩, h4, h5'⟩
          rcases Option.map_eq_some_iff.mp h5' with ⟨⟨e5, r5⟩, h5, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          obtain ⟨h1l, h1c⟩ := decodeWExprAux_bounds fuel h1
          obtain ⟨h2l, h2c⟩ := decodeWExprAux_bounds fuel h2
          obtain ⟨h3l, h3c⟩ := decodeWExprAux_bounds fuel h3
          obtain ⟨h4l, h4c⟩ := decodeWExprAux_bounds fuel h4
          obtain ⟨h5l, h5c⟩ := decodeWExprAux_bounds fuel h5
          exact ⟨le_trans h5l (le_trans h4l (le_trans h3l (le_trans h2l (le_trans h1l hr0_len)))),
            by simp [maxConstLen]; omega⟩
      | tag + 13 => simp at hbody

/-- Every program decoded from word `xs` has `maxConstLen e ≤ xs.length + 1`. -/
theorem maxConstLen_of_decodeWExpr {xs : Word} {e : OracleWExpr}
    (h : decodeWExpr xs = some e) : maxConstLen e ≤ xs.length + 1 := by
  unfold decodeWExpr at h
  cases hd : decodeWExprAux (xs.length + 1) xs with
  | none => simp [hd] at h
  | some p =>
      rcases p with ⟨e', rest⟩
      cases rest with
      | nil =>
          simp [hd] at h
          subst h
          exact (decodeWExprAux_bounds (xs.length + 1) hd).2
      | cons _ _ => simp [hd] at h

/-- Execution result of a clocked `OracleWExpr` evaluation. -/
structure EvalRes where
  -- Output word value.
  val : Word
  -- Remaining unused fuel.
  remFuel : Nat
  -- `true` iff evaluation completed without exhausting the step clock.
  ok : Bool
  -- Chronological list of adaptive oracle queries issued during evaluation.
  queries : List Word
  deriving DecidableEq, Repr

mutual
/-- Step-clocked operational semantics for `OracleWExpr` with oracle `A`. -/
def evalWExpr (A : Oracle) : (fuel : Nat) → OracleWExpr → List Word → EvalRes
  | 0, _, _ => ⟨[], 0, false, []⟩
  | fuel + 1, .var i, env => ⟨env.getD i [], fuel, true, []⟩
  | fuel + 1, .constWord w, _ => ⟨w, fuel, true, []⟩
  | fuel + 1, .consBit b e, env =>
      let r := evalWExpr A fuel e env
      ⟨b :: r.val, r.remFuel, r.ok, r.queries⟩
  | fuel + 1, .tailWord e, env =>
      let r := evalWExpr A fuel e env
      ⟨r.val.tail, r.remFuel, r.ok, r.queries⟩
  | fuel + 1, .headWord e, env =>
      let r := evalWExpr A fuel e env
      ⟨match r.val with | [] => [] | b :: _ => [b], r.remFuel, r.ok, r.queries⟩
  | fuel + 1, .eqWord e₁ e₂, env =>
      let r₁ := evalWExpr A fuel e₁ env
      let r₂ := evalWExpr A (min r₁.remFuel fuel) e₂ env
      ⟨if r₁.val == r₂.val then [true] else [], r₂.remFuel, r₁.ok && r₂.ok,
        r₁.queries ++ r₂.queries⟩
  | fuel + 1, .ite c t e, env =>
      let rc := evalWExpr A fuel c env
      let rb := if rc.val.isEmpty then evalWExpr A (min rc.remFuel fuel) e env
                else evalWExpr A (min rc.remFuel fuel) t env
      ⟨rb.val, rb.remFuel, rc.ok && rb.ok, rc.queries ++ rb.queries⟩
  | fuel + 1, .letIn e₁ e₂, env =>
      let r₁ := evalWExpr A fuel e₁ env
      let r₂ := evalWExpr A (min r₁.remFuel fuel) e₂ (r₁.val :: env)
      ⟨r₂.val, r₂.remFuel, r₁.ok && r₂.ok, r₁.queries ++ r₂.queries⟩
  | fuel + 1, .query e, env =>
      let r := evalWExpr A fuel e env
      ⟨[evalOracleWord A r.val], r.remFuel, r.ok, r.queries ++ [r.val]⟩
  | fuel + 1, .call eArg body, env =>
      let rArg := evalWExpr A fuel eArg env
      let rBody := evalWExpr A (min rArg.remFuel fuel) body [rArg.val]
      ⟨rBody.val, rBody.remFuel, rArg.ok && rBody.ok, rArg.queries ++ rBody.queries⟩
  | fuel + 1, .iter cnt init1 init2 step1 step2, env =>
      let rC := evalWExpr A fuel cnt env
      let r1 := evalWExpr A (min rC.remFuel fuel) init1 env
      let r2 := evalWExpr A (min r1.remFuel fuel) init2 env
      let rL := evalLoop A (min r2.remFuel fuel) rC.val.length step1 step2 r1.val r2.val env
      ⟨rL.val, rL.remFuel, rC.ok && r1.ok && r2.ok && rL.ok,
        rC.queries ++ r1.queries ++ r2.queries ++ rL.queries⟩
  | fuel + 1, .sim eCode eInp eBud, env =>
      let rCode := evalWExpr A fuel eCode env
      let rInp := evalWExpr A (min rCode.remFuel fuel) eInp env
      let rBud := evalWExpr A (min rInp.remFuel fuel) eBud env
      let rem := min rBud.remFuel fuel
      match decodeWExpr rCode.val with
      | none =>
          ⟨[], rem, rCode.ok && rInp.ok && rBud.ok,
            rCode.queries ++ rInp.queries ++ rBud.queries⟩
      | some prog =>
          let req := rBud.val.length
          let subFuel := min req rem
          let rSub := evalWExpr A subFuel prog [rInp.val]
          let okSub := decide (req ≤ rem) && rSub.ok
          ⟨rSub.val, rem - (subFuel - rSub.remFuel),
            rCode.ok && rInp.ok && rBud.ok && okSub,
            rCode.queries ++ rInp.queries ++ rBud.queries ++ rSub.queries⟩
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Bounded two-accumulator loop evaluator paired with `evalWExpr`. -/
def evalLoop (A : Oracle) :
    (fuel : Nat) → Nat → OracleWExpr → OracleWExpr → Word → Word → List Word → EvalRes
  | 0, _, _, _, acc1, _, _ => ⟨acc1, 0, false, []⟩
  | fuel + 1, 0, _, _, acc1, _, _ => ⟨acc1, fuel, true, []⟩
  | fuel + 1, n + 1, step1, step2, acc1, acc2, env =>
      let env' := acc1 :: acc2 :: env
      let r1 := evalWExpr A fuel step1 env'
      let r2 := evalWExpr A (min r1.remFuel fuel) step2 env'
      let rN := evalLoop A (min r2.remFuel fuel) n step1 step2 r1.val r2.val env
      ⟨rN.val, rN.remFuel, r1.ok && r2.ok && rN.ok, r1.queries ++ r2.queries ++ rN.queries⟩
termination_by fuel => fuel
decreasing_by all_goals omega
end

/-- Remaining fuel never exceeds initial fuel (and strictly decreases whenever `fuel > 0`). -/
theorem evalWExpr_remFuel_le (A : Oracle) :
    ∀ fuel : Nat,
      (∀ (e : OracleWExpr) (env : List Word),
        (evalWExpr A fuel e env).remFuel ≤ fuel ∧
        (0 < fuel → (evalWExpr A fuel e env).remFuel < fuel)) ∧
      (∀ (n : Nat) (s1 s2 : OracleWExpr) (a1 a2 : Word) (env : List Word),
        (evalLoop A fuel n s1 s2 a1 a2 env).remFuel ≤ fuel ∧
        (0 < fuel → (evalLoop A fuel n s1 s2 a1 a2 env).remFuel < fuel)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero =>
          constructor <;> intros <;> simp [evalWExpr, evalLoop]
      | succ fuel =>
          have ihE : ∀ m ≤ fuel, ∀ e env, (evalWExpr A m e env).remFuel ≤ m :=
            fun m hm e env => ((ih m (Nat.lt_succ_of_le hm)).1 e env).1
          have ihL : ∀ m ≤ fuel, ∀ n s1 s2 a1 a2 env,
              (evalLoop A m n s1 s2 a1 a2 env).remFuel ≤ m :=
            fun m hm n s1 s2 a1 a2 env => ((ih m (Nat.lt_succ_of_le hm)).2 n s1 s2 a1 a2 env).1
          constructor
          · intro e env
            cases e with
            | var i => simp [evalWExpr]
            | constWord w => simp [evalWExpr]
            | consBit b e =>
                have h := ihE fuel (le_refl _) e env
                simp [evalWExpr]; omega
            | tailWord e =>
                have h := ihE fuel (le_refl _) e env
                simp [evalWExpr]; omega
            | headWord e =>
                have h := ihE fuel (le_refl _) e env
                simp [evalWExpr]; omega
            | eqWord e₁ e₂ =>
                have h2 := ihE (min (evalWExpr A fuel e₁ env).remFuel fuel)
                  (Nat.min_le_right _ _) e₂ env
                simp only [evalWExpr]; omega
            | ite c t e =>
                simp only [evalWExpr]
                split_ifs
                · have h := ihE (min (evalWExpr A fuel c env).remFuel fuel)
                    (Nat.min_le_right _ _) e env; omega
                · have h := ihE (min (evalWExpr A fuel c env).remFuel fuel)
                    (Nat.min_le_right _ _) t env; omega
            | letIn e₁ e₂ =>
                have h2 := ihE (min (evalWExpr A fuel e₁ env).remFuel fuel)
                  (Nat.min_le_right _ _) e₂ ((evalWExpr A fuel e₁ env).val :: env)
                simp only [evalWExpr]; omega
            | query e =>
                have h := ihE fuel (le_refl _) e env
                simp [evalWExpr]; omega
            | call eArg body =>
                have h2 := ihE (min (evalWExpr A fuel eArg env).remFuel fuel)
                  (Nat.min_le_right _ _) body [(evalWExpr A fuel eArg env).val]
                simp only [evalWExpr]; omega
            | iter cnt i1 i2 s1 s2 =>
                have hL := ihL
                  (min (evalWExpr A (min (evalWExpr A (min (evalWExpr A fuel cnt env).remFuel fuel)
                    i1 env).remFuel fuel) i2 env).remFuel fuel)
                  (Nat.min_le_right _ _)
                  (evalWExpr A fuel cnt env).val.length s1 s2
                  (evalWExpr A (min (evalWExpr A fuel cnt env).remFuel fuel) i1 env).val
                  (evalWExpr A (min (evalWExpr A (min (evalWExpr A fuel cnt env).remFuel fuel)
                    i1 env).remFuel fuel) i2 env).val env
                simp only [evalWExpr]; omega
            | sim eCode eInp eBud =>
                simp only [evalWExpr]
                cases hd : decodeWExpr (evalWExpr A fuel eCode env).val with
                | none => simp only []; omega
                | some prog => simp only []; omega
          · intro n s1 s2 a1 a2 env
            cases n with
            | zero => simp [evalLoop]
            | succ n =>
                have hN := ihL
                  (min (evalWExpr A (min (evalWExpr A fuel s1 (a1 :: a2 :: env)).remFuel fuel)
                    s2 (a1 :: a2 :: env)).remFuel fuel)
                  (Nat.min_le_right _ _) n s1 s2
                  (evalWExpr A fuel s1 (a1 :: a2 :: env)).val
                  (evalWExpr A (min (evalWExpr A fuel s1 (a1 :: a2 :: env)).remFuel fuel)
                    s2 (a1 :: a2 :: env)).val env
                simp only [evalLoop]; omega

/-- Simplification helper: `min (evalWExpr A fuel e env).remFuel fuel = (evalWExpr A fuel e env).remFuel`. -/
@[simp] theorem min_evalWExpr_remFuel (A : Oracle) (fuel : Nat) (e : OracleWExpr) (env : List Word) :
    min (evalWExpr A fuel e env).remFuel fuel = (evalWExpr A fuel e env).remFuel :=
  Nat.min_eq_left ((evalWExpr_remFuel_le A fuel).1 e env).1

/-- Two-step nested `min` simplification for sequential `evalWExpr` calls. -/
@[simp] theorem min_evalWExpr_remFuel₂ (A : Oracle) (fuel : Nat) (e₁ e₂ : OracleWExpr)
    (env₁ env₂ : List Word) :
    min (evalWExpr A (evalWExpr A fuel e₁ env₁).remFuel e₂ env₂).remFuel fuel =
      (evalWExpr A (evalWExpr A fuel e₁ env₁).remFuel e₂ env₂).remFuel :=
  Nat.min_eq_left (le_trans ((evalWExpr_remFuel_le A _).1 e₂ env₂).1
    ((evalWExpr_remFuel_le A fuel).1 e₁ env₁).1)

/-- Three-step nested `min` simplification for sequential `evalWExpr` calls. -/
@[simp] theorem min_evalWExpr_remFuel₃ (A : Oracle) (fuel : Nat) (e₁ e₂ e₃ : OracleWExpr)
    (env₁ env₂ env₃ : List Word) :
    min (evalWExpr A (evalWExpr A (evalWExpr A fuel e₁ env₁).remFuel e₂ env₂).remFuel e₃ env₃).remFuel
      fuel =
      (evalWExpr A (evalWExpr A (evalWExpr A fuel e₁ env₁).remFuel e₂ env₂).remFuel e₃ env₃).remFuel :=
  Nat.min_eq_left (le_trans ((evalWExpr_remFuel_le A _).1 e₃ env₃).1
    (le_trans ((evalWExpr_remFuel_le A _).1 e₂ env₂).1
      ((evalWExpr_remFuel_le A fuel).1 e₁ env₁).1))

/-- Fuel monotonicity: if `evalWExpr` / `evalLoop` completes with `ok = true` within `fuel`, then
adding any extra fuel `Δ` yields the exact same value, `ok = true`, exact same query trace, and
`remFuel + Δ`. -/
theorem evalWExpr_fuel_mono (A : Oracle) :
    ∀ fuel : Nat,
      (∀ (e : OracleWExpr) (env : List Word) (Δ : Nat),
        (evalWExpr A fuel e env).ok = true →
        evalWExpr A (fuel + Δ) e env =
          ⟨(evalWExpr A fuel e env).val, (evalWExpr A fuel e env).remFuel + Δ,
            true, (evalWExpr A fuel e env).queries⟩) ∧
      (∀ (n : Nat) (s1 s2 : OracleWExpr) (a1 a2 : Word) (env : List Word) (Δ : Nat),
        (evalLoop A fuel n s1 s2 a1 a2 env).ok = true →
        evalLoop A (fuel + Δ) n s1 s2 a1 a2 env =
          ⟨(evalLoop A fuel n s1 s2 a1 a2 env).val,
            (evalLoop A fuel n s1 s2 a1 a2 env).remFuel + Δ,
            true, (evalLoop A fuel n s1 s2 a1 a2 env).queries⟩) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero =>
          constructor <;> intros <;> simp [evalWExpr, evalLoop] at *
      | succ fuel =>
          have ihE : ∀ m ≤ fuel, ∀ e env Δ, (evalWExpr A m e env).ok = true →
              evalWExpr A (m + Δ) e env =
                ⟨(evalWExpr A m e env).val, (evalWExpr A m e env).remFuel + Δ,
                  true, (evalWExpr A m e env).queries⟩ :=
            fun m hm => (ih m (Nat.lt_succ_of_le hm)).1
          have ihL : ∀ m ≤ fuel, ∀ n s1 s2 a1 a2 env Δ,
              (evalLoop A m n s1 s2 a1 a2 env).ok = true →
              evalLoop A (m + Δ) n s1 s2 a1 a2 env =
                ⟨(evalLoop A m n s1 s2 a1 a2 env).val,
                  (evalLoop A m n s1 s2 a1 a2 env).remFuel + Δ,
                  true, (evalLoop A m n s1 s2 a1 a2 env).queries⟩ :=
            fun m hm => (ih m (Nat.lt_succ_of_le hm)).2
          have hremE : ∀ m e env, (evalWExpr A m e env).remFuel ≤ m :=
            fun m e env => ((evalWExpr_remFuel_le A m).1 e env).1
          constructor
          · intro e env Δ hok
            rw [Nat.succ_add]
            cases e with
            | var i => simp [evalWExpr]
            | constWord w => simp [evalWExpr]
            | consBit b e =>
                simp only [evalWExpr] at hok ⊢
                rw [ihE fuel (le_refl _) e env Δ hok]
            | tailWord e =>
                simp only [evalWExpr] at hok ⊢
                rw [ihE fuel (le_refl _) e env Δ hok]
            | headWord e =>
                simp only [evalWExpr] at hok ⊢
                rw [ihE fuel (le_refl _) e env Δ hok]
            | eqWord e₁ e₂ =>
                simp only [evalWExpr, min_evalWExpr_remFuel, Bool.and_eq_true] at hok ⊢
                have h1 := ihE fuel (le_refl _) e₁ env Δ hok.1
                have hrem1 := hremE fuel e₁ env
                have h2 := ihE _ hrem1 e₂ env Δ hok.2
                simp [h1, h2]
            | ite c t e =>
                simp only [evalWExpr, min_evalWExpr_remFuel, Bool.and_eq_true] at hok ⊢
                have hc := ihE fuel (le_refl _) c env Δ hok.1
                have hremC := hremE fuel c env
                rw [hc]
                split_ifs at hok ⊢
                · rw [ihE _ hremC e env Δ hok.2]; simp
                · rw [ihE _ hremC t env Δ hok.2]; simp
            | letIn e₁ e₂ =>
                simp only [evalWExpr, min_evalWExpr_remFuel, Bool.and_eq_true] at hok ⊢
                have h1 := ihE fuel (le_refl _) e₁ env Δ hok.1
                have hrem1 := hremE fuel e₁ env
                have h2 := ihE _ hrem1 e₂ _ Δ hok.2
                simp [h1, h2]
            | query e =>
                simp only [evalWExpr] at hok ⊢
                rw [ihE fuel (le_refl _) e env Δ hok]
            | call eArg body =>
                simp only [evalWExpr, min_evalWExpr_remFuel, Bool.and_eq_true] at hok ⊢
                have h1 := ihE fuel (le_refl _) eArg env Δ hok.1
                have hrem1 := hremE fuel eArg env
                have h2 := ihE _ hrem1 body _ Δ hok.2
                simp [h1, h2]
            | iter cnt i1 i2 s1 s2 =>
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃, Bool.and_eq_true] at hok ⊢
                rcases hok with ⟨⟨⟨hC, h1⟩, h2⟩, hL⟩
                have hrC := hremE fuel cnt env
                have hr1 := le_trans (hremE _ i1 env) hrC
                have hr2 := le_trans (hremE _ i2 env) hr1
                have eC := ihE fuel (le_refl _) cnt env Δ hC
                have e1 := ihE _ hrC i1 env Δ h1
                have e2 := ihE _ hr1 i2 env Δ h2
                have eL := ihL _ hr2 _ s1 s2 _ _ env Δ hL
                simp only [eC, e1, e2, eL, Bool.and_self]
            | sim eCode eInp eBud =>
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃] at hok ⊢
                cases hd : decodeWExpr (evalWExpr A fuel eCode env).val with
                | none =>
                    simp only [hd, Bool.and_eq_true] at hok
                    have hrC := hremE fuel eCode env
                    have hrI := le_trans (hremE _ eInp env) hrC
                    have hrB := le_trans (hremE _ eBud env) hrI
                    have eC := ihE fuel (le_refl _) eCode env Δ hok.1.1
                    have eI := ihE _ hrC eInp env Δ hok.1.2
                    have eB := ihE _ hrI eBud env Δ hok.2
                    simp only [eC, eI, eB, hd, Bool.and_self]
                | some prog =>
                    simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hok
                    rcases hok with ⟨⟨⟨hC, hI⟩, hB⟩, ⟨hreq, hSub⟩⟩
                    have hrC := hremE fuel eCode env
                    have hrI := le_trans (hremE _ eInp env) hrC
                    have hrB := le_trans (hremE _ eBud env) hrI
                    have eC := ihE fuel (le_refl _) eCode env Δ hC
                    have eI := ihE _ hrC eInp env Δ hI
                    have eB := ihE _ hrI eBud env Δ hB
                    simp only [eC, eI, eB, hd]
                    set fB := (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).remFuel
                    have hmin1 : min (evalWExpr A fB eBud env).val.length
                        (evalWExpr A fB eBud env).remFuel =
                        (evalWExpr A fB eBud env).val.length := Nat.min_eq_left hreq
                    have hmin2 : min (evalWExpr A fB eBud env).val.length
                        ((evalWExpr A fB eBud env).remFuel + Δ) =
                        (evalWExpr A fB eBud env).val.length := Nat.min_eq_left (by omega)
                    rw [hmin1] at hSub
                    have hsubRem : (evalWExpr A (evalWExpr A fB eBud env).val.length prog
                        [(evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).val]).remFuel ≤
                        (evalWExpr A fB eBud env).val.length := hremE _ prog _
                    have hreq2 : (evalWExpr A fB eBud env).val.length ≤
                        (evalWExpr A fB eBud env).remFuel + Δ := by omega
                    simp only [hmin1, hmin2, hSub, hreq2, decide_true, Bool.and_self]
                    congr 1
                    omega
          · intro n s1 s2 a1 a2 env Δ hok
            rw [Nat.succ_add]
            cases n with
            | zero => simp [evalLoop]
            | succ n =>
                simp only [evalLoop, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  Bool.and_eq_true] at hok ⊢
                rcases hok with ⟨⟨h1, h2⟩, hN⟩
                have hr1 := hremE fuel s1 (a1 :: a2 :: env)
                have hr2 := le_trans (hremE _ s2 (a1 :: a2 :: env)) hr1
                have e1 := ihE fuel (le_refl _) s1 (a1 :: a2 :: env) Δ h1
                have e2 := ihE _ hr1 s2 (a1 :: a2 :: env) Δ h2
                have eN := ihL _ hr2 n s1 s2 _ _ env Δ hN
                simp only [e1, e2, eN, Bool.and_self]

/-- Query-count bound: `evalWExpr` and `evalLoop` issue at most `fuel - remFuel` oracle queries. -/
theorem evalWExpr_queries_length_le (A : Oracle) :
    ∀ fuel : Nat,
      (∀ (e : OracleWExpr) (env : List Word),
        (evalWExpr A fuel e env).queries.length ≤ fuel - (evalWExpr A fuel e env).remFuel) ∧
      (∀ (n : Nat) (s1 s2 : OracleWExpr) (a1 a2 : Word) (env : List Word),
        (evalLoop A fuel n s1 s2 a1 a2 env).queries.length ≤
          fuel - (evalLoop A fuel n s1 s2 a1 a2 env).remFuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero => constructor <;> intros <;> simp [evalWExpr, evalLoop]
      | succ fuel =>
          have ihE := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).1
          have ihL := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).2
          have hremE := fun m e env => ((evalWExpr_remFuel_le A m).1 e env).1
          have hremL := fun m n s1 s2 a1 a2 env =>
            ((evalWExpr_remFuel_le A m).2 n s1 s2 a1 a2 env).1
          constructor
          · intro e env
            cases e with
            | var i => simp [evalWExpr]
            | constWord w => simp [evalWExpr]
            | consBit b e =>
                have h := ihE fuel (le_refl _) e env
                have hr := hremE fuel e env
                simp only [evalWExpr]; omega
            | tailWord e =>
                have h := ihE fuel (le_refl _) e env
                have hr := hremE fuel e env
                simp only [evalWExpr]; omega
            | headWord e =>
                have h := ihE fuel (le_refl _) e env
                have hr := hremE fuel e env
                simp only [evalWExpr]; omega
            | eqWord e₁ e₂ =>
                have hr1 := hremE fuel e₁ env
                have hr2 := hremE (evalWExpr A fuel e₁ env).remFuel e₂ env
                have h1 := ihE fuel (le_refl _) e₁ env
                have h2 := ihE _ hr1 e₂ env
                simp only [evalWExpr, min_evalWExpr_remFuel, List.length_append]; omega
            | ite c t e =>
                have hrC := hremE fuel c env
                have hC := ihE fuel (le_refl _) c env
                simp only [evalWExpr, min_evalWExpr_remFuel]
                split_ifs
                · have hrE := hremE (evalWExpr A fuel c env).remFuel e env
                  have hE := ihE _ hrC e env
                  simp only [List.length_append]; omega
                · have hrT := hremE (evalWExpr A fuel c env).remFuel t env
                  have hT := ihE _ hrC t env
                  simp only [List.length_append]; omega
            | letIn e₁ e₂ =>
                have hr1 := hremE fuel e₁ env
                have hr2 := hremE (evalWExpr A fuel e₁ env).remFuel e₂
                  ((evalWExpr A fuel e₁ env).val :: env)
                have h1 := ihE fuel (le_refl _) e₁ env
                have h2 := ihE _ hr1 e₂ ((evalWExpr A fuel e₁ env).val :: env)
                simp only [evalWExpr, min_evalWExpr_remFuel, List.length_append]; omega
            | query e =>
                have hr := hremE fuel e env
                have h := ihE fuel (le_refl _) e env
                simp only [evalWExpr, List.length_append, List.length_singleton]; omega
            | call eArg body =>
                have hr1 := hremE fuel eArg env
                have hr2 := hremE (evalWExpr A fuel eArg env).remFuel body
                  [(evalWExpr A fuel eArg env).val]
                have h1 := ihE fuel (le_refl _) eArg env
                have h2 := ihE _ hr1 body [(evalWExpr A fuel eArg env).val]
                simp only [evalWExpr, min_evalWExpr_remFuel, List.length_append]; omega
            | iter cnt i1 i2 s1 s2 =>
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃, List.length_append]
                have hrC := hremE fuel cnt env; have hC := ihE fuel (le_refl _) cnt env
                generalize evalWExpr A fuel cnt env = rC at hrC hC ⊢
                have hr1 := hremE rC.remFuel i1 env; have h1 := ihE rC.remFuel hrC i1 env
                generalize evalWExpr A rC.remFuel i1 env = r1 at hr1 h1 ⊢
                have hr2 := hremE r1.remFuel i2 env
                have h2 := ihE r1.remFuel (le_trans hr1 hrC) i2 env
                generalize evalWExpr A r1.remFuel i2 env = r2 at hr2 h2 ⊢
                have hrL := hremL r2.remFuel rC.val.length s1 s2 r1.val r2.val env
                have hL := ihL r2.remFuel (le_trans hr2 (le_trans hr1 hrC))
                  rC.val.length s1 s2 r1.val r2.val env
                omega
            | sim eCode eInp eBud =>
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃]
                have hrC := hremE fuel eCode env; have hC := ihE fuel (le_refl _) eCode env
                generalize evalWExpr A fuel eCode env = rCode at hrC hC ⊢
                have hrI := hremE rCode.remFuel eInp env
                have hI := ihE rCode.remFuel hrC eInp env
                generalize evalWExpr A rCode.remFuel eInp env = rInp at hrI hI ⊢
                have hrB := hremE rInp.remFuel eBud env
                have hB := ihE rInp.remFuel (le_trans hrI hrC) eBud env
                generalize evalWExpr A rInp.remFuel eBud env = rBud at hrB hB ⊢
                cases decodeWExpr rCode.val with
                | none => simp only [List.length_append]; omega
                | some prog =>
                    have hsubLe : min rBud.val.length rBud.remFuel ≤ fuel :=
                      le_trans (Nat.min_le_right _ _) (le_trans hrB (le_trans hrI hrC))
                    have hrS := hremE (min rBud.val.length rBud.remFuel) prog [rInp.val]
                    have hS := ihE (min rBud.val.length rBud.remFuel) hsubLe prog [rInp.val]
                    simp only [List.length_append]; omega
          · intro n s1 s2 a1 a2 env
            cases n with
            | zero => simp [evalLoop]
            | succ n =>
                simp only [evalLoop, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  List.length_append]
                have hr1 := hremE fuel s1 (a1 :: a2 :: env)
                have h1 := ihE fuel (le_refl _) s1 (a1 :: a2 :: env)
                generalize evalWExpr A fuel s1 (a1 :: a2 :: env) = r1 at hr1 h1 ⊢
                have hr2 := hremE r1.remFuel s2 (a1 :: a2 :: env)
                have h2 := ihE r1.remFuel hr1 s2 (a1 :: a2 :: env)
                generalize evalWExpr A r1.remFuel s2 (a1 :: a2 :: env) = r2 at hr2 h2 ⊢
                have hrN := hremL r2.remFuel n s1 s2 r1.val r2.val env
                have hN := ihL r2.remFuel (le_trans hr2 hr1) n s1 s2 r1.val r2.val env
                omega

/-- Word-length and query-length bounds for `evalWExpr` and `evalLoop`: for any upper bound `B`
covering `maxEnvLen env` and `maxConstLen e`, both output length and every query length are at
most `B + 2 * (fuel - remFuel)`. -/
theorem evalWExpr_word_lengths_le (A : Oracle) :
    ∀ fuel : Nat,
      (∀ (e : OracleWExpr) (env : List Word) (B : Nat),
        maxEnvLen env ≤ B → maxConstLen e ≤ B →
        let r := evalWExpr A fuel e env
        r.val.length ≤ B + 2 * (fuel - r.remFuel) ∧
        (∀ q ∈ r.queries, q.length ≤ B + 2 * (fuel - r.remFuel))) ∧
      (∀ (n : Nat) (s1 s2 : OracleWExpr) (a1 a2 : Word) (env : List Word) (B : Nat),
        a1.length ≤ B → a2.length ≤ B → maxEnvLen env ≤ B →
        maxConstLen s1 ≤ B → maxConstLen s2 ≤ B →
        let r := evalLoop A fuel n s1 s2 a1 a2 env
        r.val.length ≤ B + 2 * (fuel - r.remFuel) ∧
        (∀ q ∈ r.queries, q.length ≤ B + 2 * (fuel - r.remFuel))) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero =>
          constructor
          · intro e env B _ _; simp [evalWExpr]
          · intro n s1 s2 a1 a2 env B ha1 _ _ _ _; simp [evalLoop, ha1]
      | succ fuel =>
          have ihE := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).1
          have ihL := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).2
          have hremE := fun m e env => ((evalWExpr_remFuel_le A m).1 e env).1
          have hremL := fun m n s1 s2 a1 a2 env =>
            ((evalWExpr_remFuel_le A m).2 n s1 s2 a1 a2 env).1
          constructor
          · intro e env B hBe hBc
            cases e with
            | var i =>
                have h := getD_length_le_maxEnvLen env i
                simp only [evalWExpr, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
                omega
            | constWord w =>
                simp only [maxConstLen] at hBc
                simp only [evalWExpr, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
                omega
            | consBit b e =>
                have hr := hremE fuel e env
                obtain ⟨hv, hql⟩ := ihE fuel (le_refl _) e env B hBe hBc
                simp only [evalWExpr, List.length_cons]
                exact ⟨by omega, fun q hqm => by have := hql q hqm; omega⟩
            | tailWord e =>
                have hr := hremE fuel e env
                obtain ⟨hv, hql⟩ := ihE fuel (le_refl _) e env B hBe hBc
                simp only [evalWExpr, List.length_tail]
                exact ⟨by omega, fun q hqm => by have := hql q hqm; omega⟩
            | headWord e =>
                have hr := hremE fuel e env
                have h1 := one_le_maxConstLen e
                obtain ⟨hv, hql⟩ := ihE fuel (le_refl _) e env B hBe hBc
                simp only [evalWExpr]
                refine ⟨?_, fun q hqm => by have := hql q hqm; omega⟩
                cases (evalWExpr A fuel e env).val with
                | nil => simp
                | cons _ _ => simp; omega
            | eqWord e₁ e₂ =>
                have hBc1 : maxConstLen e₁ ≤ B := le_trans (le_max_left _ _) hBc
                have hBc2 : maxConstLen e₂ ≤ B := le_trans (le_max_right _ _) hBc
                have h1 := one_le_maxConstLen e₁
                have hr1 := hremE fuel e₁ env
                have hr2 := hremE (evalWExpr A fuel e₁ env).remFuel e₂ env
                obtain ⟨hv1, hql1⟩ := ihE fuel (le_refl _) e₁ env B hBe hBc1
                obtain ⟨hv2, hql2⟩ := ihE _ hr1 e₂ env B hBe hBc2
                simp only [evalWExpr, min_evalWExpr_remFuel, List.mem_append]
                refine ⟨by split_ifs <;> simp; omega, fun q hqm => ?_⟩
                rcases hqm with hqm | hqm
                · have := hql1 q hqm; omega
                · have := hql2 q hqm; omega
            | ite c t e =>
                have hBcC : maxConstLen c ≤ B := le_trans (le_max_left _ _) hBc
                have hBcT : maxConstLen t ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBc
                have hBcE : maxConstLen e ≤ B :=
                  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBc
                have hrC := hremE fuel c env
                obtain ⟨hvC, hqlC⟩ := ihE fuel (le_refl _) c env B hBe hBcC
                simp only [evalWExpr, min_evalWExpr_remFuel]
                split_ifs
                · have hrE := hremE (evalWExpr A fuel c env).remFuel e env
                  obtain ⟨hvE, hqlE⟩ := ihE _ hrC e env B hBe hBcE
                  simp only [List.mem_append]
                  refine ⟨by omega, fun q hqm => ?_⟩
                  rcases hqm with hqm | hqm
                  · have := hqlC q hqm; omega
                  · have := hqlE q hqm; omega
                · have hrT := hremE (evalWExpr A fuel c env).remFuel t env
                  obtain ⟨hvT, hqlT⟩ := ihE _ hrC t env B hBe hBcT
                  simp only [List.mem_append]
                  refine ⟨by omega, fun q hqm => ?_⟩
                  rcases hqm with hqm | hqm
                  · have := hqlC q hqm; omega
                  · have := hqlT q hqm; omega
            | letIn e₁ e₂ =>
                have hBc1 : maxConstLen e₁ ≤ B := le_trans (le_max_left _ _) hBc
                have hBc2 : maxConstLen e₂ ≤ B := le_trans (le_max_right _ _) hBc
                have hr1 := hremE fuel e₁ env
                obtain ⟨hv1, hql1⟩ := ihE fuel (le_refl _) e₁ env B hBe hBc1
                let B1 := B + 2 * (fuel - (evalWExpr A fuel e₁ env).remFuel)
                have hBe1 : maxEnvLen ((evalWExpr A fuel e₁ env).val :: env) ≤ B1 :=
                  max_le hv1 (le_trans hBe (Nat.le_add_right _ _))
                have hr2 := hremE (evalWExpr A fuel e₁ env).remFuel e₂
                  ((evalWExpr A fuel e₁ env).val :: env)
                obtain ⟨hv2, hql2⟩ := ihE _ hr1 e₂ ((evalWExpr A fuel e₁ env).val :: env)
                  B1 hBe1 (le_trans hBc2 (Nat.le_add_right _ _))
                simp only [evalWExpr, min_evalWExpr_remFuel, List.mem_append]
                refine ⟨by omega, fun q hqm => ?_⟩
                rcases hqm with hqm | hqm
                · have := hql1 q hqm; omega
                · have := hql2 q hqm; omega
            | query e =>
                have hr := hremE fuel e env
                have h1 := one_le_maxConstLen e
                obtain ⟨hv, hql⟩ := ihE fuel (le_refl _) e env B hBe hBc
                simp only [evalWExpr, List.length_singleton, List.mem_append, List.mem_singleton]
                refine ⟨by omega, fun q hqm => ?_⟩
                rcases hqm with hqm | rfl
                · have := hql q hqm; omega
                · omega
            | call eArg body =>
                have hBc1 : maxConstLen eArg ≤ B := le_trans (le_max_left _ _) hBc
                have hBc2 : maxConstLen body ≤ B := le_trans (le_max_right _ _) hBc
                have hr1 := hremE fuel eArg env
                obtain ⟨hv1, hql1⟩ := ihE fuel (le_refl _) eArg env B hBe hBc1
                let B1 := B + 2 * (fuel - (evalWExpr A fuel eArg env).remFuel)
                have hBe1 : maxEnvLen [(evalWExpr A fuel eArg env).val] ≤ B1 := by
                  simp [maxEnvLen, hv1, B1]
                have hr2 := hremE (evalWExpr A fuel eArg env).remFuel body
                  [(evalWExpr A fuel eArg env).val]
                obtain ⟨hv2, hql2⟩ := ihE _ hr1 body [(evalWExpr A fuel eArg env).val]
                  B1 hBe1 (le_trans hBc2 (Nat.le_add_right _ _))
                simp only [evalWExpr, min_evalWExpr_remFuel, List.mem_append]
                refine ⟨by omega, fun q hqm => ?_⟩
                rcases hqm with hqm | hqm
                · have := hql1 q hqm; omega
                · have := hql2 q hqm; omega
            | iter cnt i1 i2 s1 s2 =>
                have hBcC : maxConstLen cnt ≤ B := le_trans (le_max_left _ _) hBc
                have hBc1 : maxConstLen i1 ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBc
                have hBc2 : maxConstLen i2 ≤ B :=
                  le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                    (le_max_right _ _)) hBc
                have hBcs1 : maxConstLen s1 ≤ B :=
                  le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                    (le_max_right _ _)) (le_max_right _ _)) hBc
                have hBcs2 : maxConstLen s2 ≤ B :=
                  le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
                    (le_max_right _ _)) (le_max_right _ _)) hBc
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃, List.mem_append]
                have hrC := hremE fuel cnt env
                obtain ⟨hvC, hqlC⟩ := ihE fuel (le_refl _) cnt env B hBe hBcC
                generalize evalWExpr A fuel cnt env = rC at hrC hvC hqlC ⊢
                have hr1 := hremE rC.remFuel i1 env
                obtain ⟨hv1, hql1⟩ := ihE rC.remFuel hrC i1 env B hBe hBc1
                generalize evalWExpr A rC.remFuel i1 env = r1 at hr1 hv1 hql1 ⊢
                have hr2 := hremE r1.remFuel i2 env
                obtain ⟨hv2, hql2⟩ := ihE r1.remFuel (le_trans hr1 hrC) i2 env B hBe hBc2
                generalize evalWExpr A r1.remFuel i2 env = r2 at hr2 hv2 hql2 ⊢
                let B2 := B + 2 * (fuel - r2.remFuel)
                have hrL := hremL r2.remFuel rC.val.length s1 s2 r1.val r2.val env
                obtain ⟨hvL, hqlL⟩ := ihL r2.remFuel (le_trans hr2 (le_trans hr1 hrC))
                  rC.val.length s1 s2 r1.val r2.val env B2
                  (by omega) (by omega) (by omega) (by omega) (by omega)
                refine ⟨by omega, fun q hqm => ?_⟩
                rcases hqm with ((hqm | hqm) | hqm) | hqm
                · have := hqlC q hqm; omega
                · have := hql1 q hqm; omega
                · have := hql2 q hqm; omega
                · have := hqlL q hqm; omega
            | sim eCode eInp eBud =>
                have hBcC : maxConstLen eCode ≤ B := le_trans (le_max_left _ _) hBc
                have hBcI : maxConstLen eInp ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBc
                have hBcB : maxConstLen eBud ≤ B :=
                  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBc
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃]
                have hrC := hremE fuel eCode env
                obtain ⟨hvC, hqlC⟩ := ihE fuel (le_refl _) eCode env B hBe hBcC
                generalize evalWExpr A fuel eCode env = rCode at hrC hvC hqlC ⊢
                have hrI := hremE rCode.remFuel eInp env
                obtain ⟨hvI, hqlI⟩ := ihE rCode.remFuel hrC eInp env B hBe hBcI
                generalize evalWExpr A rCode.remFuel eInp env = rInp at hrI hvI hqlI ⊢
                have hrB := hremE rInp.remFuel eBud env
                obtain ⟨hvB, hqlB⟩ := ihE rInp.remFuel (le_trans hrI hrC) eBud env B hBe hBcB
                generalize evalWExpr A rInp.remFuel eBud env = rBud at hrB hvB hqlB ⊢
                cases hd : decodeWExpr rCode.val with
                | none =>
                    simp only [List.length_nil, Nat.zero_le, List.mem_append, true_and]
                    intro q hqm
                    rcases hqm with (hqm | hqm) | hqm
                    · have := hqlC q hqm; omega
                    · have := hqlI q hqm; omega
                    · have := hqlB q hqm; omega
                | some prog =>
                    have hmc := maxConstLen_of_decodeWExpr hd
                    have hsubLe : min rBud.val.length rBud.remFuel ≤ fuel :=
                      le_trans (Nat.min_le_right _ _) (le_trans hrB (le_trans hrI hrC))
                    let BS := B + 2 * (fuel - rBud.remFuel) + 1
                    have hBeS : maxEnvLen [rInp.val] ≤ BS := by simp [maxEnvLen, BS]; omega
                    have hrS := hremE (min rBud.val.length rBud.remFuel) prog [rInp.val]
                    obtain ⟨hvS, hqlS⟩ := ihE (min rBud.val.length rBud.remFuel) hsubLe
                      prog [rInp.val] BS hBeS (by omega)
                    simp only [List.mem_append]
                    refine ⟨by omega, fun q hqm => ?_⟩
                    rcases hqm with ((hqm | hqm) | hqm) | hqm
                    · have := hqlC q hqm; omega
                    · have := hqlI q hqm; omega
                    · have := hqlB q hqm; omega
                    · have := hqlS q hqm; omega
          · intro n s1 s2 a1 a2 env B ha1 ha2 hBe hBs1 hBs2
            cases n with
            | zero =>
                simp only [evalLoop, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
                omega
            | succ n =>
                have hBe' : maxEnvLen (a1 :: a2 :: env) ≤ B :=
                  max_le ha1 (max_le ha2 hBe)
                simp only [evalLoop, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂, List.mem_append]
                have hr1 := hremE fuel s1 (a1 :: a2 :: env)
                obtain ⟨hv1, hql1⟩ := ihE fuel (le_refl _) s1 (a1 :: a2 :: env) B hBe' hBs1
                generalize evalWExpr A fuel s1 (a1 :: a2 :: env) = r1 at hr1 hv1 hql1 ⊢
                have hr2 := hremE r1.remFuel s2 (a1 :: a2 :: env)
                obtain ⟨hv2, hql2⟩ := ihE r1.remFuel hr1 s2 (a1 :: a2 :: env) B hBe' hBs2
                generalize evalWExpr A r1.remFuel s2 (a1 :: a2 :: env) = r2 at hr2 hv2 hql2 ⊢
                let B2 := B + 2 * (fuel - r2.remFuel)
                have hrN := hremL r2.remFuel n s1 s2 r1.val r2.val env
                obtain ⟨hvN, hqlN⟩ := ihL r2.remFuel (le_trans hr2 hr1) n s1 s2 r1.val r2.val env
                  B2 (by omega) (by omega) (by omega) (by omega) (by omega)
                refine ⟨by omega, fun q hqm => ?_⟩
                rcases hqm with (hqm | hqm) | hqm
                · have := hql1 q hqm; omega
                · have := hql2 q hqm; omega
                · have := hqlN q hqm; omega

/-- Combined resource bounds for `evalWExpr`: query count at most `fuel`, and output and every
queried word have length at most `max (maxEnvLen env) (maxConstLen e) + 2 * fuel`. -/
theorem evalWExpr_resource_bounds (A : Oracle) (fuel : Nat) (e : OracleWExpr) (env : List Word) :
    let r := evalWExpr A fuel e env
    let B := max (maxEnvLen env) (maxConstLen e)
    r.queries.length ≤ fuel ∧
    r.val.length ≤ B + 2 * fuel ∧
    (∀ q ∈ r.queries, q.length ≤ B + 2 * fuel) := by
  have hq := (evalWExpr_queries_length_le A fuel).1 e env
  obtain ⟨hv, hql⟩ := (evalWExpr_word_lengths_le A fuel).1 e env
    (max (maxEnvLen env) (maxConstLen e)) (le_max_left _ _) (le_max_right _ _)
  exact ⟨le_trans hq (Nat.sub_le _ _),
    le_trans hv (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _),
    fun q hqm => le_trans (hql q hqm)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)⟩

/-- Truncates a query list immediately after the first query `q` satisfying `P q = true`
(returning the entire list if no query satisfies `P`). -/
def prefixBeforeHit (P : Word → Bool) : List Word → List Word
  | [] => []
  | q :: qs => if P q then [q] else q :: prefixBeforeHit P qs

/-- If `l₁` contains no `P`-hit, then `prefixBeforeHit P (l₁ ++ l₂) = l₁ ++ prefixBeforeHit P l₂`. -/
theorem prefixBeforeHit_append_of_all_false (P : Word → Bool) :
    ∀ {l₁ : List Word} (l₂ : List Word),
      l₁.all (fun q => !P q) = true →
      prefixBeforeHit P (l₁ ++ l₂) = l₁ ++ prefixBeforeHit P l₂
  | [], _, _ => rfl
  | q :: qs, l₂, hall => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
      simp only [List.cons_append, prefixBeforeHit, hall.1, Bool.false_eq_true, ↓reduceIte]
      rw [prefixBeforeHit_append_of_all_false P l₂ hall.2]

/-- If `l₁` already contains a `P`-hit, then `prefixBeforeHit P (l₁ ++ l₂) = prefixBeforeHit P l₁`. -/
theorem prefixBeforeHit_append_of_hit (P : Word → Bool) :
    ∀ {l₁ : List Word} (l₂ : List Word),
      l₁.all (fun q => !P q) = false →
      prefixBeforeHit P (l₁ ++ l₂) = prefixBeforeHit P l₁
  | [], _, h => by simp at h
  | q :: qs, l₂, h => by
      by_cases hq : P q = true
      · simp [prefixBeforeHit, hq]
      · have hqf : P q = false := Bool.eq_false_iff.mpr hq
        simp only [List.all_cons, hqf, Bool.not_false, Bool.true_and] at h
        simp only [List.cons_append, prefixBeforeHit, hqf, Bool.false_eq_true, ↓reduceIte]
        rw [prefixBeforeHit_append_of_hit P l₂ h]

/-- If `prefixBeforeHit P l₁ = prefixBeforeHit P l₂`, then `l₁` and `l₂` agree on whether they
avoid `P`. -/
theorem all_not_eq_of_prefixBeforeHit_eq (P : Word → Bool) :
    ∀ {l₁ l₂ : List Word},
      prefixBeforeHit P l₁ = prefixBeforeHit P l₂ →
      l₁.all (fun q => !P q) = l₂.all (fun q => !P q)
  | [], [], _ => rfl
  | [], q :: qs, h => by
      simp only [prefixBeforeHit] at h
      split_ifs at h
  | q :: qs, [], h => by
      simp only [prefixBeforeHit] at h
      split_ifs at h
  | q₁ :: qs₁, q₂ :: qs₂, h => by
      simp only [prefixBeforeHit] at h
      by_cases h1 : P q₁ = true <;> by_cases h2 : P q₂ = true
      · simp [h1, h2]
      · have h2f : P q₂ = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        rw [h1] at h2f; cases h2f
      · have h1f : P q₁ = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        rw [h2] at h1f; cases h1f
      · have h1f : P q₁ = false := Bool.eq_false_iff.mpr h1
        have h2f : P q₂ = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
        simp only [List.all_cons, h1f, h2f, Bool.not_false, Bool.true_and]
        exact all_not_eq_of_prefixBeforeHit_eq P h.2

/-- Exact prefix-before-hit oracle congruence: if `A` and `B` agree on every query `q` with
`P q = false`, then `evalWExpr` and `evalLoop` produce the exact same `prefixBeforeHit P` query
prefix on `A` and `B`, and if the trace avoids `P` altogether then the entire `EvalRes` is
identical. -/
theorem evalWExpr_prefixBeforeHit_eq (P : Word → Bool) {A B : Oracle}
    (hAB : ∀ q : Word, P q = false → evalOracleWord A q = evalOracleWord B q) :
    ∀ fuel : Nat,
      (∀ (e : OracleWExpr) (env : List Word),
        prefixBeforeHit P (evalWExpr A fuel e env).queries =
          prefixBeforeHit P (evalWExpr B fuel e env).queries ∧
        ((evalWExpr A fuel e env).queries.all (fun q => !P q) = true →
          evalWExpr A fuel e env = evalWExpr B fuel e env)) ∧
      (∀ (n : Nat) (s1 s2 : OracleWExpr) (a1 a2 : Word) (env : List Word),
        prefixBeforeHit P (evalLoop A fuel n s1 s2 a1 a2 env).queries =
          prefixBeforeHit P (evalLoop B fuel n s1 s2 a1 a2 env).queries ∧
        ((evalLoop A fuel n s1 s2 a1 a2 env).queries.all (fun q => !P q) = true →
          evalLoop A fuel n s1 s2 a1 a2 env = evalLoop B fuel n s1 s2 a1 a2 env)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero => constructor <;> intros <;> simp [evalWExpr, evalLoop]
      | succ fuel =>
          have ihE := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).1
          have ihL := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).2
          have hremE := fun O m e env => ((evalWExpr_remFuel_le O m).1 e env).1
          have hseq : ∀ {q1A q2A q1B q2B : List Word},
              prefixBeforeHit P q1A = prefixBeforeHit P q1B →
              (q1A.all (fun q => !P q) = true →
                q1A = q1B ∧ prefixBeforeHit P q2A = prefixBeforeHit P q2B) →
              prefixBeforeHit P (q1A ++ q2A) = prefixBeforeHit P (q1B ++ q2B) := by
            intro q1A q2A q1B q2B h1 h2
            cases hA1 : q1A.all (fun q => !P q) with
            | false =>
                have hB1 : q1B.all (fun q => !P q) = false := by
                  rw [← all_not_eq_of_prefixBeforeHit_eq P h1, hA1]
                rw [prefixBeforeHit_append_of_hit P q2A hA1,
                    prefixBeforeHit_append_of_hit P q2B hB1, h1]
            | true =>
                obtain ⟨rfl, h2eq⟩ := h2 hA1
                rw [prefixBeforeHit_append_of_all_false P q2A hA1,
                    prefixBeforeHit_append_of_all_false P q2B hA1, h2eq]
          constructor
          · intro e env
            cases e with
            | var i => simp [evalWExpr]
            | constWord w => simp [evalWExpr]
            | consBit b e =>
                obtain ⟨hp, heq⟩ := ihE fuel (le_refl _) e env
                simp only [evalWExpr]
                exact ⟨hp, fun hall => by rw [heq hall]⟩
            | tailWord e =>
                obtain ⟨hp, heq⟩ := ihE fuel (le_refl _) e env
                simp only [evalWExpr]
                exact ⟨hp, fun hall => by rw [heq hall]⟩
            | headWord e =>
                obtain ⟨hp, heq⟩ := ihE fuel (le_refl _) e env
                simp only [evalWExpr]
                exact ⟨hp, fun hall => by rw [heq hall]⟩
            | eqWord e₁ e₂ =>
                obtain ⟨hp1, heq1⟩ := ihE fuel (le_refl _) e₁ env
                simp only [evalWExpr, min_evalWExpr_remFuel]
                constructor
                · refine hseq hp1 fun h1 => ?_
                  have h1e := heq1 h1
                  rw [h1e]
                  exact ⟨rfl, (ihE _ (hremE B fuel e₁ env) e₂ env).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  have h1e := heq1 hall.1
                  have h2e := (ihE _ (hremE A fuel e₁ env) e₂ env).2 hall.2
                  rw [h1e] at h2e ⊢
                  rw [h2e]
            | ite c t e =>
                obtain ⟨hpC, heqC⟩ := ihE fuel (le_refl _) c env
                simp only [evalWExpr, min_evalWExpr_remFuel]
                constructor
                · refine hseq hpC fun hC => ?_
                  have hCe := heqC hC
                  rw [hCe]
                  split_ifs
                  · exact ⟨rfl, (ihE _ (hremE B fuel c env) e env).1⟩
                  · exact ⟨rfl, (ihE _ (hremE B fuel c env) t env).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  have hCe := heqC hall.1
                  rw [hCe] at hall ⊢
                  split_ifs at hall ⊢
                  · rw [(ihE _ (hremE B fuel c env) e env).2 hall.2]
                  · rw [(ihE _ (hremE B fuel c env) t env).2 hall.2]
            | letIn e₁ e₂ =>
                obtain ⟨hp1, heq1⟩ := ihE fuel (le_refl _) e₁ env
                simp only [evalWExpr, min_evalWExpr_remFuel]
                constructor
                · refine hseq hp1 fun h1 => ?_
                  have h1e := heq1 h1
                  rw [h1e]
                  exact ⟨rfl, (ihE _ (hremE B fuel e₁ env) e₂ _).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  have h1e := heq1 hall.1
                  rw [h1e] at hall ⊢
                  rw [(ihE _ (hremE B fuel e₁ env) e₂ _).2 hall.2]
            | query e =>
                obtain ⟨hp, heq⟩ := ihE fuel (le_refl _) e env
                simp only [evalWExpr]
                constructor
                · refine hseq hp fun h1 => ?_
                  rw [heq h1]
                  exact ⟨rfl, rfl⟩
                · intro hall
                  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
                    Bool.and_eq_true, Bool.not_eq_true'] at hall
                  have he := heq hall.1
                  rw [he] at hall ⊢
                  rw [hAB _ hall.2]
            | call eArg body =>
                obtain ⟨hp1, heq1⟩ := ihE fuel (le_refl _) eArg env
                simp only [evalWExpr, min_evalWExpr_remFuel]
                constructor
                · refine hseq hp1 fun h1 => ?_
                  have h1e := heq1 h1
                  rw [h1e]
                  exact ⟨rfl, (ihE _ (hremE B fuel eArg env) body _).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  have h1e := heq1 hall.1
                  rw [h1e] at hall ⊢
                  rw [(ihE _ (hremE B fuel eArg env) body _).2 hall.2]
            | iter cnt i1 i2 s1 s2 =>
                obtain ⟨hpC, heqC⟩ := ihE fuel (le_refl _) cnt env
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃, List.append_assoc]
                constructor
                · refine hseq hpC fun hC => ?_
                  rw [heqC hC]
                  refine ⟨rfl, hseq (ihE _ (hremE B fuel cnt env) i1 env).1 fun h1 => ?_⟩
                  rw [(ihE _ (hremE B fuel cnt env) i1 env).2 h1]
                  have hr1 := le_trans (hremE B _ i1 env) (hremE B fuel cnt env)
                  refine ⟨rfl, hseq (ihE _ hr1 i2 env).1 fun h2 => ?_⟩
                  rw [(ihE _ hr1 i2 env).2 h2]
                  have hr2 := le_trans (hremE B _ i2 env) hr1
                  exact ⟨rfl, (ihL _ hr2 _ s1 s2 _ _ env).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  rcases hall with ⟨hC, h1, h2, hL⟩
                  rw [heqC hC] at h1 h2 hL ⊢
                  have hrC := hremE B fuel cnt env
                  rw [(ihE _ hrC i1 env).2 h1] at h2 hL ⊢
                  have hr1 := le_trans (hremE B _ i1 env) hrC
                  rw [(ihE _ hr1 i2 env).2 h2] at hL ⊢
                  have hr2 := le_trans (hremE B _ i2 env) hr1
                  rw [(ihL _ hr2 _ s1 s2 _ _ env).2 hL]
            | sim eCode eInp eBud =>
                obtain ⟨hpC, heqC⟩ := ihE fuel (le_refl _) eCode env
                simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  min_evalWExpr_remFuel₃]
                constructor
                · have hprep :
                    prefixBeforeHit P ((evalWExpr A fuel eCode env).queries ++
                      (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).queries ++
                      (evalWExpr A (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).remFuel
                        eBud env).queries) =
                    prefixBeforeHit P ((evalWExpr B fuel eCode env).queries ++
                      (evalWExpr B (evalWExpr B fuel eCode env).remFuel eInp env).queries ++
                      (evalWExpr B (evalWExpr B (evalWExpr B fuel eCode env).remFuel eInp env).remFuel
                        eBud env).queries) := by
                    simp only [List.append_assoc]
                    refine hseq hpC fun hC => ?_
                    rw [heqC hC]
                    have hrC := hremE B fuel eCode env
                    refine ⟨rfl, hseq (ihE _ hrC eInp env).1 fun hI => ?_⟩
                    rw [(ihE _ hrC eInp env).2 hI]
                    have hrI := le_trans (hremE B _ eInp env) hrC
                    exact ⟨rfl, (ihE _ hrI eBud env).1⟩
                  cases hallPre : ((evalWExpr A fuel eCode env).queries ++
                      (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).queries ++
                      (evalWExpr A (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).remFuel
                        eBud env).queries).all (fun q => !P q) with
                  | false =>
                      have hBPre : ((evalWExpr B fuel eCode env).queries ++
                          (evalWExpr B (evalWExpr B fuel eCode env).remFuel eInp env).queries ++
                          (evalWExpr B (evalWExpr B (evalWExpr B fuel eCode env).remFuel
                            eInp env).remFuel eBud env).queries).all (fun q => !P q) = false := by
                        rw [← all_not_eq_of_prefixBeforeHit_eq P hprep, hallPre]
                      cases hdA : decodeWExpr (evalWExpr A fuel eCode env).val <;>
                      cases hdB : decodeWExpr (evalWExpr B fuel eCode env).val
                      · exact hprep
                      · simp only []
                        rw [prefixBeforeHit_append_of_hit P _ hBPre]
                        exact hprep
                      · simp only []
                        rw [prefixBeforeHit_append_of_hit P _ hallPre]
                        exact hprep
                      · simp only []
                        rw [prefixBeforeHit_append_of_hit P _ hallPre,
                            prefixBeforeHit_append_of_hit P _ hBPre]
                        exact hprep
                  | true =>
                      simp only [List.all_append, Bool.and_eq_true] at hallPre
                      rcases hallPre with ⟨⟨hC, hI⟩, hB⟩
                      have hCB : (evalWExpr B fuel eCode env).queries.all (fun q => !P q) = true := by
                        rw [← heqC hC]; exact hC
                      rw [heqC hC] at hI hB ⊢
                      have hrC := hremE B fuel eCode env
                      have hIB : (evalWExpr B (evalWExpr B fuel eCode env).remFuel
                          eInp env).queries.all (fun q => !P q) = true := by
                        rw [← (ihE _ hrC eInp env).2 hI]; exact hI
                      rw [(ihE _ hrC eInp env).2 hI] at hB ⊢
                      have hrI := le_trans (hremE B _ eInp env) hrC
                      have hBB : (evalWExpr B (evalWExpr B (evalWExpr B fuel eCode env).remFuel
                          eInp env).remFuel eBud env).queries.all (fun q => !P q) = true := by
                        rw [← (ihE _ hrI eBud env).2 hB]; exact hB
                      rw [(ihE _ hrI eBud env).2 hB]
                      have hrB := le_trans (hremE B _ eBud env) hrI
                      cases hd : decodeWExpr (evalWExpr B fuel eCode env).val with
                      | none => rfl
                      | some prog =>
                          have hpreTrue : ((evalWExpr B fuel eCode env).queries ++
                              (evalWExpr B (evalWExpr B fuel eCode env).remFuel eInp env).queries ++
                              (evalWExpr B (evalWExpr B (evalWExpr B fuel eCode env).remFuel
                                eInp env).remFuel eBud env).queries).all (fun q => !P q) = true := by
                            simp [List.all_append, hCB, hIB, hBB]
                          rw [prefixBeforeHit_append_of_all_false P _ hpreTrue,
                              prefixBeforeHit_append_of_all_false P _ hpreTrue]
                          congr 1
                          exact (ihE _ (le_trans (Nat.min_le_right _ _) hrB) prog _).1
                · intro hall
                  cases hdA : decodeWExpr (evalWExpr A fuel eCode env).val with
                  | none =>
                      simp only [hdA, List.all_append, Bool.and_eq_true] at hall
                      rcases hall with ⟨⟨hC, hI⟩, hB⟩
                      rw [heqC hC] at hdA hI hB ⊢
                      have hrC := hremE B fuel eCode env
                      rw [(ihE _ hrC eInp env).2 hI] at hB ⊢
                      have hrI := le_trans (hremE B _ eInp env) hrC
                      rw [(ihE _ hrI eBud env).2 hB]
                      simp [hdA]
                  | some prog =>
                      simp only [hdA, List.all_append, Bool.and_eq_true] at hall
                      rcases hall with ⟨⟨⟨hC, hI⟩, hB⟩, hS⟩
                      rw [heqC hC] at hdA hI hB hS ⊢
                      have hrC := hremE B fuel eCode env
                      rw [(ihE _ hrC eInp env).2 hI] at hB hS ⊢
                      have hrI := le_trans (hremE B _ eInp env) hrC
                      rw [(ihE _ hrI eBud env).2 hB] at hS ⊢
                      have hrB := le_trans (hremE B _ eBud env) hrI
                      simp only [hdA]
                      rw [(ihE _ (le_trans (Nat.min_le_right _ _) hrB) prog _).2 hS]
          · intro n s1 s2 a1 a2 env
            cases n with
            | zero => simp [evalLoop]
            | succ n =>
                obtain ⟨hp1, heq1⟩ := ihE fuel (le_refl _) s1 (a1 :: a2 :: env)
                simp only [evalLoop, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
                  List.append_assoc]
                constructor
                · refine hseq hp1 fun h1 => ?_
                  rw [heq1 h1]
                  have hr1 := hremE B fuel s1 (a1 :: a2 :: env)
                  refine ⟨rfl, hseq (ihE _ hr1 s2 (a1 :: a2 :: env)).1 fun h2 => ?_⟩
                  rw [(ihE _ hr1 s2 (a1 :: a2 :: env)).2 h2]
                  have hr2 := le_trans (hremE B _ s2 (a1 :: a2 :: env)) hr1
                  exact ⟨rfl, (ihL _ hr2 n s1 s2 _ _ env).1⟩
                · intro hall
                  simp only [List.all_append, Bool.and_eq_true] at hall
                  rcases hall with ⟨h1, h2, hN⟩
                  rw [heq1 h1] at h2 hN ⊢
                  have hr1 := hremE B fuel s1 (a1 :: a2 :: env)
                  rw [(ihE _ hr1 s2 (a1 :: a2 :: env)).2 h2] at hN ⊢
                  have hr2 := le_trans (hremE B _ s2 (a1 :: a2 :: env)) hr1
                  rw [(ihL _ hr2 n s1 s2 _ _ env).2 hN]

/-- Full trace-agreement congruence: if oracles `A` and `B` agree on every query issued by
`evalWExpr A fuel e env`, then `evalWExpr A fuel e env = evalWExpr B fuel e env`. -/
theorem evalWExpr_congr_queries {A B : Oracle} {fuel : Nat} {e : OracleWExpr} {env : List Word}
    (h : ∀ q ∈ (evalWExpr A fuel e env).queries, evalOracleWord A q = evalOracleWord B q) :
    evalWExpr A fuel e env = evalWExpr B fuel e env := by
  let P : Word → Bool := fun q => decide (evalOracleWord A q ≠ evalOracleWord B q)
  have hAB : ∀ q : Word, P q = false → evalOracleWord A q = evalOracleWord B q := by
    intro q hq
    simpa [P] using hq
  have hall : (evalWExpr A fuel e env).queries.all (fun q => !P q) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    simp [P, h q hq]
  exact (evalWExpr_prefixBeforeHit_eq P hAB fuel).1 e env |>.2 hall

/-- Concrete clocked polynomial-time oracle word machine pairing an `OracleWExpr` with polynomial
clock parameters `(coeff, deg)`. -/
structure OracleWProg where
  -- Syntactic oracle program expression evaluated in `[x]`.
  expr : OracleWExpr
  -- Polynomial clock coefficient.
  coeff : Nat
  -- Polynomial clock degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Polynomial clock bound `coeff * (n + 1) ^ deg + coeff + 1` on input length `n`. -/
def OracleWProg.clock (p : OracleWProg) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg + p.coeff + 1

/-- Clocked execution of `OracleWProg` on oracle `A` and binary word input `x`. -/
def OracleWProg.run (p : OracleWProg) (A : Oracle) (x : Word) : EvalRes :=
  evalWExpr A (p.clock x.length) p.expr [x]

/-- Output word computed by `p` on oracle `A` and input `x`. -/
def OracleWProg.eval (p : OracleWProg) (A : Oracle) (x : Word) : Word :=
  (p.run A x).val

/-- Boolean decision value of `p` on oracle `A` and input `x` (non-empty output accepts). -/
def OracleWProg.decides (p : OracleWProg) (A : Oracle) (x : Word) : Bool :=
  !(p.eval A x).isEmpty

/-- Explicit injection from `OracleWProg` into `ℕ`, proving countability of clocked programs. -/
def encodeWProgNat (p : OracleWProg) : Nat :=
  Nat.pair (wordToNat (encodeWExpr p.expr)) (Nat.pair p.coeff p.deg)

/-- `encodeWProgNat` is injective. -/
theorem encodeWProgNat_injective : Function.Injective encodeWProgNat := by
  intro p₁ p₂ h
  have h1 := congrArg Nat.unpair h
  simp only [encodeWProgNat, Nat.unpair_pair, Prod.mk.injEq] at h1
  have he : p₁.expr = p₂.expr := encodeWExpr_injective (wordToNat_injective h1.1)
  have h2 := congrArg Nat.unpair h1.2
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
  cases p₁; cases p₂
  simp only [OracleWProg.mk.injEq] at *
  exact ⟨he, h2.1, h2.2⟩

/-- Explicit decoder from `ℕ` to `Option OracleWProg`, left-inverse to `encodeWProgNat`. -/
def decodeWProgNat (n : Nat) : Option OracleWProg :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (decodeWExpr (natToWord p.1)).map fun e => ⟨e, q.1, q.2⟩

/-- Exact round-trip law: `decodeWProgNat (encodeWProgNat p) = some p`. -/
@[simp] theorem decodeWProgNat_encodeWProgNat (p : OracleWProg) :
    decodeWProgNat (encodeWProgNat p) = some p := by
  cases p
  simp [decodeWProgNat, encodeWProgNat]

/-! ## Section 4: Relativized Complexity Classes (`OracleInP`, `OracleInNP`, `OracleInUP`, `PolyIsoRel`) -/

/-- A word function `f : Word → Word` is polynomial-time computable relative to oracle `A` iff some
clocked `OracleWProg` completes (`ok = true`) and outputs `f x` on every input `x`. -/
def PolyFnRel (A : Oracle) (f : Word → Word) : Prop :=
  ∃ p : OracleWProg, ∀ x : Word, (p.run A x).ok = true ∧ p.eval A x = f x

/-- A language `L : Word → Bool` is in `P^A` (`OracleInP A L`) iff some clocked `OracleWProg`
completes (`ok = true`) and decides `L x` on every input `x`. -/
def OracleInP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ p : OracleWProg, ∀ x : Word, (p.run A x).ok = true ∧ p.decides A x = L x

/-- A language `L : Word → Bool` is in `NP^A` (`OracleInNP A L`) iff some clocked `OracleWProg`
verifier `V` and polynomial witness bound accept `pairWord x w` for some short `w` iff `L x = true`. -/
def OracleInNP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : OracleWProg) (cW kW : Nat), ∀ x : Word,
    L x = true ↔
      ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ kW + cW ∧
        (V.run A (pairWord x w)).ok = true ∧ V.decides A (pairWord x w) = true

/-- A language `L : Word → Bool` is in `UP^A` (`OracleInUP A L`) iff it is in `NP^A` via an
unambiguous verifier accepting at most one polynomial-length witness per input `x`. -/
def OracleInUP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : OracleWProg) (cW kW : Nat),
    (∀ x : Word,
      L x = true ↔
        ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ kW + cW ∧
          (V.run A (pairWord x w)).ok = true ∧ V.decides A (pairWord x w) = true) ∧
    (∀ x w₁ w₂ : Word,
      w₁.length ≤ cW * (x.length + 1) ^ kW + cW →
      w₂.length ≤ cW * (x.length + 1) ^ kW + cW →
      (V.run A (pairWord x w₁)).ok = true → V.decides A (pairWord x w₁) = true →
      (V.run A (pairWord x w₂)).ok = true → V.decides A (pairWord x w₂) = true →
      w₁ = w₂)

/-- Polynomial-time many-one reducibility relative to oracle `A`: `L₁ ≤_m^{P^A} L₂`. -/
def PolyRedRel (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, PolyFnRel A f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Relativized `NP^A`-completeness: `L ∈ NP^A` and every `L' ∈ NP^A` reduces to `L` in `P^A`. -/
def HasRelNPCompleteness (A : Oracle) (L : Word → Bool) : Prop :=
  OracleInNP A L ∧ ∀ L' : Word → Bool, OracleInNP A L' → PolyRedRel A L' L

/-- Relativized polynomial-time isomorphism (`L₁ ≅_{P^A} L₂`): a `P^A`-computable bijection with
`P^A`-computable inverse preserving membership. -/
def PolyIsoRel (A : Oracle) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f g : Word → Word,
    PolyFnRel A f ∧ PolyFnRel A g ∧
    (∀ x : Word, g (f x) = x) ∧
    (∀ y : Word, f (g y) = y) ∧
    (∀ x : Word, L₁ x = L₂ (f x))

/-- Every `UP^A` language belongs to `NP^A`. -/
theorem oracleInUP_imp_oracleInNP {A : Oracle} {L : Word → Bool} (h : OracleInUP A L) :
    OracleInNP A L := by
  rcases h with ⟨V, cW, kW, hiff, _⟩
  exact ⟨V, cW, kW, hiff⟩

/-- The identity word map is `P^A`-computable for every oracle `A`. -/
theorem polyFnRel_id (A : Oracle) : PolyFnRel A id := by
  refine ⟨⟨.var 0, 1, 0⟩, fun x => ?_⟩
  simp [OracleWProg.run, OracleWProg.eval, OracleWProg.clock, evalWExpr]

/-- Every constant word function is `P^A`-computable for every oracle `A`. -/
theorem polyFnRel_const (A : Oracle) (w : Word) : PolyFnRel A (fun _ => w) := by
  refine ⟨⟨.constWord w, 1, 0⟩, fun x => ?_⟩
  simp [OracleWProg.run, OracleWProg.eval, OracleWProg.clock, evalWExpr]

/-- Polynomial upper bound helper: `(a * (n + 1) ^ d + b + 1) ^ e ≤ ((a + b + 1) ^ e) * (n + 1) ^ (d * e)`. -/
theorem poly_comp_bound (a b d e n : Nat) :
    (a * (n + 1) ^ d + b + 1) ^ e ≤ (a + b + 1) ^ e * (n + 1) ^ (d * e) := by
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hbase : a * (n + 1) ^ d + b + 1 ≤ (a + b + 1) * (n + 1) ^ d := by
    have : (a + b + 1) * (n + 1) ^ d = a * (n + 1) ^ d + (b + 1) * (n + 1) ^ d := by ring
    have : b + 1 ≤ (b + 1) * (n + 1) ^ d := Nat.le_mul_of_pos_right (b + 1) (by omega)
    omega
  calc (a * (n + 1) ^ d + b + 1) ^ e
      ≤ ((a + b + 1) * (n + 1) ^ d) ^ e := Nat.pow_le_pow_left hbase e
    _ = (a + b + 1) ^ e * ((n + 1) ^ d) ^ e := Nat.mul_pow _ _ _
    _ = (a + b + 1) ^ e * (n + 1) ^ (d * e) := by rw [← Nat.pow_mul]

/-- Output length of any clocked `OracleWProg` is polynomially bounded uniformly across all oracles. -/
theorem oracleWProg_eval_length_le (p : OracleWProg) (A : Oracle) (x : Word) :
    (p.eval A x).length ≤
      (2 * p.coeff + maxConstLen p.expr + 2 * p.coeff + 3) * (x.length + 1) ^ (max p.deg 1) := by
  have hres := evalWExpr_resource_bounds A (p.clock x.length) p.expr [x]
  have hlen : (p.eval A x).length ≤ max x.length (maxConstLen p.expr) + 2 * p.clock x.length := by
    simpa [OracleWProg.eval, OracleWProg.run, maxEnvLen] using hres.2.1
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ (max p.deg 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right p.deg 1)
  have hpowD : (x.length + 1) ^ p.deg ≤ (x.length + 1) ^ (max p.deg 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left p.deg 1)
  have h1 : 1 ≤ (x.length + 1) ^ (max p.deg 1) :=
    Nat.one_le_pow _ _ (Nat.succ_pos x.length)
  have hclk : p.clock x.length ≤ p.coeff * (x.length + 1) ^ (max p.deg 1) + p.coeff + 1 := by
    unfold OracleWProg.clock
    have := Nat.mul_le_mul_left p.coeff hpowD
    omega
  have hmax : max x.length (maxConstLen p.expr) ≤
      (maxConstLen p.expr + 1) * (x.length + 1) ^ (max p.deg 1) := by
    apply max_le
    · have : x.length ≤ (x.length + 1) ^ (max p.deg 1) := by omega
      have : 1 ≤ maxConstLen p.expr + 1 := by omega
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    · exact Nat.le_mul_of_pos_right _ h1 |> fun h => by
        have := Nat.mul_le_mul_right ((x.length + 1) ^ (max p.deg 1))
          (Nat.le_succ (maxConstLen p.expr))
        exact le_trans h this
  have h2 : 2 * p.clock x.length ≤
      2 * p.coeff * (x.length + 1) ^ (max p.deg 1) +
        (2 * p.coeff + 2) * (x.length + 1) ^ (max p.deg 1) := by
    have hmul : (2 * p.coeff + 2) * 1 ≤ (2 * p.coeff + 2) * (x.length + 1) ^ (max p.deg 1) :=
      Nat.mul_le_mul_left _ h1
    have hassoc : 2 * (p.coeff * (x.length + 1) ^ (max p.deg 1)) =
        2 * p.coeff * (x.length + 1) ^ (max p.deg 1) := by ring
    omega
  calc (p.eval A x).length
      ≤ max x.length (maxConstLen p.expr) + 2 * p.clock x.length := hlen
    _ ≤ (maxConstLen p.expr + 1) * (x.length + 1) ^ (max p.deg 1) +
        (2 * p.coeff * (x.length + 1) ^ (max p.deg 1) +
          (2 * p.coeff + 2) * (x.length + 1) ^ (max p.deg 1)) := Nat.add_le_add hmax h2
    _ = (2 * p.coeff + maxConstLen p.expr + 2 * p.coeff + 3) * (x.length + 1) ^ (max p.deg 1) := by
        ring

/-- Composition of `P^A`-computable word functions is `P^A`-computable. -/
theorem polyFnRel_comp {A : Oracle} {f g : Word → Word}
    (hg : PolyFnRel A g) (hf : PolyFnRel A f) : PolyFnRel A (g ∘ f) := by
  rcases hf with ⟨pf, hpf⟩
  rcases hg with ⟨pg, hpg⟩
  let df := max pf.deg 1
  let cf := 2 * pf.coeff + maxConstLen pf.expr + 2 * pf.coeff + 3
  let Cg := pg.coeff * (cf + 1) ^ pg.deg + pg.coeff + 1
  let D := max (df * pg.deg) pf.deg
  let C := pf.coeff + pf.coeff + Cg + 4
  refine ⟨⟨.call pf.expr pg.expr, C, D⟩, fun x => ?_⟩
  obtain ⟨hf_ok, hf_val⟩ := hpf x
  obtain ⟨hg_ok, hg_val⟩ := hpg (f x)
  have hlenf : (f x).length ≤ cf * (x.length + 1) ^ df := by
    rw [← hf_val]; exact oracleWProg_eval_length_le pf A x
  have hclk_f : pf.clock x.length ≤ (pf.coeff + pf.coeff + 1) * (x.length + 1) ^ D := by
    have hpow : (x.length + 1) ^ pf.deg ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right _ _)
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
    have hmul := Nat.mul_le_mul_left pf.coeff hpow
    have hmul2 := Nat.mul_le_mul_left (pf.coeff + 1) h1
    unfold OracleWProg.clock
    have : (pf.coeff + pf.coeff + 1) * (x.length + 1) ^ D =
        pf.coeff * (x.length + 1) ^ D + (pf.coeff + 1) * (x.length + 1) ^ D := by ring
    omega
  have hclk_g : pg.clock (f x).length ≤ Cg * (x.length + 1) ^ D := by
    have hbase : ((f x).length + 1) ^ pg.deg ≤ (cf + 1) ^ pg.deg * (x.length + 1) ^ (df * pg.deg) := by
      have h1 : (f x).length + 1 ≤ cf * (x.length + 1) ^ df + 0 + 1 := by omega
      exact le_trans (Nat.pow_le_pow_left h1 pg.deg) (poly_comp_bound cf 0 df pg.deg x.length)
    have hpow : (x.length + 1) ^ (df * pg.deg) ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left _ _)
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
    unfold OracleWProg.clock
    have hstep1 : pg.coeff * ((f x).length + 1) ^ pg.deg ≤
        pg.coeff * (cf + 1) ^ pg.deg * (x.length + 1) ^ D := by
      calc pg.coeff * ((f x).length + 1) ^ pg.deg
          ≤ pg.coeff * ((cf + 1) ^ pg.deg * (x.length + 1) ^ (df * pg.deg)) :=
            Nat.mul_le_mul_left _ hbase
        _ = pg.coeff * (cf + 1) ^ pg.deg * (x.length + 1) ^ (df * pg.deg) := by ring
        _ ≤ pg.coeff * (cf + 1) ^ pg.deg * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hpow
    have hstep2 : pg.coeff + 1 ≤ (pg.coeff + 1) * (x.length + 1) ^ D :=
      Nat.le_mul_of_pos_right _ h1
    have hsum : Cg * (x.length + 1) ^ D =
        pg.coeff * (cf + 1) ^ pg.deg * (x.length + 1) ^ D +
          (pg.coeff + 1) * (x.length + 1) ^ D := by dsimp only [Cg]; ring
    omega
  have hbig : pf.clock x.length + pg.clock (f x).length + 1 ≤
      (OracleWProg.mk (.call pf.expr pg.expr) C D).clock x.length := by
    have hclk_eq : (OracleWProg.mk (.call pf.expr pg.expr) C D).clock x.length =
        C * (x.length + 1) ^ D + C + 1 := rfl
    rw [hclk_eq]
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
    have hCeq : C * (x.length + 1) ^ D =
        (pf.coeff + pf.coeff + 1) * (x.length + 1) ^ D +
        Cg * (x.length + 1) ^ D + 3 * (x.length + 1) ^ D := by dsimp only [C]; ring
    omega
  set tot := (OracleWProg.mk (.call pf.expr pg.expr) C D).clock x.length
  obtain ⟨m, hm⟩ : ∃ m, tot = m + 1 := ⟨tot - 1, by omega⟩
  have hmf : pf.clock x.length + pg.clock (f x).length ≤ m := by omega
  have hmono_f := (evalWExpr_fuel_mono A (pf.clock x.length)).1 pf.expr [x]
    (m - pf.clock x.length) hf_ok
  rw [Nat.add_sub_cancel' (by omega : pf.clock x.length ≤ m)] at hmono_f
  have hrem_ge : pg.clock (f x).length ≤ (evalWExpr A m pf.expr [x]).remFuel := by
    rw [hmono_f]; simp; omega
  have hval_eq : (evalWExpr A m pf.expr [x]).val = f x := by
    rw [hmono_f]; exact hf_val
  have hmono_g := (evalWExpr_fuel_mono A (pg.clock (f x).length)).1 pg.expr [f x]
    ((evalWExpr A m pf.expr [x]).remFuel - pg.clock (f x).length) hg_ok
  rw [Nat.add_sub_cancel' hrem_ge] at hmono_g
  have hrun_eq : (OracleWProg.mk (.call pf.expr pg.expr) C D).run A x =
      evalWExpr A (m + 1) (.call pf.expr pg.expr) [x] := by
    unfold OracleWProg.run; rw [← hm]
  have hok_f' : (evalWExpr A m pf.expr [x]).ok = true := by rw [hmono_f]
  simp only [OracleWProg.eval, hrun_eq, evalWExpr, min_evalWExpr_remFuel, hval_eq,
    hmono_g, Function.comp_apply, hok_f', Bool.and_self]
  exact ⟨trivial, hg_val⟩

/-- `PolyIsoRel A` is reflexive. -/
theorem polyIsoRel_refl (A : Oracle) (L : Word → Bool) : PolyIsoRel A L L :=
  ⟨id, id, polyFnRel_id A, polyFnRel_id A, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `PolyIsoRel A` is symmetric. -/
theorem polyIsoRel_symm {A : Oracle} {L₁ L₂ : Word → Bool} (h : PolyIsoRel A L₁ L₂) :
    PolyIsoRel A L₂ L₁ := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hL⟩
  exact ⟨g, f, hg, hf, hfg, hgf, fun y => by rw [hL (g y), hfg y]⟩

/-- `PolyIsoRel A` is transitive. -/
theorem polyIsoRel_trans {A : Oracle} {L₁ L₂ L₃ : Word → Bool}
    (h12 : PolyIsoRel A L₁ L₂) (h23 : PolyIsoRel A L₂ L₃) : PolyIsoRel A L₁ L₃ := by
  rcases h12 with ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁, hL₁⟩
  rcases h23 with ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂, hL₂⟩
  exact ⟨f₂ ∘ f₁, g₁ ∘ g₂, polyFnRel_comp hf₂ hf₁, polyFnRel_comp hg₁ hg₂,
    fun x => by simp [hgf₂, hgf₁],
    fun z => by simp [hfg₁, hfg₂],
    fun x => by simp [hL₁, hL₂]⟩

/-- `PolyRedRel A` is transitive. -/
theorem polyRedRel_trans {A : Oracle} {L₁ L₂ L₃ : Word → Bool}
    (h12 : PolyRedRel A L₁ L₂) (h23 : PolyRedRel A L₂ L₃) : PolyRedRel A L₁ L₃ := by
  rcases h12 with ⟨f₁, hf₁, hL₁⟩
  rcases h23 with ⟨f₂, hf₂, hL₂⟩
  exact ⟨f₂ ∘ f₁, polyFnRel_comp hf₂ hf₁, fun x => by simp [hL₁, hL₂]⟩

/-! ## Section 5: Indexed KMR Scramblers, Prefix-Patch Immunity, and Uninvertibility -/

/-- Disjoint oracle query address for scrambler index `k`, input word `x`, and output bit index `i`. -/
def scrambleTag (k : Nat) (x : Word) (i : Nat) : Word :=
  pairWord (unaryWord k) (pairWord x (unaryWord i))

/-- `scrambleTag` is injective in all three coordinates `(k, x, i)`. -/
theorem scrambleTag_injective {k₁ k₂ i₁ i₂ : Nat} {x₁ x₂ : Word}
    (h : scrambleTag k₁ x₁ i₁ = scrambleTag k₂ x₂ i₂) : k₁ = k₂ ∧ x₁ = x₂ ∧ i₁ = i₂ := by
  obtain ⟨hk, hrest⟩ := pairWord_injective h
  obtain ⟨hx, hi⟩ := pairWord_injective hrest
  have hk' : k₁ = k₂ := by
    have := congrArg List.length hk
    simp [unaryWord] at this; exact this
  have hi' : i₁ = i₂ := by
    have := congrArg List.length hi
    simp [unaryWord] at this; exact this
  exact ⟨hk', hx, hi'⟩

/-- Length of `scrambleTag k x i` equals `2 * k + 2 * x.length + i + 5`. -/
@[simp] theorem scrambleTag_length (k : Nat) (x : Word) (i : Nat) :
    (scrambleTag k x i).length = 2 * k + 2 * x.length + i + 5 := by
  simp [scrambleTag]
  omega

/-- Decodes a query word `q` back into `some (k, x, i)` iff `q = scrambleTag k x i`. -/
def decodeScrambleTag (q : Word) : Option (Nat × Word × Nat) :=
  (unpairWord q).bind fun ⟨uk, rest⟩ =>
    (parseUnaryWord uk).bind fun ⟨k, rk⟩ =>
      if rk.isEmpty then
        (unpairWord rest).bind fun ⟨x, ui⟩ =>
          (parseUnaryWord ui).bind fun ⟨i, ri⟩ =>
            if ri.isEmpty then some (k, x, i) else none
      else none

/-- Exact round-trip law: `decodeScrambleTag (scrambleTag k x i) = some (k, x, i)`. -/
@[simp] theorem decodeScrambleTag_scrambleTag (k : Nat) (x : Word) (i : Nat) :
    decodeScrambleTag (scrambleTag k x i) = some (k, x, i) := by
  have h1 : parseUnaryWord (unaryWord k) = some (k, []) := by
    simpa using parseUnaryWord_append k []
  have h2 : parseUnaryWord (unaryWord i) = some (i, []) := by
    simpa using parseUnaryWord_append i []
  simp [decodeScrambleTag, scrambleTag, h1, h2]

/-- Soundness of `decodeScrambleTag`. -/
theorem decodeScrambleTag_sound {q : Word} {k i : Nat} {x : Word}
    (h : decodeScrambleTag q = some (k, x, i)) : q = scrambleTag k x i := by
  unfold decodeScrambleTag at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨uk, rest⟩, hu1, h1⟩
  rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨k', rk⟩, hp1, h2⟩
  dsimp only at h2
  split_ifs at h2 with hrk
  rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨x', ui⟩, hu2, h3⟩
  rcases Option.bind_eq_some_iff.mp h3 with ⟨⟨i', ri⟩, hp2, h4⟩
  dsimp only at h4
  split_ifs at h4 with hri
  rcases Prod.mk.inj (Option.some.inj h4) with ⟨hk, hxi⟩
  rcases Prod.mk.inj hxi with ⟨hx, hi⟩
  subst hk; subst hx; subst hi
  have hrk_nil : rk = [] := List.isEmpty_iff.mp hrk
  have hri_nil : ri = [] := List.isEmpty_iff.mp hri
  have huk : uk = unaryWord k' := by simpa [hrk_nil] using parseUnaryWord_sound hp1
  have hui : ui = unaryWord i' := by simpa [hri_nil] using parseUnaryWord_sound hp2
  rw [unpairWord_sound hu1, unpairWord_sound hu2, huk, hui, scrambleTag]

/-- Output length of the raw KMR scrambling function on inputs of length `n`: `5 * n + 4`. -/
def scrambleOutLen (n : Nat) : Nat := 5 * n + 4

/-- Raw Kurtz–Mahaney–Royer length-increasing scrambling function at tag `k`: maps `x` of length
`n` to the `(5 * n + 4)`-bit string of independent oracle bits at `scrambleTag k x 0 .. 5n+3`. -/
def scramblerFunc (k : Nat) (A : Oracle) (x : Word) : Word :=
  List.ofFn fun i : Fin (scrambleOutLen x.length) => evalOracleWord A (scrambleTag k x i.val)

/-- Output length of `scramblerFunc k A x` is exact `scrambleOutLen x.length`. -/
@[simp] theorem scramblerFunc_length (k : Nat) (A : Oracle) (x : Word) :
    (scramblerFunc k A x).length = scrambleOutLen x.length := List.length_ofFn

/-- Prefix-patched KMR scrambler at threshold `N₀`: identity-tagged (`false :: x`) below length
`N₀` and scrambled (`true :: scramblerFunc k A x`) at lengths `≥ N₀`. -/
def kmrScrambleAt (k N₀ : Nat) (A : Oracle) (x : Word) : Word :=
  if x.length < N₀ then false :: x else true :: scramblerFunc k A x

/-- `kmrScrambleAt k N₀ A` is strictly length-increasing on every input `x`. -/
theorem kmrScrambleAt_length_gt (k N₀ : Nat) (A : Oracle) (x : Word) :
    x.length < (kmrScrambleAt k N₀ A x).length := by
  unfold kmrScrambleAt
  split_ifs
  · simp
  · simp [scrambleOutLen]; omega

/-- Bounded prefix-patch immunity: modifying oracle `A` outside the block `{scrambleTag k x i}`
leaves `scramblerFunc k A x` invariant. -/
theorem scramblerFunc_congr_block {k : Nat} {A B : Oracle} {x : Word}
    (h : ∀ i : Fin (scrambleOutLen x.length),
      evalOracleWord A (scrambleTag k x i.val) = evalOracleWord B (scrambleTag k x i.val)) :
    scramblerFunc k A x = scramblerFunc k B x := by
  unfold scramblerFunc
  congr 1
  funext i
  exact h i

/-- Cross-tag and cross-input immunity: patching `A` solely on addresses `scrambleTag k' y _` with
`(k', y) ≠ (k, x)` leaves `scramblerFunc k A x` completely unchanged. -/
theorem scramblerFunc_patch_immune {k k' : Nat} {A B : Oracle} {x y : Word}
    (hne : k ≠ k' ∨ x ≠ y)
    (h : ∀ q : Word, (∀ i : Nat, q ≠ scrambleTag k' y i) →
      evalOracleWord A q = evalOracleWord B q) :
    scramblerFunc k A x = scramblerFunc k B x := by
  apply scramblerFunc_congr_block
  intro i
  apply h (scrambleTag k x i.val)
  intro j hEq
  obtain ⟨hk, hx, _⟩ := scrambleTag_injective hEq
  rcases hne with hne | hne
  · exact hne hk
  · exact hne hx

/-- Global injectivity of `kmrScrambleAt k N₀ A` follows immediately from injectivity of
`scramblerFunc k A` on lengths `≥ N₀`. -/
theorem kmrScrambleAt_injective_of_tail {k N₀ : Nat} {A : Oracle}
    (hinj : ∀ x y : Word, N₀ ≤ x.length → N₀ ≤ y.length →
      scramblerFunc k A x = scramblerFunc k A y → x = y) :
    Function.Injective (kmrScrambleAt k N₀ A) := by
  intro x y h
  unfold kmrScrambleAt at h
  split_ifs at h with hx hy hy
  · exact List.cons.inj h |>.2
  · cases h
  · cases h
  · exact hinj x y (Nat.not_lt.mp hx) (Nat.not_lt.mp hy) (List.cons.inj h |>.2)

/-- Computable KMR prefix-witness test language for `kmrScrambleAt k N₀ A`: accepts
`pairWord y pref` iff `y = kmrScrambleAt k N₀ A x` for some preimage `x` with `|x| < |y|` having
`pref` as a prefix. -/
def kmrWitnessLang (k N₀ : Nat) (A : Oracle) (z : Word) : Bool :=
  match unpairWord z with
  | none => false
  | some (y, pref) =>
      (allWordsOfLenLt y.length).any fun x =>
        (kmrScrambleAt k N₀ A x == y) && (pref.length ≤ x.length && x.take pref.length == pref)

/-- Semantic characterization of `kmrWitnessLang`. -/
theorem kmrWitnessLang_eq_true_iff (k N₀ : Nat) (A : Oracle) (y pref : Word) :
    kmrWitnessLang k N₀ A (pairWord y pref) = true ↔
      ∃ x : Word, kmrScrambleAt k N₀ A x = y ∧ pref <+: x := by
  simp only [kmrWitnessLang, unpairWord_pairWord, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, mem_allWordsOfLenLt]
  constructor
  · rintro ⟨x, _, hsc, hle, htake⟩
    refine ⟨x, hsc, x.drop pref.length, ?_⟩
    have h1 := List.take_append_drop pref.length x
    rwa [htake] at h1
  · rintro ⟨x, hsc, r, hr⟩
    refine ⟨x, by rw [← hsc]; exact kmrScrambleAt_length_gt k N₀ A x, hsc, ?_, ?_⟩
    · rw [← hr]; simp
    · rw [← hr, List.take_left]

/-- Replaces the `scrambleOutLen x.length` oracle bits belonging to block `(k, x)` inside finite
oracle prefix `f : Fin D → Bool` with `w : Fin (scrambleOutLen x.length) → Bool`. -/
def patchBlockFin (k D : Nat) (x : Word) (f : Fin D → Bool)
    (w : Fin (scrambleOutLen x.length) → Bool) : Fin D → Bool := fun idx =>
  match decodeScrambleTag (natToWord idx.val) with
  | some (k', u, i) =>
      if h : k' = k ∧ u = x ∧ i < scrambleOutLen x.length then w ⟨i, h.2.2⟩ else f idx
  | none => f idx

/-- Reading `patchBlockFin k D x f w` at address `scrambleTag k x i` returns `w i`. -/
theorem patchBlockFin_at (k D : Nat) (x : Word) (f : Fin D → Bool)
    (w : Fin (scrambleOutLen x.length) → Bool) (i : Fin (scrambleOutLen x.length))
    (hD : wordToNat (scrambleTag k x i.val) < D) :
    patchBlockFin k D x f w ⟨wordToNat (scrambleTag k x i.val), hD⟩ = w i := by
  simp [patchBlockFin, i.isLt]

/-- Reading `patchBlockFin k D x f w` at any index outside block `(k, x)` returns `f idx`. -/
theorem patchBlockFin_outside (k D : Nat) (x : Word) (f : Fin D → Bool)
    (w : Fin (scrambleOutLen x.length) → Bool) (idx : Fin D)
    (hout : ∀ i : Fin (scrambleOutLen x.length),
      wordToNat (scrambleTag k x i.val) ≠ idx.val) :
    patchBlockFin k D x f w idx = f idx := by
  unfold patchBlockFin
  cases hd : decodeScrambleTag (natToWord idx.val) with
  | none => rfl
  | some triple =>
      rcases triple with ⟨k', u, i⟩
      dsimp only
      split_ifs with h
      · exfalso
        have hq := decodeScrambleTag_sound hd
        have hnat : wordToNat (scrambleTag k x i) = idx.val := by
          rw [← h.1, ← h.2.1, ← hq, wordToNat_natToWord]
        exact hout ⟨i, h.2.2⟩ hnat
      · rfl

/-- Patching twice on the same block `(k, x)` overwrites the first patch completely. -/
theorem patchBlockFin_patchBlockFin (k D : Nat) (x : Word) (f : Fin D → Bool)
    (w₁ w₂ : Fin (scrambleOutLen x.length) → Bool) :
    patchBlockFin k D x (patchBlockFin k D x f w₁) w₂ = patchBlockFin k D x f w₂ := by
  funext idx
  unfold patchBlockFin
  cases decodeScrambleTag (natToWord idx.val) with
  | none => rfl
  | some triple =>
      rcases triple with ⟨k', u, i⟩
      dsimp only
      split_ifs <;> rfl

/-- Extracts the `scrambleOutLen x.length`-bit vector of `scramblerFunc k` from finite oracle `f`. -/
def scramblerVecFin (k D : Nat) (f : Fin D → Bool) (x : Word) :
    Fin (scrambleOutLen x.length) → Bool := fun i =>
  if h : wordToNat (scrambleTag k x i.val) < D then
    f ⟨wordToNat (scrambleTag k x i.val), h⟩
  else false

/-- Patching block `(k, x)` with its own existing bits `scramblerVecFin k D f x` leaves `f` fixed. -/
theorem patchBlockFin_scramblerVecFin (k D : Nat) (x : Word) (f : Fin D → Bool) :
    patchBlockFin k D x f (scramblerVecFin k D f x) = f := by
  funext idx
  unfold patchBlockFin
  cases hd : decodeScrambleTag (natToWord idx.val) with
  | none => rfl
  | some triple =>
      rcases triple with ⟨k', u, i⟩
      dsimp only
      split_ifs with h
      · have hq := decodeScrambleTag_sound hd
        have hnat : wordToNat (scrambleTag k x i) = idx.val := by
          rw [← h.1, ← h.2.1, ← hq, wordToNat_natToWord]
        have hlt : wordToNat (scrambleTag k x i) < D := by rw [hnat]; exact idx.isLt
        simp only [scramblerVecFin, hlt, ↓reduceDIte]
        congr 1; exact Fin.ext hnat
      · rfl

/-- `finVecToWord (scramblerVecFin k D f x)` agrees verbatim with `scramblerFunc k (ext f) x`. -/
theorem finVecToWord_scramblerVecFin (k D : Nat) (f : Fin D → Bool) (x : Word) :
    finVecToWord (scramblerVecFin k D f x) =
      scramblerFunc k (fun m => if h : m < D then f ⟨m, h⟩ else false) x := by
  unfold finVecToWord scramblerVecFin scramblerFunc evalOracleWord
  rfl

/-- Boolean predicate identifying queries hitting block `(k, x)` of `scramblerFunc k`. -/
def isBlockQuery (k : Nat) (x : Word) (q : Word) : Bool :=
  match decodeScrambleTag q with
  | some (k', u, i) => decide (k' = k ∧ u = x ∧ i < scrambleOutLen x.length)
  | none => false

/-- Outside `isBlockQuery k x`, `f` and `patchBlockFin k D x f w` agree as oracles. -/
theorem ext_patchBlockFin_agree_outside (k D : Nat) (x : Word) (f : Fin D → Bool)
    (w : Fin (scrambleOutLen x.length) → Bool) :
    ∀ q : Word, isBlockQuery k x q = false →
      evalOracleWord (fun m => if h : m < D then f ⟨m, h⟩ else false) q =
      evalOracleWord (fun m => if h : m < D then patchBlockFin k D x f w ⟨m, h⟩ else false) q := by
  intro q hq
  unfold evalOracleWord
  by_cases hlt : wordToNat q < D
  · simp only [hlt, ↓reduceDIte]
    symm
    apply patchBlockFin_outside
    intro i heq
    have hqeq : q = scrambleTag k x i.val := wordToNat_injective heq.symm
    rw [hqeq] at hq
    simp [isBlockQuery, i.isLt] at hq
  · simp [hlt]

/-- Exact characterization of the first hit index `j`: if `prefixBeforeHit P l` has length `j + 1`
and `l.all (fun q => !P q) = false`, then `j < l.length`, `P l[j] = true`, and
`(prefixBeforeHit P l)[j] = l[j]`. -/
theorem prefixBeforeHit_last_eq (P : Word → Bool) :
    ∀ (l : List Word), l.all (fun q => !P q) = false →
      ∃ (j : Nat) (hj : j < l.length) (hplen : (prefixBeforeHit P l).length = j + 1),
        (prefixBeforeHit P l)[j]'(by omega) = l[j] ∧
        P l[j] = true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a tl ih =>
      intro h
      cases ha : P a with
      | true =>
          exact ⟨0, Nat.zero_lt_succ _, by simp [prefixBeforeHit, ha], by simp [prefixBeforeHit, ha], ha⟩
      | false =>
          simp only [List.all_cons, ha, Bool.not_false, Bool.true_and] at h
          obtain ⟨j, hj, hlen, hget, hP⟩ := ih h
          exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [prefixBeforeHit, ha, hlen],
            by simp [prefixBeforeHit, ha, hget], hP⟩

/-- Every element strictly before the end of `prefixBeforeHit P l` equals the corresponding element
of `l`. -/
theorem prefixBeforeHit_getElem_eq (P : Word → Bool) :
    ∀ (l : List Word) (j : Nat) (hj : j < (prefixBeforeHit P l).length),
      ∃ hj' : j < l.length, (prefixBeforeHit P l)[j] = l[j] := by
  intro l
  induction l with
  | nil => intro j hj; simp [prefixBeforeHit] at hj
  | cons a tl ih =>
      intro j hj
      cases ha : P a with
      | true =>
          have hj0 : j = 0 := by simp [prefixBeforeHit, ha] at hj; omega
          subst hj0
          exact ⟨Nat.zero_lt_succ _, by simp [prefixBeforeHit, ha]⟩
      | false =>
          cases j with
          | zero => exact ⟨Nat.zero_lt_succ _, by simp [prefixBeforeHit, ha]⟩
          | succ j =>
              have hj' : j < (prefixBeforeHit P tl).length := by
                simp [prefixBeforeHit, ha] at hj; omega
              obtain ⟨hjl, hget⟩ := ih j hj'
              exact ⟨Nat.succ_lt_succ hjl, by simp [prefixBeforeHit, ha, hget]⟩

/-- Exact finite-segment collision cardinality bound for `scramblerFunc k`: over all `2 ^ D`
finite oracle prefixes covering `scrambleTag k x i` (`|x| = n`), at most `2 ^ D / 2 ^ (n + 4)`
prefixes exhibit any collision `scramblerFunc k A x = scramblerFunc k A y` (`x ≠ y`, `|x| = |y| = n`). -/
theorem scrambler_collision_card_le (k n D : Nat)
    (hD : ∀ (x : Word) (i : Fin (scrambleOutLen n)), x.length = n →
      wordToNat (scrambleTag k x i.val) < D) :
    ((Finset.univ.filter fun f : Fin D → Bool =>
      ∃ x y : Fin n → Bool, x ≠ y ∧
        scramblerFunc k (fun m => if h : m < D then f ⟨m, h⟩ else false) (finVecToWord x) =
        scramblerFunc k (fun m => if h : m < D then f ⟨m, h⟩ else false) (finVecToWord y)).card : ℚ) ≤
      (2 : ℚ) ^ D / (2 : ℚ) ^ (n + 4) := by
  let ext : (Fin D → Bool) → Oracle := fun f m => if h : m < D then f ⟨m, h⟩ else false
  let L := scrambleOutLen n
  have hpair : ∀ (x y : Fin n → Bool), x ≠ y →
      (Finset.univ.filter fun f : Fin D → Bool =>
        scramblerFunc k (ext f) (finVecToWord x) = scramblerFunc k (ext f) (finVecToWord y)).card *
        2 ^ L ≤ 2 ^ D := by
    intro x y hxy
    let S := Finset.univ.filter fun f : Fin D → Bool =>
      scramblerFunc k (ext f) (finVecToWord x) = scramblerFunc k (ext f) (finVecToWord y)
    let wx := finVecToWord x; let wy := finVecToWord y
    let fill : (Fin D → Bool) × (Fin (scrambleOutLen wx.length) → Bool) → (Fin D → Bool) :=
      fun ⟨f, w⟩ => patchBlockFin k D wx f w
    have hcard : (S ×ˢ (Finset.univ : Finset (Fin (scrambleOutLen wx.length) → Bool))).card ≤
        (Finset.univ : Finset (Fin D → Bool)).card := by
      refine Finset.card_le_card_of_injOn fill (fun _ _ => Finset.mem_univ _) ?_
      intro ⟨f₁, w₁⟩ h1 ⟨f₂, w₂⟩ h2 heq
      have h1' : f₁ ∈ S := (Finset.mem_product.mp h1).1
      have h2' : f₂ ∈ S := (Finset.mem_product.mp h2).1
      dsimp only [fill] at heq
      have hw : w₁ = w₂ := by
        funext i
        have hlt := hD wx ⟨i.val, by simpa [wx] using i.isLt⟩ (by simp [wx])
        have hbit := congrFun heq ⟨wordToNat (scrambleTag k wx i.val), hlt⟩
        rwa [patchBlockFin_at k D wx f₁ w₁ i hlt, patchBlockFin_at k D wx f₂ w₂ i hlt] at hbit
      subst hw
      have hout : ∀ idx : Fin D, (∀ i : Fin (scrambleOutLen wx.length),
          wordToNat (scrambleTag k wx i.val) ≠ idx.val) → f₁ idx = f₂ idx := by
        intro idx hne; have hbit := congrFun heq idx
        rwa [patchBlockFin_outside k D wx f₁ w₁ idx hne,
             patchBlockFin_outside k D wx f₂ w₁ idx hne] at hbit
      have hf : f₁ = f₂ := by
        funext idx
        by_cases hhit : ∃ i : Fin (scrambleOutLen wx.length),
            wordToNat (scrambleTag k wx i.val) = idx.val
        · rcases hhit with ⟨i, hidx⟩
          have hc : ∀ f ∈ S, f idx = f ⟨wordToNat (scrambleTag k wy i.val),
              hD wy ⟨i.val, by simpa [wx] using i.isLt⟩ (by simp [wy])⟩ := by
            intro f hf
            have hget := congrArg (fun u : Word => u[i.val]?) (Finset.mem_filter.mp hf).2
            have hlt1 := hD wx ⟨i.val, by simpa [wx] using i.isLt⟩ (by simp [wx])
            have hlt2 := hD wy ⟨i.val, by simpa [wx] using i.isLt⟩ (by simp [wy])
            have hi_lt : i.val < scrambleOutLen n := by simpa [wx] using i.isLt
            have heqIdx : (⟨wordToNat (scrambleTag k wx i.val), hlt1⟩ : Fin D) = idx := Fin.ext hidx
            simpa [scramblerFunc, ext, evalOracleWord, wx, wy, hlt1, hlt2, hi_lt, heqIdx] using hget
          rw [hc f₁ h1', hc f₂ h2']
          exact hout _ fun j hj => hxy (finVecToWord_injective
            (scrambleTag_injective (wordToNat_injective hj)).2.1)
        · push Not at hhit; exact hout idx hhit
      rw [hf]
    simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, wx, L] using hcard
  let bad := Finset.univ.filter fun f : Fin D → Bool =>
    ∃ x y : Fin n → Bool, x ≠ y ∧ scramblerFunc k (ext f) (finVecToWord x) = scramblerFunc k (ext f) (finVecToWord y)
  have hsub : bad ⊆ ((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).biUnion fun p =>
      if p.1 ≠ p.2 then Finset.univ.filter fun f =>
        scramblerFunc k (ext f) (finVecToWord p.1) = scramblerFunc k (ext f) (finVecToWord p.2) else ∅ := by
    intro f hf; rcases (Finset.mem_filter.mp hf).2 with ⟨x, y, hxy, hsc⟩
    exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, by simp [hxy, hsc]⟩
  have hnat : bad.card * 2 ^ L ≤ 2 ^ (2 * n) * 2 ^ D := by
    calc bad.card * 2 ^ L
        ≤ (((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).sum fun p =>
            (if p.1 ≠ p.2 then Finset.univ.filter fun f =>
              scramblerFunc k (ext f) (finVecToWord p.1) = scramblerFunc k (ext f) (finVecToWord p.2)
            else ∅).card) * 2 ^ L :=
          Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
      _ = ((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).sum fun p =>
            (if p.1 ≠ p.2 then Finset.univ.filter fun f =>
              scramblerFunc k (ext f) (finVecToWord p.1) = scramblerFunc k (ext f) (finVecToWord p.2)
            else ∅).card * 2 ^ L := Finset.sum_mul _ _ _
      _ ≤ ((Finset.univ : Finset (Fin n → Bool)) ×ˢ Finset.univ).sum fun _ => 2 ^ D :=
          Finset.sum_le_sum fun p _ => by split_ifs with hne; exact hpair p.1 p.2 hne; simp
      _ = 2 ^ (2 * n) * 2 ^ D := by
          simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_pi,
            Fintype.card_bool, Fintype.card_fin, smul_eq_mul, Finset.prod_const]
          rw [← Nat.pow_add, show n + n = 2 * n by omega]
  have hpowL : 2 ^ (2 * n) * 2 ^ (n + 4) ≤ 2 ^ L := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [L, scrambleOutLen]; omega)
  have hnat2 : bad.card * 2 ^ (n + 4) ≤ 2 ^ D :=
    Nat.le_of_mul_le_mul_right (calc bad.card * 2 ^ (n + 4) * 2 ^ (2 * n)
        = bad.card * (2 ^ (2 * n) * 2 ^ (n + 4)) := by ring
      _ ≤ bad.card * 2 ^ L := Nat.mul_le_mul_left _ hpowL
      _ ≤ 2 ^ (2 * n) * 2 ^ D := hnat
      _ = 2 ^ D * 2 ^ (2 * n) := by ring) (by positivity)
  have hrat : (bad.card : ℚ) * (2 : ℚ) ^ (n + 4) ≤ (2 : ℚ) ^ D := by exact_mod_cast hnat2
  rwa [le_div_iff₀ (by positivity)]

/-- **Finite-Segment Non-Compression & Uninvertibility (`kmr89_random_oracle_uninvertible`):**
For any tag `k`, target word `x`, input `r`, clocked oracle machine `M`, and horizon `D` covering
block `(k, x)`, the fraction of `D`-bit oracle prefixes for which `M` predicts `scramblerFunc k A x`
without querying any bit of block `(k, x)` is at most `1 / 2 ^ (scrambleOutLen x.length)`. -/
theorem kmr89_random_oracle_uninvertible (k D : Nat) (x r : Word) (M : OracleWProg)
    (hD : ∀ i : Fin (scrambleOutLen x.length), wordToNat (scrambleTag k x i.val) < D) :
    let ext : (Fin D → Bool) → Oracle := fun f m => if h : m < D then f ⟨m, h⟩ else false
    ((Finset.univ.filter fun f : Fin D → Bool =>
      (M.run (ext f) r).queries.all (fun q => !isBlockQuery k x q) = true ∧
      M.eval (ext f) r = scramblerFunc k (ext f) x).card : ℚ) / (2 : ℚ) ^ D ≤
      1 / (2 : ℚ) ^ (scrambleOutLen x.length) := by
  intro ext
  let L := scrambleOutLen x.length
  let S := Finset.univ.filter fun f : Fin D → Bool =>
    (M.run (ext f) r).queries.all (fun q => !isBlockQuery k x q) = true ∧
    M.eval (ext f) r = scramblerFunc k (ext f) x
  let fill : (Fin D → Bool) × (Fin L → Bool) → (Fin D → Bool) :=
    fun ⟨f, w⟩ => patchBlockFin k D x f w
  have hcard : S.card * 2 ^ L ≤ 2 ^ D := by
    have hc : (S ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
        (Finset.univ : Finset (Fin D → Bool)).card := by
      refine Finset.card_le_card_of_injOn fill (fun _ _ => Finset.mem_univ _) ?_
      intro ⟨f₁, w₁⟩ h1 ⟨f₂, w₂⟩ h2 heq
      have h1' : f₁ ∈ S := (Finset.mem_product.mp h1).1
      have h2' : f₂ ∈ S := (Finset.mem_product.mp h2).1
      dsimp only [fill] at heq
      have hw : w₁ = w₂ := by
        funext i
        have hbit := congrFun heq ⟨wordToNat (scrambleTag k x i.val), hD i⟩
        rwa [patchBlockFin_at k D x f₁ w₁ i (hD i), patchBlockFin_at k D x f₂ w₂ i (hD i)] at hbit
      subst hw
      have hagree12 : ∀ q : Word, isBlockQuery k x q = false →
          evalOracleWord (ext f₁) q = evalOracleWord (ext f₂) q := by
        intro q hq
        rw [ext_patchBlockFin_agree_outside k D x f₁ w₁ q hq, heq,
            ← ext_patchBlockFin_agree_outside k D x f₂ w₁ q hq]
      have hrun : M.run (ext f₁) r = M.run (ext f₂) r :=
        ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k x) hagree12 (M.clock r.length)).1
          M.expr [r]).2 (Finset.mem_filter.mp h1').2.1
      have hscr : scramblerFunc k (ext f₁) x = scramblerFunc k (ext f₂) x := by
        rw [← (Finset.mem_filter.mp h1').2.2, ← (Finset.mem_filter.mp h2').2.2]
        exact congrArg EvalRes.val hrun
      have hf : f₁ = f₂ := by
        funext idx
        by_cases hhit : ∃ i : Fin L, wordToNat (scrambleTag k x i.val) = idx.val
        · rcases hhit with ⟨i, hidx⟩
          have hget := congrArg (fun u : Word => u[i.val]?) hscr
          have hfin : (⟨wordToNat (scrambleTag k x i.val), hD i⟩ : Fin D) = idx := Fin.ext hidx
          have hi : i.val < scrambleOutLen x.length := i.isLt
          simpa [scramblerFunc, ext, evalOracleWord, hD i, hi, hfin] using hget
        · push Not at hhit
          have hbit := congrFun heq idx
          rwa [patchBlockFin_outside k D x f₁ w₁ idx hhit,
               patchBlockFin_outside k D x f₂ w₁ idx hhit] at hbit
      rw [hf]
    simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hc
  have hrat : (S.card : ℚ) * (2 : ℚ) ^ L ≤ (2 : ℚ) ^ D := by exact_mod_cast hcard
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end PNP.KMR89RandomOracleAndScramblerCore
