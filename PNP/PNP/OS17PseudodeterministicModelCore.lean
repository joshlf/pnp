/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PippengerFischerTLogTCircuitTheorem

/-!
# Pseudodeterministic Search Algorithms, Exact Finite-Randomness Counting, and Amplification

This module is the first of four modules formalizing Igor C. Oliveira and Rahul Santhanam,
*Pseudodeterministic Constructions in Subexponential Time*, in *Proceedings of the 49th Annual ACM
SIGACT Symposium on Theory of Computing (STOC '17)*, pp. 619–631, ACM, 2017
(`doi:10.1145/3055399.3055500`).

It establishes the finite-randomness computational model and exact pure-`ℕ`/`ℚ` probability theory
used throughout the win-win construction:

1. **Exact Binary String Bijections (`bitsToNat`, `natToBits`, `finToBits`, `finPowToVec`):**
   Computable MSB-first bijections between `Fin (2 ^ n)`, `Fin n → Bool`, and fixed-length bit
   strings `List Bool`, with proved round-trip identities so uniform counting over `Fin (2 ^ r)`
   interoperates seamlessly with Boolean-vector generators and lexicographic order.
2. **Dense Properties, Multi-Tape `DTIME`/`P` Checkers, and Search Programs (`IsDenseProperty`,
   `IsDTimeCheckable`, `IsPCheckable`, `DetSearchProg`, `RandSearchProg`):**
   Formalizes `num/den`-dense string properties, concrete multi-tape Turing-machine checkers backed
   by `PNP.PippengerFischerObliviousTMCore.MultiTapeTM` (automatically compiling to `O(T log T)`
   Boolean circuits via `PNP.PippengerFischerTLogTCircuitTheorem.pippenger_fischer_time_family`),
   explicit polynomial and subexponential (`2^{n^{1/k}}`) time bounds in pure `ℕ`, deterministic
   and finite-randomness search programs, and canonical hitting-set generators
   (`HittingSetGen`, `IsCanonicalHittingSetGen`, `IsDTimeHittingSetGen`, `hsgSearchProg`).
3. **Pseudodeterminism, Zero-Error Pseudodeterminism, and Canonical Uniqueness:**
   Defines exact `ℚ`-valued output probabilities over `Fin (2 ^ r)` (`outputProb`), two-sided
   pseudodeterminism (`IsPseudoDetAt`), zero-error pseudodeterminism (`IsZeroErrorPseudoDetAt`),
   deterministic-to-zero-error embedding (`det_to_zeroErrorPseudoDet`), and exact uniqueness of the
   canonical output (`canonical_output_unique`, `isPseudoDetAt_unique`).
4. **Pure-`ℕ`/`ℚ` Majority-Vote and Zero-Error Amplification (`majorityAmplify`,
   `majorityAmplify_chernoff_bound`, `majorityAmplify_exp_bound`, `zeroErrorAmplify_bound`):**
   Proves without any `MeasureTheory` or `Real` analysis that repeating a `≥ 2/3`-correct
   pseudodeterministic algorithm `t` independent times and returning the strict majority preserves
   the exact same canonical output `y` with error at most `(17 / 18) ^ t` (via an exact rational
   Chernoff moment-generating tilt `w = 9 / 4 = (3 / 2) ^ 2`), giving error `≤ 2 ^ (-k)` for
   `t = 13 * k`. For zero-error algorithms, taking the first non-`none` output across `t` trials
   preserves zero error and boosts success to `≥ 1 - (1 / 3) ^ t`.
-/

set_option autoImplicit false

namespace PNP.OS17PseudodeterministicModelCore

open scoped BigOperators
open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerTLogTCircuitTheorem

/-! ## Section 1: Binary String Bijections and Vector Conversions -/

section BitCodecs

/-- MSB-first natural value of a binary string `List Bool`. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs

/-- MSB-first `n`-bit binary encoding of a natural number `k` (modulo `2 ^ n`). -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, k => ((k / 2 ^ n) % 2 == 1) :: natToBits n (k % 2 ^ n)

/-- `natToBits n k` always has exact length `n`. -/
@[simp] theorem natToBits_length : ∀ (n k : Nat), (natToBits n k).length = n
  | 0, _ => rfl
  | n + 1, k => by simp [natToBits, natToBits_length n]

/-- Every binary string `xs` decodes to a natural number strictly below `2 ^ xs.length`. -/
theorem bitsToNat_lt_two_pow : ∀ xs : List Bool, bitsToNat xs < 2 ^ xs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt_two_pow bs
      simp only [bitsToNat, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

/-- Decoding `natToBits n k` recovers `k % 2 ^ n`. -/
theorem bitsToNat_natToBits : ∀ (n k : Nat), bitsToNat (natToBits n k) = k % 2 ^ n
  | 0, k => by simp [natToBits, bitsToNat, Nat.mod_one]
  | n + 1, k => by
      have ih := bitsToNat_natToBits n (k % 2 ^ n)
      simp only [natToBits, bitsToNat, natToBits_length, ih]
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hrem_mod : (k % 2 ^ n) % 2 ^ n = k % 2 ^ n := Nat.mod_eq_of_lt (Nat.mod_lt k hpos)
      rw [hrem_mod, pow_succ, Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ n) with h | h <;> simp [h, mul_comm, add_comm]

/-- Decoding `natToBits n k` recovers `k` exactly whenever `k < 2 ^ n`. -/
theorem bitsToNat_natToBits_of_lt {n k : Nat} (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hk]

/-- Re-encoding `bitsToNat xs` at width `xs.length` recovers `xs` identically. -/
theorem natToBits_bitsToNat : ∀ xs : List Bool, natToBits xs.length (bitsToNat xs) = xs
  | [] => rfl
  | b :: bs => by
      have hlt : bitsToNat bs < 2 ^ bs.length := bitsToNat_lt_two_pow bs
      have hpos : 0 < 2 ^ bs.length := Nat.two_pow_pos bs.length
      simp only [List.length_cons, bitsToNat, natToBits]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        have hdiv : bitsToNat bs / 2 ^ bs.length = 0 := Nat.div_eq_of_lt hlt
        have hmod : bitsToNat bs % 2 ^ bs.length = bitsToNat bs := Nat.mod_eq_of_lt hlt
        simp [hdiv, hmod, natToBits_bitsToNat bs]
      · simp only [↓reduceIte, one_mul]
        have hdiv : (2 ^ bs.length + bitsToNat bs) / 2 ^ bs.length = 1 := by
          rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hlt]
        have hmod : (2 ^ bs.length + bitsToNat bs) % 2 ^ bs.length = bitsToNat bs := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        simp [hdiv, hmod, natToBits_bitsToNat bs]

/-- Equal-length binary strings with the same `bitsToNat` value are identical. -/
theorem bitsToNat_injective_of_length_eq {x y : List Bool} (hlen : x.length = y.length)
    (h : bitsToNat x = bitsToNat y) : x = y := by
  have hx := natToBits_bitsToNat x
  have hy := natToBits_bitsToNat y
  rw [← hx, ← hy, hlen, h]

/-- Canonical MSB-first `n`-bit string corresponding to `idx : Fin (2 ^ n)`. -/
def finToBits (n : Nat) (idx : Fin (2 ^ n)) : List Bool :=
  natToBits n idx.val

/-- `finToBits n idx` always has exact length `n`. -/
@[simp] theorem finToBits_length (n : Nat) (idx : Fin (2 ^ n)) : (finToBits n idx).length = n :=
  natToBits_length n idx.val

/-- Decoding `finToBits n idx` recovers `idx.val`. -/
@[simp] theorem bitsToNat_finToBits (n : Nat) (idx : Fin (2 ^ n)) :
    bitsToNat (finToBits n idx) = idx.val :=
  bitsToNat_natToBits_of_lt idx.isLt

/-- `finToBits n` is injective on `Fin (2 ^ n)`. -/
theorem finToBits_injective (n : Nat) : Function.Injective (finToBits n) := by
  intro i j h
  apply Fin.ext
  have := congrArg bitsToNat h
  simpa using this

/-- Canonical inverse mapping an `n`-bit string `xs` to `Fin (2 ^ n)`. -/
def bitsToFin (n : Nat) (xs : List Bool) (h : xs.length = n) : Fin (2 ^ n) :=
  ⟨bitsToNat xs, h ▸ bitsToNat_lt_two_pow xs⟩

/-- `finToBits n (bitsToFin n xs h) = xs`. -/
@[simp] theorem finToBits_bitsToFin (n : Nat) (xs : List Bool) (h : xs.length = n) :
    finToBits n (bitsToFin n xs h) = xs := by
  subst h
  exact natToBits_bitsToNat xs

/-- Convert a Boolean vector `Fin n → Bool` into a `List Bool` of length `n`. -/
def vecToList {n : Nat} (v : Fin n → Bool) : List Bool :=
  List.ofFn v

/-- `vecToList v` has exact length `n`. -/
@[simp] theorem vecToList_length {n : Nat} (v : Fin n → Bool) : (vecToList v).length = n :=
  List.length_ofFn

/-- Convert a `List Bool` into a Boolean vector `Fin n → Bool` (padding out-of-range indices with
`false`). -/
def listToVec (n : Nat) (xs : List Bool) : Fin n → Bool :=
  fun i => xs.getD i.val false

/-- `listToVec n (vecToList v) = v`. -/
@[simp] theorem listToVec_vecToList {n : Nat} (v : Fin n → Bool) :
    listToVec n (vecToList v) = v := by
  funext i
  simp [listToVec, vecToList, List.getD_eq_getElem?_getD, i.isLt]

/-- `vecToList (listToVec n xs) = xs` whenever `xs.length = n`. -/
theorem vecToList_listToVec {n : Nat} {xs : List Bool} (h : xs.length = n) :
    vecToList (listToVec n xs) = xs := by
  apply List.ext_getElem
  · simp [vecToList, h]
  · intro i hi1 hi2
    simp only [vecToList, List.getElem_ofFn, listToVec, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Bijection converting a uniform seed `Fin (2 ^ r)` to a Boolean vector `Fin r → Bool`. -/
def finPowToVec {r : Nat} (ρ : Fin (2 ^ r)) : Fin r → Bool :=
  listToVec r (finToBits r ρ)

/-- Bijection converting a Boolean vector `Fin r → Bool` to a uniform seed `Fin (2 ^ r)`. -/
def vecToFinPow {r : Nat} (v : Fin r → Bool) : Fin (2 ^ r) :=
  bitsToFin r (vecToList v) (vecToList_length v)

/-- `finPowToVec (vecToFinPow v) = v`. -/
@[simp] theorem finPowToVec_vecToFinPow {r : Nat} (v : Fin r → Bool) :
    finPowToVec (vecToFinPow v) = v := by
  simp [finPowToVec, vecToFinPow]

/-- `vecToFinPow (finPowToVec ρ) = ρ`. -/
@[simp] theorem vecToFinPow_finPowToVec {r : Nat} (ρ : Fin (2 ^ r)) :
    vecToFinPow (finPowToVec ρ) = ρ := by
  apply Fin.ext
  change bitsToNat (vecToList (listToVec r (finToBits r ρ))) = ρ.val
  rw [vecToList_listToVec (finToBits_length r ρ), bitsToNat_finToBits]

/-- `finPowToVec` is a bijection between `Fin (2 ^ r)` and `Fin r → Bool`. -/
theorem finPowToVec_bijective (r : Nat) : Function.Bijective (@finPowToVec r) :=
  ⟨fun _ _ h => by simpa using congrArg vecToFinPow h,
   fun v => ⟨vecToFinPow v, finPowToVec_vecToFinPow v⟩⟩

end BitCodecs

/-! ## Section 2: Dense Properties, Time Bounds, Multi-Tape Checkers, and Search Programs -/

section SearchProblems

/-- A Boolean property of binary strings. -/
abbrev StringProp := List Bool → Bool

/-- Exact count of `n`-bit strings satisfying property `Q`. -/
def countSatisfying (Q : StringProp) (n : Nat) : Nat :=
  (Finset.univ.filter (fun idx : Fin (2 ^ n) => Q (finToBits n idx) = true)).card

/-- Exact rational density of property `Q` on `{0, 1}^n`. -/
def propDensity (Q : StringProp) (n : Nat) : ℚ :=
  (countSatisfying Q n : ℚ) / (2 ^ n : ℚ)

/-- `propDensity Q n` is nonnegative. -/
theorem propDensity_nonneg (Q : StringProp) (n : Nat) : 0 ≤ propDensity Q n := by
  unfold propDensity; positivity

/-- `propDensity Q n` is at most `1`. -/
theorem propDensity_le_one (Q : StringProp) (n : Nat) : propDensity Q n ≤ 1 := by
  unfold propDensity countSatisfying
  have hle : (Finset.univ.filter (fun idx : Fin (2 ^ n) => Q (finToBits n idx) = true)).card ≤
      2 ^ n := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ n))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hle

/-- Property `Q` has density at least `num n / den n` on every input length `n`. -/
def IsDenseProperty (Q : StringProp) (num den : Nat → Nat) : Prop :=
  ∀ n : Nat, 0 < den n ∧ num n * 2 ^ n ≤ den n * countSatisfying Q n

/-- Property `Q` has density at least `num n / den n` on every input length `n ≥ n₀`. -/
def IsDensePropertyFrom (Q : StringProp) (n₀ : Nat) (num den : Nat → Nat) : Prop :=
  ∀ n : Nat, n₀ ≤ n → 0 < den n ∧ num n * 2 ^ n ≤ den n * countSatisfying Q n

/-- Every everywhere-dense property is dense from any threshold `n₀`. -/
theorem isDenseProperty_to_from {Q : StringProp} {num den : Nat → Nat}
    (h : IsDenseProperty Q num den) (n₀ : Nat) : IsDensePropertyFrom Q n₀ num den :=
  fun n _ => h n

/-- Rational formulation of `IsDensePropertyFrom`: for `n ≥ n₀`, `num n / den n ≤ propDensity Q n`. -/
theorem isDensePropertyFrom_iff_rat {Q : StringProp} {n₀ : Nat} {num den : Nat → Nat} :
    IsDensePropertyFrom Q n₀ num den ↔
      ∀ n : Nat, n₀ ≤ n → 0 < den n ∧ (num n : ℚ) / (den n : ℚ) ≤ propDensity Q n := by
  constructor
  · intro h n hn
    obtain ⟨hden, hle⟩ := h n hn
    refine ⟨hden, ?_⟩
    unfold propDensity
    have hdenq : (0 : ℚ) < (den n : ℚ) := by exact_mod_cast hden
    have hpowq : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    rw [div_le_div_iff₀ hdenq hpowq]
    have hq : (num n : ℚ) * (2 ^ n : ℚ) ≤ (den n : ℚ) * (countSatisfying Q n : ℚ) := by
      exact_mod_cast hle
    linarith
  · intro h n hn
    obtain ⟨hden, hle⟩ := h n hn
    refine ⟨hden, ?_⟩
    unfold propDensity at hle
    have hdenq : (0 : ℚ) < (den n : ℚ) := by exact_mod_cast hden
    have hpowq : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    rw [div_le_div_iff₀ hdenq hpowq] at hle
    have hq : ((num n * 2 ^ n : Nat) : ℚ) ≤ ((den n * countSatisfying Q n : Nat) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq

/-- Any dense property with positive numerator at length `n` admits an explicit `n`-bit witness. -/
theorem exists_witness_of_dense {Q : StringProp} {n₀ n : Nat} {num den : Nat → Nat}
    (h : IsDensePropertyFrom Q n₀ num den) (hn : n₀ ≤ n) (hnum : 0 < num n) :
    ∃ y : List Bool, y.length = n ∧ Q y = true := by
  obtain ⟨_, hle⟩ := h n hn
  have hpos_lhs : 0 < num n * 2 ^ n := Nat.mul_pos hnum (Nat.two_pow_pos n)
  have hcnt_pos : 0 < countSatisfying Q n := by
    by_contra h0
    have hz : countSatisfying Q n = 0 := by omega
    rw [hz, mul_zero] at hle
    omega
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hcnt_pos
  exact ⟨finToBits n idx, finToBits_length n idx, (Finset.mem_filter.mp hidx).2⟩

/-- Inverse-polynomial density `≥ 1 / (n + 1) ^ c` for all `n`. -/
def IsInvPolyDense (Q : StringProp) (c : Nat) : Prop :=
  IsDenseProperty Q (fun _ => 1) (fun n => (n + 1) ^ c)

/-- Inverse-polynomial density `≥ 1 / (n + 1) ^ c` for all `n ≥ n₀`. -/
def IsInvPolyDenseFrom (Q : StringProp) (n₀ c : Nat) : Prop :=
  IsDensePropertyFrom Q n₀ (fun _ => 1) (fun n => (n + 1) ^ c)

/-- Polynomial resource growth bound: `∃ c d, ∀ n, T n ≤ c * (n + 1) ^ d + c`. -/
def IsPolyBound (T : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, T n ≤ c * (n + 1) ^ d + c

/-- Pure-`ℕ` subexponential time bound `T n ≤ 2 ^ (n ^ (1 / k))` for all sufficiently large `n`:
there exists `n₀` such that for all `n ≥ n₀`, some exponent `e` satisfies `e ^ k ≤ n` and
`T n ≤ 2 ^ e`. -/
def IsSubexpTimeBound (k : Nat) (T : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ e : Nat, e ^ k ≤ n ∧ T n ≤ 2 ^ e

private theorem sq_le_two_pow_of_four_le : ∀ q : Nat, 4 ≤ q → q ^ 2 ≤ 2 ^ q
  | 0, h | 1, h | 2, h | 3, h => absurd h (by omega)
  | 4, _ => by decide
  | q + 5, _ => by
      have ih := sq_le_two_pow_of_four_le (q + 4) (by omega)
      have hsq : (q + 5) ^ 2 ≤ 2 * (q + 4) ^ 2 := by nlinarith
      have hpow : 2 ^ (q + 5) = 2 ^ (q + 4) * 2 := pow_succ 2 (q + 4)
      nlinarith

/-- Explicit pure-`ℕ` polynomial-vs-exponential bound: for every `r` and every `m ≥ 4 * (r + 1) ^ 2`,
`m ^ (r + 1) ≤ 2 ^ m`. -/
theorem pow_succ_le_two_pow (r m : Nat) (hm : 4 * (r + 1) ^ 2 ≤ m) : m ^ (r + 1) ≤ 2 ^ m := by
  set q := m / (r + 1)
  have hq_ge : 4 * (r + 1) ≤ q := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos r)]
    have : 4 * (r + 1) * (r + 1) = 4 * (r + 1) ^ 2 := by ring
    nlinarith
  have hm_le : m ≤ (r + 1) * (q + 1) := by
    have h1 : (r + 1) * q + m % (r + 1) = m := Nat.div_add_mod m (r + 1)
    have h2 : m % (r + 1) < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
    have h3 : (r + 1) * q + (r + 1) = (r + 1) * (q + 1) := by ring
    omega
  have hq2 : q ^ 2 ≤ 2 ^ q := sq_le_two_pow_of_four_le q (by omega)
  have hle : (r + 1) * (q + 1) ≤ q ^ 2 := by nlinarith
  have hm_pow : m ≤ 2 ^ q := le_trans hm_le (le_trans hle hq2)
  have h2 := Nat.pow_le_pow_left hm_pow (r + 1)
  rw [← pow_mul] at h2
  have h3 : q * (r + 1) ≤ m := Nat.div_mul_le_self m (r + 1)
  exact le_trans h2 (Nat.pow_le_pow_right (by omega) h3)

/-- Pure-`ℕ` polynomial-vs-exponential domination: for every degree `d`, `m ^ d ≤ 2 ^ m` holds for
all sufficiently large `m`. -/
theorem pow_le_two_pow_eventually (d : Nat) : ∃ B : Nat, ∀ m : Nat, B ≤ m → m ^ d ≤ 2 ^ m := by
  cases d with
  | zero => exact ⟨0, fun m _ => by simp [Nat.one_le_two_pow]⟩
  | succ r => exact ⟨4 * (r + 1) ^ 2, fun m hm => pow_succ_le_two_pow r m hm⟩

/-- Every polynomial time bound is eventually bounded by `2 ^ (n ^ (1 / k))` for every `k ≥ 1`. -/
theorem polyBound_implies_subexpTimeBound {T : Nat → Nat} (hT : IsPolyBound T) {k : Nat}
    (hk : 1 ≤ k) : IsSubexpTimeBound k T := by
  obtain ⟨c, d, hcd⟩ := hT
  let r := 2 * (k * d)
  let E₀ := max (4 * (r + 1) ^ 2) (max (2 * c + 1) 4)
  refine ⟨E₀ ^ k, fun n hn => ?_⟩
  have hex : ∃ m : Nat, n < (m + 1) ^ k := by
    refine ⟨n, ?_⟩
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos n) hk
  classical
  let e := Nat.find hex
  have he_lt : n < (e + 1) ^ k := Nat.find_spec hex
  have he_ge : E₀ ≤ e := by
    by_contra hlt
    push Not at hlt
    have h1 : e + 1 ≤ E₀ := hlt
    have h2 : (e + 1) ^ k ≤ E₀ ^ k := Nat.pow_le_pow_left h1 k
    omega
  have he_pow_le : e ^ k ≤ n := by
    have he_pos : 0 < e := lt_of_lt_of_le (by dsimp only [E₀]; omega) he_ge
    have hprev := Nat.find_min hex (Nat.sub_lt he_pos Nat.one_pos)
    have heq : e - 1 + 1 = e := Nat.sub_add_cancel he_pos
    rw [heq] at hprev
    omega
  refine ⟨e, he_pow_le, ?_⟩
  have h1 : T n ≤ c * (n + 1) ^ d + c := hcd n
  have h2 : n + 1 ≤ (e + 1) ^ k := he_lt
  have h3 : e + 1 ≤ 2 * e := by dsimp only [E₀] at he_ge; omega
  have h4 : n + 1 ≤ (2 * e) ^ k := le_trans h2 (Nat.pow_le_pow_left h3 k)
  have h5 : (n + 1) ^ d ≤ (2 * e) ^ (k * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h4 d
  have h6 : (2 * e) ^ (k * d) = 2 ^ (k * d) * e ^ (k * d) := mul_pow 2 e (k * d)
  have h7 : c * (n + 1) ^ d + c ≤ (2 * c) * (2 * e) ^ (k * d) := by
    have hpos : 1 ≤ (2 * e) ^ (k * d) :=
      Nat.one_le_pow _ _ (by dsimp only [E₀] at he_ge; omega)
    have hmul : c * (n + 1) ^ d ≤ c * (2 * e) ^ (k * d) := Nat.mul_le_mul_left c h5
    have hmul2 : c ≤ c * (2 * e) ^ (k * d) := Nat.le_mul_of_pos_right c hpos
    calc c * (n + 1) ^ d + c
        ≤ c * (2 * e) ^ (k * d) + c * (2 * e) ^ (k * d) := Nat.add_le_add hmul hmul2
      _ = (2 * c) * (2 * e) ^ (k * d) := by ring
  have h8 : 2 * c ≤ e := by dsimp only [E₀] at he_ge; omega
  have h9 : 2 ^ (k * d) ≤ e ^ (k * d) :=
    Nat.pow_le_pow_left (by dsimp only [E₀] at he_ge; omega) (k * d)
  have h10 : (2 * c) * (2 * e) ^ (k * d) ≤ e ^ (r + 1) := by
    rw [h6]
    have hmul : (2 * c) * (2 ^ (k * d) * e ^ (k * d)) ≤ e * (e ^ (k * d) * e ^ (k * d)) := by
      gcongr
    calc (2 * c) * (2 ^ (k * d) * e ^ (k * d))
        ≤ e * (e ^ (k * d) * e ^ (k * d)) := hmul
      _ = e ^ (r + 1) := by dsimp only [r]; ring
  have h11 : e ^ (r + 1) ≤ 2 ^ e :=
    pow_succ_le_two_pow r e (le_trans (le_max_left _ _) he_ge)
  exact le_trans h1 (le_trans h7 (le_trans h10 h11))

/-- Property `Q` is decidable in deterministic time `O((n + 1)^c)` by a concrete finite-state
multi-tape Turing machine (`MultiTapeTM`). -/
def IsDTimeCheckable (c : Nat) (Q : StringProp) : Prop :=
  ∃ (k C : Nat) (QState Γ : Type) (_ : Fintype QState) (_ : DecidableEq QState)
    (_ : Fintype Γ) (_ : DecidableEq Γ) (M : MultiTapeTM k QState Γ),
    ∀ x : List Bool, Q x = M.accepts x (C * (x.length + 1) ^ c + C)

/-- Property `Q` is decidable in deterministic polynomial time (`P`-checkable) by a concrete
multi-tape Turing machine. -/
def IsPCheckable (Q : StringProp) : Prop :=
  ∃ c : Nat, IsDTimeCheckable c Q

/-- Every `DTIME(O(n^c))`-checkable property is `P`-checkable. -/
theorem isDTimeCheckable_implies_isPCheckable {c : Nat} {Q : StringProp}
    (h : IsDTimeCheckable c Q) : IsPCheckable Q :=
  ⟨c, h⟩

/-- Oracle-free evaluation of a pure Boolean `OracleCircuit.Circuit` under the constant-`false`
oracle. -/
def evalPureCircuit (C : Circuit) (x : List Bool) : Bool :=
  OracleCircuit.evaluate (fun _ => false) C x

/-- **Pippenger–Fischer Circuit Compilation for `IsDTimeCheckable`:**
Every `DTIME(O(n^c))`-checkable property `Q` is computed on every input length `n` by a well-formed
pure Boolean circuit of size at most `K * (n + 1) ^ (c + 1) + K` (in fact `O(n^c log n)`). -/
theorem isDTimeCheckable_has_circuits {c : Nat} {Q : StringProp} (h : IsDTimeCheckable c Q) :
    ∃ K : Nat, ∀ n : Nat, ∃ C : Circuit,
      C.WellFormed ∧ C.varCount = n ∧ C.gates.length ≤ K * (n + 1) ^ (c + 1) + K ∧
        ∀ x : List Bool, x.length = n → evalPureCircuit C x = Q x := by
  obtain ⟨k, C0, QState, Γ, hQ, hdQ, hΓ, hdΓ, M, hM⟩ := h
  let T : Nat → Nat := fun n => C0 * (n + 1) ^ c + C0
  let B := pfCircuitConst k QState Γ
  refine ⟨B * ((2 * C0 + 1) * (2 * C0 + c + 2) + 1), fun n => ?_⟩
  obtain ⟨circ, hwf, hvc, hsz, hev⟩ := pippenger_fischer_time_family M T Q hM n
  refine ⟨circ, hwf, hvc, ?_, fun x hx => hev (fun _ => false) x hx⟩
  have hT_le : T n ≤ (2 * C0 + 1) * (n + 1) ^ c := by
    dsimp only [T]
    have hpow : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (Nat.succ_pos n)
    nlinarith
  have hlog_le : Nat.log 2 (T n) + 1 ≤ (2 * C0 + c + 2) * (n + 1) := by
    have h2 : (2 * C0 + 1) * (n + 1) ^ c < 2 ^ ((2 * C0 + c + 1) * (n + 1)) := by
      have ha : 2 * C0 + 1 < 2 ^ (2 * C0 + 1) := Nat.lt_two_pow_self
      have hb : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have hbc : (n + 1) ^ c ≤ 2 ^ (c * (n + 1)) := by
        calc (n + 1) ^ c ≤ (2 ^ (n + 1)) ^ c := Nat.pow_le_pow_left (le_of_lt hb) c
          _ = 2 ^ (c * (n + 1)) := by rw [← pow_mul, mul_comm]
      have hmul : (2 * C0 + 1) * (n + 1) ^ c < 2 ^ (2 * C0 + 1) * 2 ^ (c * (n + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le ha hbc (Nat.pow_pos (by omega))
      rw [← pow_add] at hmul
      refine lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) ?_)
      nlinarith
    have hlt : Nat.log 2 (T n) < (2 * C0 + c + 1) * (n + 1) := by
      rcases Nat.eq_zero_or_pos (T n) with h0 | hpos
      · rw [h0]; simp
      · exact Nat.log_lt_of_lt_pow (Nat.ne_of_gt hpos) (lt_of_le_of_lt hT_le h2)
    nlinarith
  have hprod : T n * (Nat.log 2 (T n) + 1) + 1 ≤
      ((2 * C0 + 1) * (2 * C0 + c + 2) + 1) * (n + 1) ^ (c + 1) := by
    have hmul : T n * (Nat.log 2 (T n) + 1) ≤
        ((2 * C0 + 1) * (n + 1) ^ c) * ((2 * C0 + c + 2) * (n + 1)) :=
      Nat.mul_le_mul hT_le hlog_le
    have heq : ((2 * C0 + 1) * (n + 1) ^ c) * ((2 * C0 + c + 2) * (n + 1)) =
        ((2 * C0 + 1) * (2 * C0 + c + 2)) * (n + 1) ^ (c + 1) := by
      rw [pow_succ]; ring
    have hpow1 : 1 ≤ (n + 1) ^ (c + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [heq] at hmul
    nlinarith
  have hB : B * (T n * (Nat.log 2 (T n) + 1) + 1) ≤
      B * ((2 * C0 + 1) * (2 * C0 + c + 2) + 1) * (n + 1) ^ (c + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left B hprod
  exact le_trans hsz (le_trans hB (Nat.le_add_right _ _))

/-- A concrete deterministic search algorithm mapping input length `n` (representing `1^n`) to an
optional output string within time bound `timeBound n`. -/
structure DetSearchProg where
  -- Time bound as a function of the unary input length `n`.
  timeBound : Nat → Nat
  -- Deterministic output string (or `none` if no witness is produced).
  run : Nat → Option (List Bool)

/-- A concrete finite-randomness clocked search algorithm: on input length `n` and uniform random
seed `ρ ∈ Fin (2 ^ randBits n)`, produces `Option (List Bool)` within time `timeBound n`. -/
structure RandSearchProg where
  -- Number of uniform random coin flips used on input length `n`.
  randBits : Nat → Nat
  -- Time bound as a function of input length `n`.
  timeBound : Nat → Nat
  -- Deterministic evaluation given input length `n` and uniform random seed `ρ`.
  run : (n : Nat) → Fin (2 ^ randBits n) → Option (List Bool)

end SearchProblems

/-! ## Section 3: Pseudodeterminism, Canonical Uniqueness, and Hitting-Set Generators -/

section Pseudodeterminism

/-- Exact count of random seeds `ρ : Fin (2 ^ A.randBits n)` on which `A.run n ρ = some y`. -/
def outputCount (A : RandSearchProg) (n : Nat) (y : List Bool) : Nat :=
  (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y)).card

/-- Exact rational probability that `A` outputs `some y` on input length `n`. -/
def outputProb (A : RandSearchProg) (n : Nat) (y : List Bool) : ℚ :=
  (outputCount A n y : ℚ) / (2 ^ A.randBits n : ℚ)

/-- `outputProb` is always nonnegative. -/
theorem outputProb_nonneg (A : RandSearchProg) (n : Nat) (y : List Bool) :
    0 ≤ outputProb A n y := by
  unfold outputProb; positivity

/-- `outputProb` is always at most `1`. -/
theorem outputProb_le_one (A : RandSearchProg) (n : Nat) (y : List Bool) :
    outputProb A n y ≤ 1 := by
  unfold outputProb outputCount
  have hle : (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y)).card ≤
      2 ^ A.randBits n := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ A.randBits n))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ A.randBits n := by simp
  have hpos : (0 : ℚ) < (2 ^ A.randBits n : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hle

/-- **Uniqueness of the Canonical Output:** If two strings `y₁` and `y₂` each occur with probability
strictly greater than `1 / 2`, then `y₁ = y₂`. -/
theorem canonical_output_unique (A : RandSearchProg) (n : Nat) (y₁ y₂ : List Bool)
    (h1 : (1 : ℚ) / 2 < outputProb A n y₁) (h2 : (1 : ℚ) / 2 < outputProb A n y₂) :
    y₁ = y₂ := by
  by_contra hne
  let s₁ := Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y₁)
  let s₂ := Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y₂)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro ρ hρ1 hρ2
    have e1 := (Finset.mem_filter.mp hρ1).2
    have e2 := (Finset.mem_filter.mp hρ2).2
    rw [e1] at e2
    exact hne (Option.some.inj e2)
  have hsum_le : s₁.card + s₂.card ≤ 2 ^ A.randBits n := by
    calc s₁.card + s₂.card = (s₁ ∪ s₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (2 ^ A.randBits n))).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ A.randBits n := by simp
  have hpos : (0 : ℚ) < (2 ^ A.randBits n : ℚ) := by positivity
  unfold outputProb outputCount at h1 h2
  have h1' : (2 ^ A.randBits n : ℚ) < 2 * (s₁.card : ℚ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos] at h1
    linarith
  have h2' : (2 ^ A.randBits n : ℚ) < 2 * (s₂.card : ℚ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos] at h2
    linarith
  have hsum_q : (s₁.card : ℚ) + (s₂.card : ℚ) ≤ (2 ^ A.randBits n : ℚ) := by
    exact_mod_cast hsum_le
  linarith

/-- Algorithm `A` solves property `Q` **pseudodeterministically** at length `n` with canonical
output `y`: `Q y = true`, `y.length = n`, and at least `2 / 3` of all random seeds output
`some y`. -/
def IsPseudoDetAt (A : RandSearchProg) (Q : StringProp) (n : Nat) (y : List Bool) : Prop :=
  Q y = true ∧ y.length = n ∧ (2 : ℚ) / 3 ≤ outputProb A n y

/-- Algorithm `A` solves property `Q` **zero-error pseudodeterministically** at length `n` with
canonical output `y`: it outputs `some y` with probability `≥ 2 / 3` and NEVER outputs any
`some z` with `z ≠ y` (all remaining seeds output `none`). -/
def IsZeroErrorPseudoDetAt (A : RandSearchProg) (Q : StringProp) (n : Nat) (y : List Bool) : Prop :=
  IsPseudoDetAt A Q n y ∧
    ∀ (ρ : Fin (2 ^ A.randBits n)) (z : List Bool), A.run n ρ = some z → z = y

/-- A zero-error pseudodeterministic algorithm never outputs a non-witness `z` (`Q z = false`). -/
theorem isZeroErrorPseudoDetAt_never_wrong {A : RandSearchProg} {Q : StringProp} {n : Nat}
    {y : List Bool} (h : IsZeroErrorPseudoDetAt A Q n y)
    (ρ : Fin (2 ^ A.randBits n)) (z : List Bool) (hz : A.run n ρ = some z) :
    Q z = true ∧ z.length = n ∧ z = y := by
  have heq := h.2 ρ z hz
  subst heq
  exact ⟨h.1.1, h.1.2.1, rfl⟩

/-- Uniqueness of the canonical output of any pseudodeterministic algorithm at length `n`. -/
theorem isPseudoDetAt_unique {A : RandSearchProg} {Q : StringProp} {n : Nat}
    {y₁ y₂ : List Bool} (h1 : IsPseudoDetAt A Q n y₁) (h2 : IsPseudoDetAt A Q n y₂) :
    y₁ = y₂ :=
  canonical_output_unique A n y₁ y₂ (by linarith [h1.2.2]) (by linarith [h2.2.2])

/-- Embed any deterministic search program `D` as a zero-randomness `RandSearchProg`. -/
def detToRandSearchProg (D : DetSearchProg) : RandSearchProg where
  randBits _ := 0
  timeBound := D.timeBound
  run n _ := D.run n

/-- A deterministic search program returning a valid `n`-bit witness `y` is automatically a
probability-`1` zero-error pseudodeterministic algorithm with canonical output `y`. -/
theorem det_to_zeroErrorPseudoDet (D : DetSearchProg) (Q : StringProp) (n : Nat)
    (y : List Bool) (hrun : D.run n = some y) (hQ : Q y = true) (hlen : y.length = n) :
    outputProb (detToRandSearchProg D) n y = 1 ∧
      IsZeroErrorPseudoDetAt (detToRandSearchProg D) Q n y := by
  have hcnt : outputCount (detToRandSearchProg D) n y = 1 := by
    unfold outputCount detToRandSearchProg
    simp [hrun]
    rfl
  have hprob : outputProb (detToRandSearchProg D) n y = 1 := by
    unfold outputProb
    rw [hcnt]
    simp [detToRandSearchProg]
  refine ⟨hprob, ⟨hQ, hlen, by rw [hprob]; norm_num⟩, fun _ z hz => ?_⟩
  simp only [detToRandSearchProg, hrun, Option.some.injEq] at hz
  exact hz.symm

/-- Almost-everywhere (`a.e.`) pseudodeterministic solver for property `Q`. -/
def SolvesPseudoDetAE (A : RandSearchProg) (Q : StringProp) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ y : List Bool, IsPseudoDetAt A Q n y

/-- Almost-everywhere (`a.e.`) zero-error pseudodeterministic solver for property `Q`. -/
def SolvesZeroErrorPseudoDetAE (A : RandSearchProg) (Q : StringProp) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ y : List Bool, IsZeroErrorPseudoDetAt A Q n y

/-- Infinitely-often (`i.o.`) zero-error pseudodeterministic solver for property `Q`. -/
def SolvesZeroErrorPseudoDetIO (A : RandSearchProg) (Q : StringProp) : Prop :=
  ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ∃ y : List Bool, IsZeroErrorPseudoDetAt A Q n y

/-- Infinitely-often (`i.o.`) deterministic canonical construction for property `Q`. -/
def SolvesDetIO (D : DetSearchProg) (Q : StringProp) : Prop :=
  ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ∃ y : List Bool,
    D.run n = some y ∧ Q y = true ∧ y.length = n

/-- Every `a.e.` zero-error pseudodeterministic solver is in particular an `i.o.` zero-error
pseudodeterministic solver. -/
theorem solvesZeroErrorPseudoDetAE_implies_IO {A : RandSearchProg} {Q : StringProp}
    (h : SolvesZeroErrorPseudoDetAE A Q) : SolvesZeroErrorPseudoDetIO A Q := by
  obtain ⟨n₀, hn₀⟩ := h
  intro N₀
  exact ⟨max n₀ N₀, le_max_right n₀ N₀, hn₀ (max n₀ N₀) (le_max_left n₀ N₀)⟩

/-- Every `i.o.` deterministic search solver embeds as an `i.o.` zero-error pseudodeterministic
solver with the exact same time bound. -/
theorem solvesDetIO_implies_zeroErrorPseudoDetIO {D : DetSearchProg} {Q : StringProp}
    (h : SolvesDetIO D Q) : SolvesZeroErrorPseudoDetIO (detToRandSearchProg D) Q := by
  intro N₀
  obtain ⟨n, hn, y, hrun, hQ, hlen⟩ := h N₀
  exact ⟨n, hn, y, (det_to_zeroErrorPseudoDet D Q n y hrun hQ hlen).2⟩

/-- Explicit deterministic hitting-set generator mapping `seedBits n`-bit seeds to `n`-bit strings. -/
structure HittingSetGen where
  -- Seed length `ℓ(n)` on output length `n`.
  seedBits : Nat → Nat
  -- Per-seed deterministic evaluation time bound.
  evalTime : Nat → Nat
  -- Explicit deterministic map from `Fin (2 ^ seedBits n)` to `n`-bit strings.
  gen : (n : Nat) → Fin (2 ^ seedBits n) → List Bool
  -- Output length invariant.
  len_eq : ∀ (n : Nat) (z : Fin (2 ^ seedBits n)), (gen n z).length = n

/-- Generator `G` hits property `Q` at length `n` if some seed outputs a string satisfying `Q`. -/
def HitsPropertyAt (G : HittingSetGen) (Q : StringProp) (n : Nat) : Prop :=
  ∃ z : Fin (2 ^ G.seedBits n), Q (G.gen n z) = true

/-- Explicit deterministic canonical hitting-set generator for circuits of size `≤ s n` with
acceptance density `≥ eps n` at every length `n`. -/
def IsCanonicalHittingSetGen (G : HittingSetGen) (s : Nat → Nat) (eps : Nat → ℚ) : Prop :=
  ∀ (n : Nat) (C : Circuit),
    C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      eps n ≤ propDensity (evalPureCircuit C) n →
        HitsPropertyAt G (evalPureCircuit C) n

/-- Generator `G` hits every `1 / (n + 1) ^ c`-dense `DTIME(O(n^c))`-checkable property `Q` on
all sufficiently large input lengths `n`. -/
def IsDTimeHittingSetGen (G : HittingSetGen) (c : Nat) : Prop :=
  ∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → HitsPropertyAt G Q n

/-- Any canonical circuit hitting-set generator handling super-`(n + 1)^(c + 1)` circuit size and
density `1 / (n + 1)^c` automatically hits every `1 / (n + 1)^c`-dense `DTIME(O(n^c))` property on
all sufficiently large lengths. -/
theorem isCanonicalHittingSetGen_hits_dtime {G : HittingSetGen} {s : Nat → Nat} {c : Nat}
    (hG : IsCanonicalHittingSetGen G s (fun n => (1 : ℚ) / ((n + 1) ^ c : ℚ)))
    (hs : ∀ K : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → K * (n + 1) ^ (c + 1) + K ≤ s n) :
    IsDTimeHittingSetGen G c := by
  intro Q hQ hDense
  obtain ⟨K, hCirc⟩ := isDTimeCheckable_has_circuits hQ
  obtain ⟨n₀, hn₀⟩ := hs K
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨C, hwf, hvc, hsz, hev⟩ := hCirc n
  have hdens_eq : propDensity (evalPureCircuit C) n = propDensity Q n := by
    unfold propDensity countSatisfying
    congr 1; congr 1; congr 1; ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hev (finToBits n idx) (finToBits_length n idx)]
  have hdens_ge : (1 : ℚ) / ((n + 1) ^ c : ℚ) ≤ propDensity (evalPureCircuit C) n := by
    rw [hdens_eq]
    have hrat := (isDensePropertyFrom_iff_rat.mp (isDenseProperty_to_from hDense 0) n
      (Nat.zero_le n)).2
    simpa using hrat
  obtain ⟨z, hz⟩ := hG n C hwf hvc (le_trans hsz (hn₀ n hn)) hdens_ge
  exact ⟨z, by rwa [hev (G.gen n z) (G.len_eq n z)] at hz⟩

/-- Deterministically scan seeds `0, 1, …, 2 ^ (G.seedBits n) - 1` and return the first output
`G.gen n z` satisfying `Q`. -/
def firstHitSeed (G : HittingSetGen) (Q : StringProp) (n : Nat) : Option (List Bool) :=
  ((List.finRange (2 ^ G.seedBits n)).find? (fun z => Q (G.gen n z))).map (G.gen n)

/-- Soundness of `firstHitSeed`: whenever `firstHitSeed G Q n = some y`, `Q y = true` and
`y.length = n`. -/
theorem firstHitSeed_sound {G : HittingSetGen} {Q : StringProp} {n : Nat} {y : List Bool}
    (h : firstHitSeed G Q n = some y) : Q y = true ∧ y.length = n := by
  unfold firstHitSeed at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.find?_some (p := fun u => Q (G.gen n u)) hz, G.len_eq n z⟩

/-- Completeness of `firstHitSeed`: whenever `G` hits `Q` at length `n`, `firstHitSeed G Q n`
returns `some y` with `Q y = true` and `y.length = n`. -/
theorem firstHitSeed_of_hits {G : HittingSetGen} {Q : StringProp} {n : Nat}
    (h : HitsPropertyAt G Q n) :
    ∃ y : List Bool, firstHitSeed G Q n = some y ∧ Q y = true ∧ y.length = n := by
  obtain ⟨z, hz⟩ := h
  have hne : (List.finRange (2 ^ G.seedBits n)).find? (fun u => Q (G.gen n u)) ≠ none := by
    intro hnone
    have hall := List.find?_eq_none.mp hnone z (List.mem_finRange z)
    exact hall hz
  cases hfind : (List.finRange (2 ^ G.seedBits n)).find? (fun u => Q (G.gen n u)) with
  | none => exact absurd hfind hne
  | some z₀ =>
      refine ⟨G.gen n z₀, ?_, List.find?_some (p := fun u => Q (G.gen n u)) hfind, G.len_eq n z₀⟩
      simp [firstHitSeed, hfind]

/-- Canonical deterministic search program obtained by scanning all seeds of `G` and checking `Q`
in time `checkTime n` per candidate. -/
def hsgSearchProg (G : HittingSetGen) (Q : StringProp) (checkTime : Nat → Nat) : DetSearchProg where
  timeBound n := 2 ^ G.seedBits n * (G.evalTime n + checkTime n)
  run n := firstHitSeed G Q n

/-- Whenever `G` hits `Q` at length `n`, `hsgSearchProg G Q checkTime` deterministically produces
a canonical witness `y` (hence is probability-`1` zero-error pseudodeterministic). -/
theorem hsgSearchProg_hits_canonical (G : HittingSetGen) (Q : StringProp) (checkTime : Nat → Nat)
    {n : Nat} (h : HitsPropertyAt G Q n) :
    ∃ y : List Bool,
      (hsgSearchProg G Q checkTime).run n = some y ∧ Q y = true ∧ y.length = n ∧
        IsZeroErrorPseudoDetAt (detToRandSearchProg (hsgSearchProg G Q checkTime)) Q n y := by
  obtain ⟨y, hrun, hQ, hlen⟩ := firstHitSeed_of_hits h
  exact ⟨y, hrun, hQ, hlen,
    (det_to_zeroErrorPseudoDet (hsgSearchProg G Q checkTime) Q n y hrun hQ hlen).2⟩

end Pseudodeterminism

/-! ## Section 4: Pure-`ℕ`/`ℚ` Majority-Vote and Zero-Error Amplification -/

section Amplification

/-- Encode a tuple of `t` independent `r`-bit seeds into a single `(t * r)`-bit seed via base-`2^r`
digits. -/
def encodeTrials (r : Nat) : ∀ (t : Nat), (Fin t → Fin (2 ^ r)) → Fin (2 ^ (t * r))
  | 0, _ => ⟨0, by simp⟩
  | t + 1, f =>
      let head := f 0
      let tail := encodeTrials r t (fun i => f i.succ)
      ⟨head.val + 2 ^ r * tail.val, by
        have hh := head.isLt
        have ht := tail.isLt
        rw [Nat.succ_mul, pow_add, mul_comm (2 ^ (t * r)) (2 ^ r)]
        have h1 : 2 ^ r * tail.val + 2 ^ r = 2 ^ r * (tail.val + 1) := by ring
        have h2 : 2 ^ r * (tail.val + 1) ≤ 2 ^ r * 2 ^ (t * r) := Nat.mul_le_mul_left _ ht
        omega⟩

/-- Decode a single `(t * r)`-bit seed into `t` independent `r`-bit seeds. -/
def decodeTrials (r : Nat) : ∀ (t : Nat), Fin (2 ^ (t * r)) → (Fin t → Fin (2 ^ r))
  | 0, _ => Fin.elim0
  | t + 1, ρ =>
      let head : Fin (2 ^ r) := ⟨ρ.val % 2 ^ r, Nat.mod_lt ρ.val (Nat.two_pow_pos r)⟩
      let tailFin : Fin (2 ^ (t * r)) := ⟨ρ.val / 2 ^ r, by
        have hρ : ρ.val < 2 ^ r * 2 ^ (t * r) := by
          have h1 : ρ.val < 2 ^ ((t + 1) * r) := ρ.isLt
          have h2 : 2 ^ ((t + 1) * r) = 2 ^ r * 2 ^ (t * r) := by
            rw [Nat.succ_mul, pow_add, mul_comm]
          omega
        exact Nat.div_lt_of_lt_mul hρ⟩
      Fin.cases head (decodeTrials r t tailFin)

/-- `decodeTrials r t` is a left inverse to `encodeTrials r t`. -/
theorem decodeTrials_encodeTrials (r : Nat) :
    ∀ (t : Nat) (f : Fin t → Fin (2 ^ r)), decodeTrials r t (encodeTrials r t f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | t + 1, f => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [decodeTrials, encodeTrials, Fin.cases_zero]
        apply Fin.ext
        change ((f 0).val + 2 ^ r * (encodeTrials r t (fun k => f k.succ)).val) % 2 ^ r = (f 0).val
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · simp only [decodeTrials, encodeTrials, Fin.cases_succ]
        have hdiv : ((f 0).val + 2 ^ r * (encodeTrials r t (fun k => f k.succ)).val) / 2 ^ r =
            (encodeTrials r t (fun k => f k.succ)).val := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt (f 0).isLt, zero_add]
        have hfin : (⟨((f 0).val + 2 ^ r * (encodeTrials r t (fun k => f k.succ)).val) / 2 ^ r,
            by
              have hlt := (encodeTrials r t (fun k => f k.succ)).isLt
              omega⟩ : Fin (2 ^ (t * r))) = encodeTrials r t (fun k => f k.succ) :=
          Fin.ext hdiv
        rw [hfin, decodeTrials_encodeTrials r t (fun k => f k.succ)]

/-- `encodeTrials r t` is a left inverse to `decodeTrials r t`. -/
theorem encodeTrials_decodeTrials (r : Nat) :
    ∀ (t : Nat) (ρ : Fin (2 ^ (t * r))), encodeTrials r t (decodeTrials r t ρ) = ρ
  | 0, ρ => by
      apply Fin.ext
      have h : ρ.val < 1 := by simpa using ρ.isLt
      simp [encodeTrials]
      omega
  | t + 1, ρ => by
      apply Fin.ext
      simp only [encodeTrials, decodeTrials, Fin.cases_zero, Fin.cases_succ]
      have hρ : ρ.val < 2 ^ r * 2 ^ (t * r) := by
        have h1 : ρ.val < 2 ^ ((t + 1) * r) := ρ.isLt
        have h2 : 2 ^ ((t + 1) * r) = 2 ^ r * 2 ^ (t * r) := by
          rw [Nat.succ_mul, pow_add, mul_comm]
        omega
      have ih := congrArg Fin.val (encodeTrials_decodeTrials r t ⟨ρ.val / 2 ^ r,
        Nat.div_lt_of_lt_mul hρ⟩)
      change ρ.val % 2 ^ r + 2 ^ r * (encodeTrials r t (decodeTrials r t
        ⟨ρ.val / 2 ^ r, Nat.div_lt_of_lt_mul hρ⟩)).val = ρ.val
      rw [ih]
      exact Nat.mod_add_div ρ.val (2 ^ r)

/-- Exact count of trial indices `i : Fin t` where `outs i = some y`. -/
def countOccurrences {t : Nat} (outs : Fin t → Option (List Bool)) (y : List Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin t => outs i = some y)).card

/-- Strict-majority aggregator: scans the `t` trial outputs and returns `some y` if `some y`
occurs strictly more than `t / 2` times (`t < 2 * countOccurrences outs y`), else `none`. -/
def strictMajority {t : Nat} (outs : Fin t → Option (List Bool)) : Option (List Bool) :=
  ((List.finRange t).find? fun i =>
    match outs i with
    | none => false
    | some y => decide (t < 2 * countOccurrences outs y)).bind outs

/-- At most one string `y` can achieve a strict majority (`t < 2 * countOccurrences outs y`). -/
theorem strictMajority_unique {t : Nat} (outs : Fin t → Option (List Bool))
    {y₁ y₂ : List Bool}
    (h1 : t < 2 * countOccurrences outs y₁) (h2 : t < 2 * countOccurrences outs y₂) :
    y₁ = y₂ := by
  by_contra hne
  let s₁ := Finset.univ.filter (fun i : Fin t => outs i = some y₁)
  let s₂ := Finset.univ.filter (fun i : Fin t => outs i = some y₂)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have e1 := (Finset.mem_filter.mp hi1).2
    have e2 := (Finset.mem_filter.mp hi2).2
    rw [e1] at e2
    exact hne (Option.some.inj e2)
  have hle : s₁.card + s₂.card ≤ t := by
    calc s₁.card + s₂.card = (s₁ ∪ s₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = t := by simp
  unfold countOccurrences at h1 h2
  dsimp only [s₁, s₂] at hle
  omega

/-- Whenever `some y` occurs strictly more than `t / 2` times, `strictMajority outs = some y`. -/
theorem strictMajority_eq_some_of_gt_half {t : Nat} (outs : Fin t → Option (List Bool))
    (y : List Bool) (h : t < 2 * countOccurrences outs y) :
    strictMajority outs = some y := by
  have hpos : 0 < countOccurrences outs y := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have hi₀_eq : outs i₀ = some y := (Finset.mem_filter.mp hi₀).2
  unfold strictMajority
  cases hfind : (List.finRange t).find? (fun i =>
      match outs i with
      | none => false
      | some z => decide (t < 2 * countOccurrences outs z)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind i₀ (List.mem_finRange i₀)
      simp [hi₀_eq, h] at hnone
  | some j =>
      have hj := List.find?_some hfind
      cases hój : outs j with
      | none => simp [hój] at hj
      | some z =>
          simp only [hój, decide_eq_true_eq] at hj
          have hzy : z = y := strictMajority_unique outs hj h
          simp [hój, hzy]

/-- Majority-vote amplification of `A : RandSearchProg` over `t` independent trials. -/
def majorityAmplify (A : RandSearchProg) (t : Nat) : RandSearchProg where
  randBits n := t * A.randBits n
  timeBound n := t * A.timeBound n + t * t * (n + 1)
  run n ρ := strictMajority (fun i : Fin t => A.run n (decodeTrials (A.randBits n) t ρ i))

private theorem sum_pow_bad_trials (r t : Nat) (good : Fin (2 ^ r) → Bool) (w : ℚ) :
    ∑ f : Fin t → Fin (2 ^ r),
        w ^ ((Finset.univ.filter (fun i : Fin t => good (f i) = false)).card) =
      (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card : ℚ) +
        w * ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)).card : ℚ)) ^ t := by
  have hterm : ∀ f : Fin t → Fin (2 ^ r),
      w ^ ((Finset.univ.filter (fun i : Fin t => good (f i) = false)).card) =
        ∏ i : Fin t, (if good (f i) = true then (1 : ℚ) else w) := by
    intro f
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1; congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases good (f i) <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (ρ : Fin (2 ^ r)) =>
    if good ρ = true then (1 : ℚ) else w)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ w]
  have hfilt :
      Finset.univ.filter (fun ρ : Fin (2 ^ r) => ¬good ρ = true) =
        Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases good ρ <;> simp
  rw [hfilt]

/-- **Pure-`ℕ`/`ℚ` Majority-Vote Amplification Theorem (Rational Chernoff MGF Bound):**
For any `A : RandSearchProg`, property `Q`, canonical witness `y` satisfying `IsPseudoDetAt A Q n y`,
and any `t : Nat`, repeating `A` `t` independent times and returning the strict majority outputs the
EXACT SAME canonical witness `y` with probability at least `1 - (17 / 18) ^ t`. -/
theorem majorityAmplify_chernoff_bound (A : RandSearchProg) (Q : StringProp) (n : Nat)
    (y : List Bool) (h : IsPseudoDetAt A Q n y) (t : Nat) :
    1 - ((17 : ℚ) / 18) ^ t ≤ outputProb (majorityAmplify A t) n y := by
  set r := A.randBits n
  let good : Fin (2 ^ r) → Bool := fun ρ => decide (A.run n ρ = some y)
  let badCount : (Fin t → Fin (2 ^ r)) → Nat :=
    fun f => (Finset.univ.filter (fun i : Fin t => good (f i) = false)).card
  have hbij_good :
      (Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t)).card ≤
        outputCount (majorityAmplify A t) n y := by
    unfold outputCount majorityAmplify
    dsimp only
    refine Finset.card_le_card_of_injOn (encodeTrials r t) ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hdec : (fun i : Fin t => A.run n (decodeTrials (A.randBits n) t (encodeTrials r t f) i)) =
          (fun i : Fin t => A.run n (f i)) := by
        funext i; rw [decodeTrials_encodeTrials]
      rw [hdec]
      apply strictMajority_eq_some_of_gt_half
      have hpart : countOccurrences (fun i : Fin t => A.run n (f i)) y + badCount f = t := by
        unfold countOccurrences badCount
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : Fin t => A.run n (f i) = some y))
            (Finset.univ.filter (fun i : Fin t => good (f i) = false)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have e1 := (Finset.mem_filter.mp hi1).2
          have e2 := (Finset.mem_filter.mp hi2).2
          simp [good, e1] at e2
        have hunion :
            Finset.univ.filter (fun i : Fin t => A.run n (f i) = some y) ∪
            Finset.univ.filter (fun i : Fin t => good (f i) = false) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, good]
          by_cases heq : A.run n (f i) = some y <;> simp [heq]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    · intro f₁ _ f₂ _ heq
      have := congrArg (decodeTrials r t) heq
      simpa [decodeTrials_encodeTrials] using this
  have htotal :
      (Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t)).card +
      (Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card =
        2 ^ (t * r) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t))
        (Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion :
        Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t) ∪
        Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f) = Finset.univ := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm r t]
  have hmarkov :
      ((3 : ℚ) / 2) ^ t *
        ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card : ℚ) ≤
      ∑ f : Fin t → Fin (2 ^ r), ((9 : ℚ) / 4) ^ (badCount f) := by
    calc ((3 : ℚ) / 2) ^ t *
            ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card : ℚ)
        = ∑ _f ∈ Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f),
            ((3 : ℚ) / 2) ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f),
            ((9 : ℚ) / 4) ^ (badCount f) := by
          apply Finset.sum_le_sum
          intro f hf
          have hge : t ≤ 2 * badCount f := (Finset.mem_filter.mp hf).2
          have h94 : ((9 : ℚ) / 4) ^ (badCount f) = ((3 : ℚ) / 2) ^ (2 * badCount f) := by
            rw [pow_mul]
            norm_num
          rw [h94]
          exact pow_le_pow_right₀ (by norm_num) hge
      _ ≤ ∑ f : Fin t → Fin (2 ^ r), ((9 : ℚ) / 4) ^ (badCount f) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro f; positivity
  have hmgf := sum_pow_bad_trials r t good ((9 : ℚ) / 4)
  have hgood_card :
      (Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card = outputCount A n y := by
    unfold outputCount
    congr 1; ext ρ; simp [good]
  have hbad_add :
      (Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card +
      (Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)).card = 2 ^ r := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true))
        (Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; cases e2
    have hunion :
        Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true) ∪
        Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false) = Finset.univ := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases good ρ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h2r_pos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  have hbase_le :
      (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card : ℚ) +
        (9 : ℚ) / 4 * ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)).card : ℚ)) ≤
      ((17 : ℚ) / 12) * (2 ^ r : ℚ) := by
    have hp : (2 : ℚ) / 3 ≤ (outputCount A n y : ℚ) / (2 ^ r : ℚ) := h.2.2
    have hp' : (2 : ℚ) * (2 ^ r : ℚ) ≤ 3 * (outputCount A n y : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) h2r_pos] at hp
      linarith
    have hadd_q :
        ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card : ℚ) +
        ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)).card : ℚ) =
          (2 ^ r : ℚ) := by exact_mod_cast hbad_add
    rw [hgood_card] at hadd_q ⊢
    linarith
  have hsum_le :
      ∑ f : Fin t → Fin (2 ^ r), ((9 : ℚ) / 4) ^ (badCount f) ≤
        ((17 : ℚ) / 12) ^ t * (2 ^ (t * r) : ℚ) := by
    change ∑ f : Fin t → Fin (2 ^ r),
        ((9 : ℚ) / 4) ^ ((Finset.univ.filter (fun i : Fin t => good (f i) = false)).card) ≤ _
    rw [hmgf]
    have hnn : 0 ≤ (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = true)).card : ℚ) +
        (9 : ℚ) / 4 *
          ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => good ρ = false)).card : ℚ)) := by
      positivity
    calc _ ≤ (((17 : ℚ) / 12) * (2 ^ r : ℚ)) ^ t := pow_le_pow_left₀ hnn hbase_le t
      _ = ((17 : ℚ) / 12) ^ t * (2 ^ r : ℚ) ^ t := mul_pow _ _ t
      _ = ((17 : ℚ) / 12) ^ t * (2 ^ (t * r) : ℚ) := by
          congr 1; rw [← pow_mul, mul_comm r t]
  have hbad_prob :
      ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card : ℚ) /
        (2 ^ (t * r) : ℚ) ≤ ((17 : ℚ) / 18) ^ t := by
    have hcomb := le_trans hmarkov hsum_le
    have h32_pos : (0 : ℚ) < ((3 : ℚ) / 2) ^ t := by positivity
    have h2tr_pos : (0 : ℚ) < (2 ^ (t * r) : ℚ) := by positivity
    have hdiv : ((17 : ℚ) / 12) ^ t / ((3 : ℚ) / 2) ^ t = ((17 : ℚ) / 18) ^ t := by
      rw [← div_pow]; norm_num
    rw [div_le_iff₀ h2tr_pos, ← hdiv]
    rw [div_mul_eq_mul_div, le_div_iff₀ h32_pos]
    linarith
  have htotal_q :
      ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t)).card : ℚ) +
      ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card : ℚ) =
        (2 ^ (t * r) : ℚ) := by exact_mod_cast htotal
  have hbij_q :
      ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => 2 * badCount f < t)).card : ℚ) ≤
        (outputCount (majorityAmplify A t) n y : ℚ) := by exact_mod_cast hbij_good
  have h2tr_pos : (0 : ℚ) < (2 ^ (t * r) : ℚ) := by positivity
  unfold outputProb
  change 1 - ((17 : ℚ) / 18) ^ t ≤
    (outputCount (majorityAmplify A t) n y : ℚ) / (2 ^ (t * r) : ℚ)
  have hgood_prob :
      1 - ((Finset.univ.filter (fun f : Fin t → Fin (2 ^ r) => t ≤ 2 * badCount f)).card : ℚ) /
        (2 ^ (t * r) : ℚ) ≤
      (outputCount (majorityAmplify A t) n y : ℚ) / (2 ^ (t * r) : ℚ) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div h2tr_pos]
    linarith
  linarith

/-- Concrete exponential-decay majority amplification: taking `t = 13 * k` independent trials
reduces failure probability to at most `2 ^ (-k)` while preserving the exact canonical output `y`. -/
theorem majorityAmplify_exp_bound (A : RandSearchProg) (Q : StringProp) (n : Nat)
    (y : List Bool) (h : IsPseudoDetAt A Q n y) (k : Nat) :
    1 - ((1 : ℚ) / 2) ^ k ≤ outputProb (majorityAmplify A (13 * k)) n y := by
  have hch := majorityAmplify_chernoff_bound A Q n y h (13 * k)
  have h13 : ((17 : ℚ) / 18) ^ 13 ≤ (1 : ℚ) / 2 := by norm_num
  have hpow : ((17 : ℚ) / 18) ^ (13 * k) ≤ ((1 : ℚ) / 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h13 k
  linarith

/-- For `k ≥ 2`, `majorityAmplify A (13 * k)` remains pseudodeterministic (`≥ 3 / 4 ≥ 2 / 3`)
with the exact same canonical output `y`. -/
theorem majorityAmplify_preserves_pseudoDet (A : RandSearchProg) (Q : StringProp) (n : Nat)
    (y : List Bool) (h : IsPseudoDetAt A Q n y) {k : Nat} (hk : 2 ≤ k) :
    IsPseudoDetAt (majorityAmplify A (13 * k)) Q n y := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hexp := majorityAmplify_exp_bound A Q n y h k
  have hle : ((1 : ℚ) / 2) ^ k ≤ ((1 : ℚ) / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith [show ((1 : ℚ) / 2) ^ 2 = 1 / 4 by norm_num]

/-- First non-`none` output across `t` independent trials (for zero-error amplification). -/
def firstSome {t : Nat} (outs : Fin t → Option (List Bool)) : Option (List Bool) :=
  ((List.finRange t).find? (fun i => (outs i).isSome)).bind outs

/-- Zero-error amplification of `A : RandSearchProg` over `t` independent trials: returns the first
non-`none` output. -/
def zeroErrorAmplify (A : RandSearchProg) (t : Nat) : RandSearchProg where
  randBits n := t * A.randBits n
  timeBound n := t * A.timeBound n + t
  run n ρ := firstSome (fun i : Fin t => A.run n (decodeTrials (A.randBits n) t ρ i))

/-- **Pure-`ℕ`/`ℚ` Zero-Error Amplification Theorem:**
Repeating a zero-error pseudodeterministic algorithm `A` `t ≥ 1` independent times and returning
the first non-`none` output preserves zero error and the exact same canonical output `y`, while
boosting success probability to at least `1 - (1 / 3) ^ t`. -/
theorem zeroErrorAmplify_bound (A : RandSearchProg) (Q : StringProp) (n : Nat)
    (y : List Bool) (h : IsZeroErrorPseudoDetAt A Q n y) {t : Nat} (ht : 1 ≤ t) :
    1 - ((1 : ℚ) / 3) ^ t ≤ outputProb (zeroErrorAmplify A t) n y ∧
      IsZeroErrorPseudoDetAt (zeroErrorAmplify A t) Q n y := by
  let r := A.randBits n
  let runAmp : Fin (2 ^ (t * r)) → Option (List Bool) :=
    fun ρ => firstSome (fun i : Fin t => A.run n (decodeTrials r t ρ i))
  have hze : ∀ (ρ : Fin (2 ^ (t * r))) (z : List Bool), runAmp ρ = some z → z = y := by
    intro ρ z hz
    dsimp only [runAmp, firstSome] at hz
    cases hfind : (List.finRange t).find?
        (fun i => (A.run n (decodeTrials r t ρ i)).isSome) with
    | none => simp [hfind] at hz
    | some i =>
        simp only [hfind, Option.bind_some] at hz
        exact h.2 (decodeTrials r t ρ i) z hz
  have hnone_iff : ∀ ρ : Fin (2 ^ (t * r)),
      runAmp ρ = none ↔ ∀ i : Fin t, A.run n (decodeTrials r t ρ i) = none := by
    intro ρ
    dsimp only [runAmp, firstSome]
    constructor
    · intro hnone i
      cases hfind : (List.finRange t).find?
          (fun j => (A.run n (decodeTrials r t ρ j)).isSome) with
      | none =>
          have hall := List.find?_eq_none.mp hfind i (List.mem_finRange i)
          cases hr : A.run n (decodeTrials r t ρ i) with
          | none => rfl
          | some _ => simp [hr] at hall
      | some j =>
          have hj := List.find?_some hfind
          simp only [hfind, Option.bind_some] at hnone
          simp [hnone] at hj
    · intro hall
      have hfind : (List.finRange t).find?
          (fun j => (A.run n (decodeTrials r t ρ j)).isSome) = none := by
        rw [List.find?_eq_none]
        intro j _
        simp [hall j]
      simp [hfind]
  have hnone_card :
      (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none)).card =
        ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card) ^ t := by
    have hbij :
        (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none)).card =
        (Finset.univ.filter
          (fun f : Fin t → Fin (2 ^ r) => ∀ i : Fin t, A.run n (f i) = none)).card := by
      refine Finset.card_bij (fun ρ _ => decodeTrials r t ρ) ?_ ?_ ?_
      · intro ρ hρ
        rw [Finset.mem_filter] at hρ ⊢
        exact ⟨Finset.mem_univ _, (hnone_iff ρ).mp hρ.2⟩
      · intro ρ₁ _ ρ₂ _ heq
        have := congrArg (encodeTrials r t) heq
        simpa [encodeTrials_decodeTrials] using this
      · intro f hf
        refine ⟨encodeTrials r t f, ?_, decodeTrials_encodeTrials r t f⟩
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, (hnone_iff _).mpr fun i => ?_⟩
        rw [decodeTrials_encodeTrials]
        exact hf.2 i
    rw [hbij]
    let S := Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)
    have hpi : (Finset.univ.filter
          (fun f : Fin t → Fin (2 ^ r) => ∀ i : Fin t, A.run n (f i) = none)) =
        Fintype.piFinset (fun _ : Fin t => S) := by
      ext f
      simp [S, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpart_amp :
      outputCount (zeroErrorAmplify A t) n y +
        (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none)).card = 2 ^ (t * r) := by
    change (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = some y)).card +
      (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none)).card = 2 ^ (t * r)
    have hdisj : Disjoint
        (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = some y))
        (Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none)) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; cases e2
    have hunion :
        Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = some y) ∪
        Finset.univ.filter (fun ρ : Fin (2 ^ (t * r)) => runAmp ρ = none) = Finset.univ := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hr : runAmp ρ with
      | none => exact Or.inr rfl
      | some z => exact Or.inl (congrArg some (hze ρ z hr))
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpart_base :
      outputCount A n y +
        (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = none)).card =
        2 ^ A.randBits n := by
    unfold outputCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y))
        (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = none)) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; cases e2
    have hunion :
        Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y) ∪
        Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = none) = Finset.univ := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hr : A.run n ρ with
      | none => exact Or.inr rfl
      | some z => exact Or.inl (congrArg some (h.2 ρ z hr))
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h2r_pos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  have hnone_le :
      ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) / (2 ^ r : ℚ) ≤
        (1 : ℚ) / 3 := by
    have hp : (2 : ℚ) / 3 ≤ (outputCount A n y : ℚ) / (2 ^ r : ℚ) := h.1.2.2
    have hadd : (outputCount A n y : ℚ) +
        ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) =
        (2 ^ r : ℚ) := by exact_mod_cast hpart_base
    have hp1 : (outputCount A n y : ℚ) / (2 ^ r : ℚ) +
        ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) / (2 ^ r : ℚ) =
        1 := by
      rw [← add_div, hadd, div_self (ne_of_gt h2r_pos)]
    linarith
  have hprob_ge : 1 - ((1 : ℚ) / 3) ^ t ≤ outputProb (zeroErrorAmplify A t) n y := by
    have hpow :
        (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) / (2 ^ r : ℚ)) ^ t ≤
          ((1 : ℚ) / 3) ^ t :=
      pow_le_pow_left₀ (by positivity) hnone_le t
    rw [div_pow] at hpow
    have hpow2 : ((2 ^ r : ℚ) ^ t) = (2 ^ (t * r) : ℚ) := by
      rw [← pow_mul, mul_comm r t]
    rw [hpow2] at hpow
    have hpart_q :
        (outputCount (zeroErrorAmplify A t) n y : ℚ) +
          (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) ^ t) =
        (2 ^ (t * r) : ℚ) := by
      have h1 : outputCount (zeroErrorAmplify A t) n y +
          ((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card) ^ t =
          2 ^ (t * r) := by rw [← hnone_card]; exact hpart_amp
      exact_mod_cast h1
    have h2tr_pos : (0 : ℚ) < (2 ^ (t * r) : ℚ) := by positivity
    unfold outputProb
    change 1 - ((1 : ℚ) / 3) ^ t ≤
      (outputCount (zeroErrorAmplify A t) n y : ℚ) / (2 ^ (t * r) : ℚ)
    have hsum1 :
        (outputCount (zeroErrorAmplify A t) n y : ℚ) / (2 ^ (t * r) : ℚ) +
        (((Finset.univ.filter (fun ρ : Fin (2 ^ r) => A.run n ρ = none)).card : ℚ) ^ t) /
          (2 ^ (t * r) : ℚ) = 1 := by
      rw [← add_div, hpart_q, div_self (ne_of_gt h2tr_pos)]
    linarith
  refine ⟨hprob_ge, ⟨h.1.1, h.1.2.1, ?_⟩, hze⟩
  have h13 : ((1 : ℚ) / 3) ^ t ≤ (1 : ℚ) / 3 := by
    calc ((1 : ℚ) / 3) ^ t ≤ ((1 : ℚ) / 3) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      _ = 1 / 3 := pow_one _
  linarith

end Amplification

end PNP.OS17PseudodeterministicModelCore
