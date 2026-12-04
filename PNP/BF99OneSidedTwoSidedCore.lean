/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clocked Probabilistic Oracle Machines, Amplification, and Sipser–Lautemann Shift Covering

This module establishes the machine-level, probabilistic, and combinatorial foundations for
Harry Buhrman and Lance Fortnow, *"One-Sided Versus Two-Sided Error in Probabilistic
Computation"* (*STACS 1999*, LNCS 1563, pp. 100–109, `doi:10.1007/3-540-49116-3_9`).

## Main Contents

1. **Words, Pairing Codecs, Coin Bijections, and Bitwise XOR (`Section 1`):**
   - Binary words `Word := List Bool`, oracles `Oracle := Word → Bool`, languages
     `Language := Word → Bool`, promise problems `PromiseProblem`, and tagged disjoint-sum
     oracles `oracleSum A B`.
   - Self-delimiting linear-overhead word pairing (`pairWord`, `decodePair`) for encoding
     structured oracle queries.
   - Exact product-space decomposition `splitCoinsEquiv : Fin (2 ^ (m * T)) ≃ (Fin m → Fin (2 ^ T))`
     and involutive bitwise XOR `xorFin` on `Fin (2 ^ m)`.
2. **Adaptive Oracle Query Trees and Polynomial Bounds (`Section 2`):**
   - `QueryTree` modeling adaptive oracle computations with exact `eval`, `depth`,
     `maxQueryLen`, execution `trace`, locality (`eval_eq_of_trace_agree`), Boolean/majority
     combinators, and oracle substitution (`composeTree`, `composeAuxTree`).
   - Elementary polynomial-bound algebra (`polyBound`) closed under sums, products, and
     composition.
3. **Clocked Probabilistic Oracle Machines and Relativized Classes (`Section 3`):**
   - `ProbOracleMachine` with explicit polynomial coin, query-depth, and query-length bounds
     and exact rational acceptance probability `accProb : ℚ` over uniform `Fin (2 ^ coinBound n)`.
   - Relativized classes `P^A`, `RP^A`, `coRP^A`, `ZPP^A`, `BPP^A`, `NP^A`, `coNP^A`,
     `PromiseRP^A`, `PromiseBPP^A`, `Σ_2^{P,A}`, `Π_2^{P,A}`, and oracle-relativized classes
     `P^{RP^A}`, `ZPP^{NP^A}`, `NP^{BPP^A}`, `NP^{RP^A}`, `RP^{PromiseRP^A}`,
     `coRP^{PromiseRP^A}`, `ZPP^{PromiseRP^A}`, `P^{PromiseRP^A}`, `NP^{PromiseRP^A}`, and
     `NP^{PromiseBPP^A}`.
   - Basic lattice inclusions `P^A ⊆ ZPP^A = RP^A ∩ coRP^A ⊆ RP^A ⊆ BPP^A`, `RP^A ⊆ NP^A`,
     and complement closures.
4. **Exact Rational Amplification Engine (`Section 4`):**
   - Exact `OR`-amplification for `RP^A` (`orAmplify_accProb`, preserving zero false positives
     while driving false-negative error to `(1 - p)^k ≤ (1/2)^k`) and dual `AND`-amplification
     for `coRP^A`.
   - Purely rational MGF Chernoff majority amplification for `BPP^A` (`majorityAmplify`,
     `polyMajorityAmplify`) driving two-sided error to `(2 / 3) * (8 / 9) ^ k ≤ (1 / 2) ^ s`
     in `12 * s + 1` independent repetitions.
5. **Sipser–Lautemann Shift-Covering Lemma and `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` (`Section 5`):**
   - Unconditional finite-hypercube shift-covering lemma (`sipser_lautemann_shift_cover`)
     bounding the fraction of covering shift tuples in the YES regime and proving every shift
     tuple leaves at least half the hypercube uncovered in the NO regime.
   - Relativizing Sipser–Gács–Lautemann theorem `bpp_subset_sigma2_inter_pi2`.
-/

namespace PNP.BF99OneSidedTwoSidedCore

open scoped BigOperators

/-! ## Section 1: Words, Pairing Codecs, Coin Bijections, and Bitwise XOR -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean oracle mapping binary words to Booleans. -/
abbrev Oracle := Word → Bool

/-- Decision language over binary words. -/
abbrev Language := Word → Bool

/-- A promise problem specified by disjoint `yes` and `no` instance predicates. -/
structure PromiseProblem where
  -- Predicate characterizing YES instances.
  yes : Word → Prop
  -- Predicate characterizing NO instances.
  no : Word → Prop
  -- Disjointness of YES and NO instances.
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- An oracle `O` solves (separates) promise problem `P` if it agrees with `P` on all
promised inputs, while being unconstrained outside `P.yes ∪ P.no`. -/
def SolvesPromise (O : Oracle) (P : PromiseProblem) : Prop :=
  (∀ x, P.yes x → O x = true) ∧ (∀ x, P.no x → O x = false)

/-- View a total language `L` as a total promise problem. -/
def languageToPromise (L : Language) : PromiseProblem where
  yes := fun x => L x = true
  no := fun x => L x = false
  disjoint := by
    intro x ⟨ht, hf⟩
    rw [ht] at hf
    exact Bool.noConfusion hf

/-- Tagged disjoint sum `A ⊕ B` of two oracles: `false :: w` queries `A w`,
`true :: w` queries `B w`, and `[]` returns `false`. -/
def oracleSum (A B : Oracle) : Oracle
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- Self-delimiting doubled-bit prefix encoding for word pairing. -/
def encodePrefix : Word → Word
  | [] => [false, true]
  | b :: bs => true :: b :: encodePrefix bs

/-- Length of `encodePrefix u` is `2 * u.length + 2`. -/
@[simp] theorem encodePrefix_length (u : Word) :
    (encodePrefix u).length = 2 * u.length + 2 := by
  induction u with
  | nil => simp [encodePrefix]
  | cons b bs ih =>
      simp [encodePrefix, ih]
      omega

/-- Self-delimiting pairing of two binary words with linear length overhead. -/
def pairWord (u v : Word) : Word :=
  encodePrefix u ++ v

/-- Exact length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord]

/-- Decoder inverse to `pairWord`. -/
def decodePair : Word → Option (Word × Word)
  | false :: true :: rest => some ([], rest)
  | true :: b :: rest => (decodePair rest).map fun p => (b :: p.1, p.2)
  | _ => none

/-- Round-trip decoding of `pairWord u v` recovers `(u, v)`. -/
@[simp] theorem decodePair_pairWord (u v : Word) :
    decodePair (pairWord u v) = some (u, v) := by
  induction u with
  | nil => simp [pairWord, encodePrefix, decodePair]
  | cons b bs ih =>
      simp [pairWord, encodePrefix, decodePair] at ih ⊢
      exact ih

/-- `pairWord` is injective on pairs of binary words. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hd := congrArg decodePair h
  simp only [decodePair_pairWord, Option.some.injEq, Prod.mk.injEq] at hd
  exact hd

/-- Convert a natural number `r : Fin (2 ^ k)` into its length-`k` little-endian bitlist. -/
def bitsOfFin (k : Nat) (r : Fin (2 ^ k)) : Word :=
  List.ofFn fun j : Fin k => r.val.testBit j.val

/-- Convert a little-endian bitlist back into a natural number. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Exact length of `bitsOfFin k r`. -/
@[simp] theorem bitsOfFin_length (k : Nat) (r : Fin (2 ^ k)) :
    (bitsOfFin k r).length = k := by
  simp [bitsOfFin]

/-- `natOfBits w` is strictly less than `2 ^ w.length`. -/
theorem natOfBits_lt_two_pow (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      simp only [natOfBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Convert a word of length `k` into `Fin (2 ^ k)`. -/
def finOfBits (w : Word) : Fin (2 ^ w.length) :=
  ⟨natOfBits w, natOfBits_lt_two_pow w⟩

/-- Decoding `List.ofFn (Nat.testBit n)` recovers `n` whenever `n < 2 ^ k`. -/
theorem natOfBits_ofFn_testBit :
    ∀ (k n : Nat), n < 2 ^ k →
      natOfBits (List.ofFn fun j : Fin k => n.testBit j.val) = n
  | 0, n, hn => by
      simp only [Nat.pow_zero] at hn
      simp [natOfBits]
      omega
  | k + 1, n, hn => by
      rw [List.ofFn_succ, natOfBits]
      have hdiv : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      have hshift :
          (fun j : Fin k => n.testBit j.succ.val) =
          (fun j : Fin k => (n / 2).testBit j.val) := by
        funext j
        simp [Nat.testBit_succ]
      rw [hshift, natOfBits_ofFn_testBit k (n / 2) hdiv]
      have h0 : (if n.testBit (0 : Fin (k + 1)).val then 1 else 0) = n % 2 := by
        change (if n.testBit 0 then 1 else 0) = n % 2
        rw [Nat.testBit_zero]
        by_cases hmod : n % 2 = 1
        · simp [hmod]
        · have hmod0 : n % 2 = 0 := by omega
          simp [hmod0]
      rw [h0]
      omega

/-- Round-trip identity: `natOfBits (bitsOfFin k r) = r.val`. -/
@[simp] theorem natOfBits_bitsOfFin (k : Nat) (r : Fin (2 ^ k)) :
    natOfBits (bitsOfFin k r) = r.val :=
  natOfBits_ofFn_testBit k r.val r.isLt

/-- Round-trip identity: `bitsOfFin w.length (finOfBits w) = w`. -/
theorem bitsOfFin_finOfBits (w : Word) :
    bitsOfFin w.length (finOfBits w) = w := by
  induction w with
  | nil => simp [bitsOfFin, finOfBits]
  | cons b bs ih =>
      simp only [bitsOfFin, finOfBits, List.length_cons, List.ofFn_succ]
      congr 1
      · change (natOfBits (b :: bs)).testBit 0 = b
        rw [natOfBits, Nat.testBit_zero]
        cases b <;> simp
      · have hstep :
            (fun j : Fin bs.length => (natOfBits (b :: bs)).testBit j.succ.val) =
            (fun j : Fin bs.length => (natOfBits bs).testBit j.val) := by
          funext j
          rw [natOfBits, Fin.val_succ, Nat.testBit_succ]
          cases b <;> simp [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        rw [hstep]
        simpa [bitsOfFin, finOfBits] using ih

/-- `bitsOfFin k` is injective on `Fin (2 ^ k)`. -/
theorem bitsOfFin_injective (k : Nat) : Function.Injective (bitsOfFin k) := by
  intro r₁ r₂ h
  ext
  have := congrArg natOfBits h
  simpa using this

/-- Extract the `i`-th contiguous `T`-bit coin block from `r : Fin (2 ^ (m * T))`. -/
def coinSlice (m T : Nat) (r : Fin (2 ^ (m * T))) (i : Fin m) : Fin (2 ^ T) :=
  ⟨(r.val / 2 ^ (i.val * T)) % 2 ^ T, Nat.mod_lt _ (Nat.two_pow_pos T)⟩

/-- Assemble `m` independent `T`-bit coin blocks into a single `Fin (2 ^ (m * T))` value. -/
def joinCoins : ∀ (m T : Nat), (Fin m → Fin (2 ^ T)) → Fin (2 ^ (m * T))
  | 0, _, _ => ⟨0, by simp⟩
  | m + 1, T, f =>
      let tail := joinCoins m T (fun i => f i.succ)
      ⟨(f 0).val + 2 ^ T * tail.val, by
        have h0 := (f 0).isLt
        have ht := tail.isLt
        have hpow : 2 ^ ((m + 1) * T) = 2 ^ T * 2 ^ (m * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow]
        have hmul : 2 ^ T * tail.val + 2 ^ T ≤ 2 ^ T * 2 ^ (m * T) := by
          calc
            2 ^ T * tail.val + 2 ^ T = 2 ^ T * (tail.val + 1) := by ring
            _ ≤ 2 ^ T * 2 ^ (m * T) := Nat.mul_le_mul_left _ ht
        omega⟩

/-- Splitting joined coin blocks recovers each individual block exactly. -/
theorem coinSlice_joinCoins :
    ∀ (m T : Nat) (f : Fin m → Fin (2 ^ T)) (i : Fin m),
      coinSlice m T (joinCoins m T f) i = f i
  | 0, _, _, i => Fin.elim0 i
  | m + 1, T, f, i => by
      refine Fin.cases ?_ ?_ i
      · ext
        simp [coinSlice, joinCoins, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (f 0).isLt]
      · intro j
        have ih := coinSlice_joinCoins m T (fun k => f k.succ) j
        ext
        have hval :
            (coinSlice m T (joinCoins m T (fun k => f k.succ)) j).val = (f j.succ).val :=
          congrArg Fin.val ih
        simp only [coinSlice, joinCoins, Fin.val_succ] at hval ⊢
        have hpow : 2 ^ ((j.val + 1) * T) = 2 ^ T * 2 ^ (j.val * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv :
            ((f 0).val + 2 ^ T * (joinCoins m T (fun k => f k.succ)).val) / 2 ^ T =
            (joinCoins m T (fun k => f k.succ)).val := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos T),
            Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
        rw [hdiv]
        exact hval

/-- Joining split coin blocks recovers the original `Fin (2 ^ (m * T))` value exactly. -/
theorem joinCoins_coinSlice :
    ∀ (m T : Nat) (r : Fin (2 ^ (m * T))),
      joinCoins m T (coinSlice m T r) = r
  | 0, _, r => by
      ext
      have hr := r.isLt
      simp only [Nat.zero_mul, Nat.pow_zero] at hr
      simp [joinCoins]
      omega
  | m + 1, T, r => by
      have hpow : 2 ^ ((m + 1) * T) = 2 ^ T * 2 ^ (m * T) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      have hdiv_lt : r.val / 2 ^ T < 2 ^ (m * T) := by
        have hr : r.val < 2 ^ T * 2 ^ (m * T) := Nat.lt_of_lt_of_eq r.isLt hpow
        exact Nat.div_lt_of_lt_mul hr
      let r' : Fin (2 ^ (m * T)) := ⟨r.val / 2 ^ T, hdiv_lt⟩
      have hslice :
          (fun j : Fin m => coinSlice (m + 1) T r j.succ) = coinSlice m T r' := by
        funext j
        ext
        simp only [coinSlice, Fin.val_succ, r']
        have hp : 2 ^ ((j.val + 1) * T) = 2 ^ T * 2 ^ (j.val * T) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hp, ← Nat.div_div_eq_div_mul]
      ext
      simp only [joinCoins]
      rw [hslice, joinCoins_coinSlice m T r']
      simp only [coinSlice, Fin.val_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one, r']
      exact Nat.mod_add_div r.val (2 ^ T)

/-- Exact equivalence splitting `m * T` random bits into `m` independent `T`-bit blocks. -/
def splitCoinsEquiv (m T : Nat) : Fin (2 ^ (m * T)) ≃ (Fin m → Fin (2 ^ T)) where
  toFun := coinSlice m T
  invFun := joinCoins m T
  left_inv := joinCoins_coinSlice m T
  right_inv := fun f => funext (coinSlice_joinCoins m T f)

/-- Assemble two unequal-length coin blocks into a single `Fin (2 ^ (T₁ + T₂))` value. -/
def pairCoins (T₁ T₂ : Nat) (r₁ : Fin (2 ^ T₁)) (r₂ : Fin (2 ^ T₂)) : Fin (2 ^ (T₁ + T₂)) :=
  ⟨r₁.val + 2 ^ T₁ * r₂.val, by
    rw [Nat.pow_add]
    have h1 := r₁.isLt
    have h2 := r₂.isLt
    have hmul : 2 ^ T₁ * r₂.val + 2 ^ T₁ ≤ 2 ^ T₁ * 2 ^ T₂ := by
      calc
        2 ^ T₁ * r₂.val + 2 ^ T₁ = 2 ^ T₁ * (r₂.val + 1) := by ring
        _ ≤ 2 ^ T₁ * 2 ^ T₂ := Nat.mul_le_mul_left _ h2
    omega⟩

/-- Split a `Fin (2 ^ (T₁ + T₂))` value into its lower `T₁` bits and upper `T₂` bits. -/
def unpairCoins (T₁ T₂ : Nat) (r : Fin (2 ^ (T₁ + T₂))) : Fin (2 ^ T₁) × Fin (2 ^ T₂) :=
  (⟨r.val % 2 ^ T₁, Nat.mod_lt _ (Nat.two_pow_pos T₁)⟩,
   ⟨r.val / 2 ^ T₁, by
     have hr : r.val < 2 ^ T₁ * 2 ^ T₂ := Nat.lt_of_lt_of_eq r.isLt (Nat.pow_add 2 T₁ T₂)
     exact Nat.div_lt_of_lt_mul hr⟩)

/-- Exact equivalence splitting `T₁ + T₂` random bits into a pair of `T₁`-bit and `T₂`-bit blocks. -/
def pairCoinsEquiv (T₁ T₂ : Nat) : Fin (2 ^ (T₁ + T₂)) ≃ Fin (2 ^ T₁) × Fin (2 ^ T₂) where
  toFun := unpairCoins T₁ T₂
  invFun := fun p => pairCoins T₁ T₂ p.1 p.2
  left_inv := fun r => by
    ext
    simp only [unpairCoins, pairCoins]
    exact Nat.mod_add_div r.val (2 ^ T₁)
  right_inv := fun p => by
    ext
    · simp [unpairCoins, pairCoins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp [unpairCoins, pairCoins, Nat.add_mul_div_left _ _ (Nat.two_pow_pos T₁),
        Nat.div_eq_of_lt p.1.isLt]

/-- Bitwise XOR on `Fin (2 ^ m)` (identifying `Fin (2 ^ m)` with the hypercube `{0,1}^m`). -/
def xorFin (m : Nat) (x y : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨Nat.xor x.val y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- Bitwise XOR is commutative on `Fin (2 ^ m)`. -/
theorem xorFin_comm (m : Nat) (x y : Fin (2 ^ m)) :
    xorFin m x y = xorFin m y x := by
  ext
  exact Nat.xor_comm x.val y.val

/-- Bitwise XOR is associative on `Fin (2 ^ m)`. -/
theorem xorFin_assoc (m : Nat) (x y z : Fin (2 ^ m)) :
    xorFin m (xorFin m x y) z = xorFin m x (xorFin m y z) := by
  ext
  exact Nat.xor_assoc x.val y.val z.val

/-- Bitwise XOR with the same element twice cancels identically. -/
@[simp] theorem xorFin_cancel_right (m : Nat) (x y : Fin (2 ^ m)) :
    xorFin m (xorFin m x y) y = x := by
  ext
  simp [xorFin]

/-- Bitwise XOR on the left with the same element twice cancels identically. -/
@[simp] theorem xorFin_cancel_left (m : Nat) (x y : Fin (2 ^ m)) :
    xorFin m x (xorFin m x y) = y := by
  ext
  simp [xorFin]

/-- Left translation by `y` under bitwise XOR is a bijection on `Fin (2 ^ m)`. -/
def xorFinEquiv (m : Nat) (y : Fin (2 ^ m)) : Fin (2 ^ m) ≃ Fin (2 ^ m) where
  toFun := fun s => xorFin m y s
  invFun := fun s => xorFin m y s
  left_inv := fun s => xorFin_cancel_left m y s
  right_inv := fun s => xorFin_cancel_left m y s

/-! ## Section 2: Adaptive Oracle Query Trees and Polynomial Bound Algebra -/

/-- Polynomial upper bound `c * (n + 1) ^ d`. -/
def polyBound (c d n : Nat) : Nat :=
  c * (n + 1) ^ d

/-- `polyBound c d` is monotone in input length `n`. -/
theorem polyBound_mono_n {c d n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d)

/-- `polyBound c d` is monotone in both coefficient and exponent. -/
theorem polyBound_mono_cd {c₁ c₂ d₁ d₂ n : Nat} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    polyBound c₁ d₁ n ≤ polyBound c₂ d₂ n :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

/-- Constant `k` is bounded by `polyBound k d n` for every `d` and `n`. -/
theorem const_le_polyBound (k d n : Nat) : k ≤ polyBound k d n := by
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  calc
    k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * (n + 1) ^ d := Nat.mul_le_mul_left k h1

/-- Input length `n` is bounded by `polyBound 1 1 n`. -/
theorem id_le_polyBound (n : Nat) : n ≤ polyBound 1 1 n := by
  simp [polyBound]

/-- Sum of two polynomial bounds is bounded by a single polynomial bound. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂) (max d₁ d₂) n := by
  have h1 : polyBound c₁ d₁ n ≤ polyBound c₁ (max d₁ d₂) n :=
    polyBound_mono_cd le_rfl (le_max_left d₁ d₂)
  have h2 : polyBound c₂ d₂ n ≤ polyBound c₂ (max d₁ d₂) n :=
    polyBound_mono_cd le_rfl (le_max_right d₁ d₂)
  calc
    polyBound c₁ d₁ n + polyBound c₂ d₂ n
        ≤ polyBound c₁ (max d₁ d₂) n + polyBound c₂ (max d₁ d₂) n := Nat.add_le_add h1 h2
    _ = polyBound (c₁ + c₂) (max d₁ d₂) n := by
        simp [polyBound, Nat.add_mul]

/-- Product of two polynomial bounds is an exact polynomial bound. -/
theorem polyBound_mul_eq (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n = polyBound (c₁ * c₂) (d₁ + d₂) n := by
  simp only [polyBound, Nat.pow_add]
  ring

/-- Composition of two polynomial bounds is bounded by a single polynomial bound. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : Nat) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤ polyBound (c₁ * (c₂ + 1) ^ d₁) (d₁ * d₂) n := by
  have hbase : polyBound c₂ d₂ n + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    simp only [polyBound, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (polyBound c₂ d₂ n + 1) ^ d₁ ≤ ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  calc
    polyBound c₁ d₁ (polyBound c₂ d₂ n)
        = c₁ * (polyBound c₂ d₂ n + 1) ^ d₁ := rfl
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.mul_le_mul_left c₁ hpow
    _ = c₁ * ((c₂ + 1) ^ d₁ * ((n + 1) ^ d₂) ^ d₁) := by rw [Nat.mul_pow]
    _ = (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) := by
        rw [← Nat.pow_mul, Nat.mul_comm d₂ d₁, Nat.mul_assoc]
    _ = polyBound (c₁ * (c₂ + 1) ^ d₁) (d₁ * d₂) n := rfl

/-- Adaptive finite oracle decision tree modeling deterministic query computation. -/
inductive QueryTree where
  -- Halt and output Boolean `b`.
  | ret (b : Bool) : QueryTree
  -- Query the oracle on word `q`, branching to `onFalse` or `onTrue`.
  | query (q : Word) (onFalse onTrue : QueryTree) : QueryTree
  deriving DecidableEq

namespace QueryTree

/-- Evaluate an adaptive `QueryTree` against oracle `A`. -/
def eval (A : Oracle) : QueryTree → Bool
  | ret b => b
  | query q onFalse onTrue => if A q then eval A onTrue else eval A onFalse

/-- Maximum number of oracle queries along any branch of the tree. -/
def depth : QueryTree → Nat
  | ret _ => 0
  | query _ onFalse onTrue => 1 + max (depth onFalse) (depth onTrue)

/-- Maximum bit-length of any word queried anywhere in the tree. -/
def maxQueryLen : QueryTree → Nat
  | ret _ => 0
  | query q onFalse onTrue => max q.length (max (maxQueryLen onFalse) (maxQueryLen onTrue))

/-- Exact sequence of oracle queries issued along execution under oracle `A`. -/
def trace (A : Oracle) : QueryTree → List Word
  | ret _ => []
  | query q onFalse onTrue => q :: (if A q then trace A onTrue else trace A onFalse)

/-- Execution trace length never exceeds `depth`. -/
theorem trace_length_le_depth (A : Oracle) : ∀ t : QueryTree, (trace A t).length ≤ t.depth
  | ret _ => le_rfl
  | query q onFalse onTrue => by
      simp only [trace, List.length_cons, depth]
      cases A q <;> simp only [↓reduceIte, Bool.false_eq_true]
      · have ih := trace_length_le_depth A onFalse
        omega
      · have ih := trace_length_le_depth A onTrue
        omega

/-- Every word queried in `trace A t` has length at most `t.maxQueryLen`. -/
theorem mem_trace_length_le (A : Oracle) :
    ∀ (t : QueryTree) {q : Word}, q ∈ trace A t → q.length ≤ t.maxQueryLen
  | ret _, _, h => by simp [trace] at h
  | query q₀ onFalse onTrue, q, h => by
      simp only [trace, List.mem_cons] at h
      rcases h with rfl | htail
      · exact le_max_left _ _
      · by_cases hq : A q₀ = true
        · simp only [hq] at htail
          exact le_trans (mem_trace_length_le A onTrue htail)
            (le_trans (le_max_right _ _) (le_max_right _ _))
        · simp only [hq] at htail
          exact le_trans (mem_trace_length_le A onFalse htail)
            (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Locality: if two oracles agree on every word queried in `trace A t`, then they produce
the exact same evaluation output and execution trace. -/
theorem eval_and_trace_eq_of_trace_agree {A B : Oracle} :
    ∀ t : QueryTree, (∀ q ∈ trace A t, A q = B q) →
      eval A t = eval B t ∧ trace A t = trace B t
  | ret _, _ => ⟨rfl, rfl⟩
  | query q onFalse onTrue, h => by
      have hq : A q = B q := h q (by simp [trace])
      have htail : ∀ q' ∈ (if A q then trace A onTrue else trace A onFalse), A q' = B q' := by
        intro q' hmem
        exact h q' (by simp [trace, hmem])
      cases hAq : A q
      · have hBq : B q = false := by rw [← hq, hAq]
        simp only [hAq, Bool.false_eq_true, ↓reduceIte] at htail
        have ih := eval_and_trace_eq_of_trace_agree onFalse htail
        simp [eval, trace, hAq, hBq, ih.1, ih.2]
      · have hBq : B q = true := by rw [← hq, hAq]
        simp only [hAq, ↓reduceIte] at htail
        have ih := eval_and_trace_eq_of_trace_agree onTrue htail
        simp [eval, trace, hAq, hBq, ih.1, ih.2]

/-- Evaluation locality corollary: agreeing on `trace A t` implies identical `eval`. -/
theorem eval_eq_of_trace_agree {A B : Oracle} (t : QueryTree)
    (h : ∀ q ∈ trace A t, A q = B q) : eval A t = eval B t :=
  (eval_and_trace_eq_of_trace_agree t h).1

/-- Length-bounded locality: if two oracles agree on all words of length `≤ t.maxQueryLen`,
then `t` evaluates identically under both oracles. -/
theorem eval_eq_of_len_agree {A B : Oracle} (t : QueryTree)
    (h : ∀ q : Word, q.length ≤ t.maxQueryLen → A q = B q) : eval A t = eval B t :=
  eval_eq_of_trace_agree t fun q hq => h q (mem_trace_length_le A t hq)

/-- Negate the Boolean output of a query tree without changing its queries. -/
def notTree : QueryTree → QueryTree
  | ret b => ret (!b)
  | query q onFalse onTrue => query q (notTree onFalse) (notTree onTrue)

/-- `notTree` negates `eval`. -/
@[simp] theorem eval_notTree (A : Oracle) : ∀ t : QueryTree, (notTree t).eval A = !(t.eval A)
  | ret _ => rfl
  | query q onFalse onTrue => by
      simp only [notTree, eval]
      cases A q <;> simp [eval_notTree]

/-- `notTree` preserves `depth`. -/
@[simp] theorem depth_notTree : ∀ t : QueryTree, (notTree t).depth = t.depth
  | ret _ => rfl
  | query _ onFalse onTrue => by simp [notTree, depth, depth_notTree]

/-- `notTree` preserves `maxQueryLen`. -/
@[simp] theorem maxQueryLen_notTree : ∀ t : QueryTree, (notTree t).maxQueryLen = t.maxQueryLen
  | ret _ => rfl
  | query _ onFalse onTrue => by simp [notTree, maxQueryLen, maxQueryLen_notTree]

/-- Sequentially evaluate `t` and pass its Boolean result to continuation `k`. -/
def seqTree : QueryTree → (Bool → QueryTree) → QueryTree
  | ret b, k => k b
  | query q onFalse onTrue, k => query q (seqTree onFalse k) (seqTree onTrue k)

/-- Evaluation of `seqTree`. -/
@[simp] theorem eval_seqTree (A : Oracle) :
    ∀ (t : QueryTree) (k : Bool → QueryTree), (seqTree t k).eval A = (k (t.eval A)).eval A
  | ret _, _ => rfl
  | query q onFalse onTrue, k => by
      simp only [seqTree, eval]
      cases A q <;> simp [eval_seqTree]

/-- Depth bound of `seqTree`. -/
theorem depth_seqTree_le :
    ∀ (t : QueryTree) (k : Bool → QueryTree),
      (seqTree t k).depth ≤ t.depth + max (k false).depth (k true).depth
  | ret false, k => by simp [seqTree, depth]
  | ret true, k => by simp [seqTree, depth]
  | query _ onFalse onTrue, k => by
      simp only [seqTree, depth]
      have h1 := depth_seqTree_le onFalse k
      have h2 := depth_seqTree_le onTrue k
      omega

/-- Maximum query length bound of `seqTree`. -/
theorem maxQueryLen_seqTree_le :
    ∀ (t : QueryTree) (k : Bool → QueryTree),
      (seqTree t k).maxQueryLen ≤
        max t.maxQueryLen (max (k false).maxQueryLen (k true).maxQueryLen)
  | ret false, k => by simp [seqTree, maxQueryLen]
  | ret true, k => by simp [seqTree, maxQueryLen]
  | query _ onFalse onTrue, k => by
      simp only [seqTree, maxQueryLen]
      have h1 := maxQueryLen_seqTree_le onFalse k
      have h2 := maxQueryLen_seqTree_le onTrue k
      omega

/-- Sequential conjunction of two query trees. -/
def andTree (t₁ t₂ : QueryTree) : QueryTree :=
  seqTree t₁ fun b => if b then t₂ else ret false

/-- Sequential disjunction of two query trees. -/
def orTree (t₁ t₂ : QueryTree) : QueryTree :=
  seqTree t₁ fun b => if b then ret true else t₂

/-- Evaluation of `andTree`. -/
@[simp] theorem eval_andTree (A : Oracle) (t₁ t₂ : QueryTree) :
    (andTree t₁ t₂).eval A = (t₁.eval A && t₂.eval A) := by
  simp only [andTree, eval_seqTree]
  cases t₁.eval A <;> simp [eval]

/-- Evaluation of `orTree`. -/
@[simp] theorem eval_orTree (A : Oracle) (t₁ t₂ : QueryTree) :
    (orTree t₁ t₂).eval A = (t₁.eval A || t₂.eval A) := by
  simp only [orTree, eval_seqTree]
  cases t₁.eval A <;> simp [eval]

/-- Depth bound for `andTree`. -/
theorem depth_andTree_le (t₁ t₂ : QueryTree) : (andTree t₁ t₂).depth ≤ t₁.depth + t₂.depth := by
  have h := depth_seqTree_le t₁ (fun b => if b then t₂ else ret false)
  simpa [andTree, depth] using h

/-- Depth bound for `orTree`. -/
theorem depth_orTree_le (t₁ t₂ : QueryTree) : (orTree t₁ t₂).depth ≤ t₁.depth + t₂.depth := by
  have h := depth_seqTree_le t₁ (fun b => if b then ret true else t₂)
  simpa [orTree, depth] using h

/-- Maximum query length bound for `andTree`. -/
theorem maxQueryLen_andTree_le (t₁ t₂ : QueryTree) :
    (andTree t₁ t₂).maxQueryLen ≤ max t₁.maxQueryLen t₂.maxQueryLen := by
  have h := maxQueryLen_seqTree_le t₁ (fun b => if b then t₂ else ret false)
  simpa [andTree, maxQueryLen] using h

/-- Maximum query length bound for `orTree`. -/
theorem maxQueryLen_orTree_le (t₁ t₂ : QueryTree) :
    (orTree t₁ t₂).maxQueryLen ≤ max t₁.maxQueryLen t₂.maxQueryLen := by
  have h := maxQueryLen_seqTree_le t₁ (fun b => if b then ret true else t₂)
  simpa [orTree, maxQueryLen] using h

/-- Disjunction over a list of query trees. -/
def foldOrTree : List QueryTree → QueryTree
  | [] => ret false
  | t :: ts => orTree t (foldOrTree ts)

/-- Conjunction over a list of query trees. -/
def foldAndTree : List QueryTree → QueryTree
  | [] => ret true
  | t :: ts => andTree t (foldAndTree ts)

/-- Evaluation of `foldOrTree` equals `ts.any (eval A)`. -/
@[simp] theorem eval_foldOrTree (A : Oracle) :
    ∀ ts : List QueryTree, (foldOrTree ts).eval A = ts.any (fun t => t.eval A)
  | [] => rfl
  | t :: ts => by simp [foldOrTree, eval_foldOrTree]

/-- Evaluation of `foldAndTree` equals `ts.all (eval A)`. -/
@[simp] theorem eval_foldAndTree (A : Oracle) :
    ∀ ts : List QueryTree, (foldAndTree ts).eval A = ts.all (fun t => t.eval A)
  | [] => rfl
  | t :: ts => by simp [foldAndTree, eval_foldAndTree]

/-- Depth bound for `foldOrTree` when every element has depth `≤ D`. -/
theorem depth_foldOrTree_le {D : Nat} :
    ∀ ts : List QueryTree, (∀ t ∈ ts, t.depth ≤ D) → (foldOrTree ts).depth ≤ ts.length * D
  | [], _ => by simp [foldOrTree, depth]
  | t :: ts, h => by
      have ht : t.depth ≤ D := h t (List.mem_cons_self ..)
      have hts : (foldOrTree ts).depth ≤ ts.length * D :=
        depth_foldOrTree_le ts fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := depth_orTree_le t (foldOrTree ts)
      simp only [foldOrTree, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Depth bound for `foldAndTree` when every element has depth `≤ D`. -/
theorem depth_foldAndTree_le {D : Nat} :
    ∀ ts : List QueryTree, (∀ t ∈ ts, t.depth ≤ D) → (foldAndTree ts).depth ≤ ts.length * D
  | [], _ => by simp [foldAndTree, depth]
  | t :: ts, h => by
      have ht : t.depth ≤ D := h t (List.mem_cons_self ..)
      have hts : (foldAndTree ts).depth ≤ ts.length * D :=
        depth_foldAndTree_le ts fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := depth_andTree_le t (foldAndTree ts)
      simp only [foldAndTree, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Maximum query length bound for `foldOrTree`. -/
theorem maxQueryLen_foldOrTree_le {L : Nat} :
    ∀ ts : List QueryTree, (∀ t ∈ ts, t.maxQueryLen ≤ L) → (foldOrTree ts).maxQueryLen ≤ L
  | [], _ => by simp [foldOrTree, maxQueryLen]
  | t :: ts, h => by
      have ht : t.maxQueryLen ≤ L := h t (List.mem_cons_self ..)
      have hts : (foldOrTree ts).maxQueryLen ≤ L :=
        maxQueryLen_foldOrTree_le ts fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := maxQueryLen_orTree_le t (foldOrTree ts)
      simp only [foldOrTree]
      omega

/-- Maximum query length bound for `foldAndTree`. -/
theorem maxQueryLen_foldAndTree_le {L : Nat} :
    ∀ ts : List QueryTree, (∀ t ∈ ts, t.maxQueryLen ≤ L) → (foldAndTree ts).maxQueryLen ≤ L
  | [], _ => by simp [foldAndTree, maxQueryLen]
  | t :: ts, h => by
      have ht : t.maxQueryLen ≤ L := h t (List.mem_cons_self ..)
      have hts : (foldAndTree ts).maxQueryLen ≤ L :=
        maxQueryLen_foldAndTree_le ts fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := maxQueryLen_andTree_le t (foldAndTree ts)
      simp only [foldAndTree]
      omega

/-- Count how many trees in `ts` evaluate to `true` and return `decide (thresh ≤ acc + count)`. -/
def countTrueTree : List QueryTree → Nat → Nat → QueryTree
  | [], acc, thresh => ret (decide (thresh ≤ acc))
  | t :: ts, acc, thresh =>
      seqTree t fun b => countTrueTree ts (if b then acc + 1 else acc) thresh

/-- Exact evaluation semantics of `countTrueTree`. -/
theorem eval_countTrueTree (A : Oracle) :
    ∀ (ts : List QueryTree) (acc thresh : Nat),
      (countTrueTree ts acc thresh).eval A =
        decide (thresh ≤ acc + (ts.filter fun t => t.eval A).length)
  | [], acc, thresh => by simp [countTrueTree, eval]
  | t :: ts, acc, thresh => by
      simp only [countTrueTree, eval_seqTree, eval_countTrueTree, List.filter_cons]
      cases t.eval A <;> simp
      omega

/-- Depth bound for `countTrueTree` when every tree in `ts` has depth `≤ D`. -/
theorem depth_countTrueTree_le {D : Nat} :
    ∀ (ts : List QueryTree) (acc thresh : Nat),
      (∀ t ∈ ts, t.depth ≤ D) → (countTrueTree ts acc thresh).depth ≤ ts.length * D
  | [], _, _, _ => by simp [countTrueTree, depth]
  | t :: ts, acc, thresh, h => by
      have ht : t.depth ≤ D := h t (List.mem_cons_self ..)
      have hf : (countTrueTree ts acc thresh).depth ≤ ts.length * D :=
        depth_countTrueTree_le ts acc thresh fun u hu => h u (List.mem_cons_of_mem _ hu)
      have htr : (countTrueTree ts (acc + 1) thresh).depth ≤ ts.length * D :=
        depth_countTrueTree_le ts (acc + 1) thresh fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := depth_seqTree_le t
        (fun b => countTrueTree ts (if b then acc + 1 else acc) thresh)
      simp only [countTrueTree, List.length_cons, Nat.add_mul, Nat.one_mul]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega

/-- Maximum query length bound for `countTrueTree`. -/
theorem maxQueryLen_countTrueTree_le {L : Nat} :
    ∀ (ts : List QueryTree) (acc thresh : Nat),
      (∀ t ∈ ts, t.maxQueryLen ≤ L) → (countTrueTree ts acc thresh).maxQueryLen ≤ L
  | [], _, _, _ => by simp [countTrueTree, maxQueryLen]
  | t :: ts, acc, thresh, h => by
      have ht : t.maxQueryLen ≤ L := h t (List.mem_cons_self ..)
      have hf : (countTrueTree ts acc thresh).maxQueryLen ≤ L :=
        maxQueryLen_countTrueTree_le ts acc thresh fun u hu => h u (List.mem_cons_of_mem _ hu)
      have htr : (countTrueTree ts (acc + 1) thresh).maxQueryLen ≤ L :=
        maxQueryLen_countTrueTree_le ts (acc + 1) thresh fun u hu => h u (List.mem_cons_of_mem _ hu)
      have hstep := maxQueryLen_seqTree_le t
        (fun b => countTrueTree ts (if b then acc + 1 else acc) thresh)
      simp only [countTrueTree]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega

/-- Majority vote over a list of `2 * k + 1` query trees (true iff `≥ k + 1` evaluate true). -/
def majTree (ts : List QueryTree) : QueryTree :=
  countTrueTree ts 0 (ts.length / 2 + 1)

/-- Map a query word transformation across every query node of a `QueryTree`. -/
def mapQuery (f : Word → Word) : QueryTree → QueryTree
  | ret b => ret b
  | query q onFalse onTrue => query (f q) (mapQuery f onFalse) (mapQuery f onTrue)

/-- Evaluation of `mapQuery f t` against `A` equals evaluation of `t` against `A ∘ f`. -/
@[simp] theorem eval_mapQuery (f : Word → Word) (A : Oracle) :
    ∀ t : QueryTree, (mapQuery f t).eval A = t.eval (fun q => A (f q))
  | ret _ => rfl
  | query q onFalse onTrue => by
      simp only [mapQuery, eval]
      by_cases h : A (f q) = true <;> simp [h, eval_mapQuery]

/-- `mapQuery` preserves `depth`. -/
@[simp] theorem depth_mapQuery (f : Word → Word) : ∀ t : QueryTree, (mapQuery f t).depth = t.depth
  | ret _ => rfl
  | query _ onFalse onTrue => by simp [mapQuery, depth, depth_mapQuery]

/-- `mapQuery` bound when `f` adds at most `δ` bits to word length. -/
theorem maxQueryLen_mapQuery_le {f : Word → Word} {δ : Nat}
    (hf : ∀ w, (f w).length ≤ w.length + δ) :
    ∀ t : QueryTree, (mapQuery f t).maxQueryLen ≤ t.maxQueryLen + δ
  | ret _ => by simp [mapQuery, maxQueryLen]
  | query q onFalse onTrue => by
      simp only [mapQuery, maxQueryLen]
      have hq := hf q
      have h1 := maxQueryLen_mapQuery_le hf onFalse
      have h2 := maxQueryLen_mapQuery_le hf onTrue
      omega

/-- Substitute every oracle query `q` in `t` with the sub-tree `sub q`. -/
def composeTree : QueryTree → (Word → QueryTree) → QueryTree
  | ret b, _ => ret b
  | query q onFalse onTrue, sub =>
      seqTree (sub q) fun b => if b then composeTree onTrue sub else composeTree onFalse sub

/-- Evaluation of `composeTree t sub` under `A` equals evaluating `t` under `fun q => (sub q).eval A`. -/
@[simp] theorem eval_composeTree (A : Oracle) (sub : Word → QueryTree) :
    ∀ t : QueryTree, (composeTree t sub).eval A = t.eval (fun q => (sub q).eval A)
  | ret _ => rfl
  | query q onFalse onTrue => by
      simp only [composeTree, eval_seqTree, eval]
      by_cases h : (sub q).eval A = true <;> simp [h, eval_composeTree]

/-- Depth bound of `composeTree` when every queried sub-tree has depth `≤ D`. -/
theorem depth_composeTree_le {sub : Word → QueryTree} {D : Nat} :
    ∀ t : QueryTree,
      (∀ q : Word, q.length ≤ t.maxQueryLen → (sub q).depth ≤ D) →
      (composeTree t sub).depth ≤ t.depth * D
  | ret _, _ => by simp [composeTree, depth]
  | query q onFalse onTrue, h => by
      have hq : (sub q).depth ≤ D := h q (le_max_left _ _)
      have h1 : (composeTree onFalse sub).depth ≤ onFalse.depth * D :=
        depth_composeTree_le onFalse fun w hw =>
          h w (le_trans hw (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 : (composeTree onTrue sub).depth ≤ onTrue.depth * D :=
        depth_composeTree_le onTrue fun w hw =>
          h w (le_trans hw (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hstep := depth_seqTree_le (sub q)
        (fun b => if b then composeTree onTrue sub else composeTree onFalse sub)
      simp only [composeTree, depth, Nat.add_mul, Nat.one_mul]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hmax : max (onFalse.depth * D) (onTrue.depth * D) ≤ max onFalse.depth onTrue.depth * D := by
        exact max_le (Nat.mul_le_mul_right D (le_max_left _ _))
          (Nat.mul_le_mul_right D (le_max_right _ _))
      omega

/-- Maximum query length bound of `composeTree`. -/
theorem maxQueryLen_composeTree_le {sub : Word → QueryTree} {L : Nat} :
    ∀ t : QueryTree,
      (∀ q : Word, q.length ≤ t.maxQueryLen → (sub q).maxQueryLen ≤ L) →
      (composeTree t sub).maxQueryLen ≤ L
  | ret _, _ => by simp [composeTree, maxQueryLen]
  | query q onFalse onTrue, h => by
      have hq : (sub q).maxQueryLen ≤ L := h q (le_max_left _ _)
      have h1 : (composeTree onFalse sub).maxQueryLen ≤ L :=
        maxQueryLen_composeTree_le onFalse fun w hw =>
          h w (le_trans hw (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 : (composeTree onTrue sub).maxQueryLen ≤ L :=
        maxQueryLen_composeTree_le onTrue fun w hw =>
          h w (le_trans hw (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hstep := maxQueryLen_seqTree_le (sub q)
        (fun b => if b then composeTree onTrue sub else composeTree onFalse sub)
      simp only [composeTree]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega

/-- Compile a query tree written against `oracleSum A E` into a tree against `A` alone
by routing `false :: q` directly to `A q`, `true :: q` to `sub q`, and `[]` to `ret false`. -/
def composeAuxTree (t : QueryTree) (sub : Word → QueryTree) : QueryTree :=
  composeTree t fun
    | [] => ret false
    | false :: w => query w (ret false) (ret true)
    | true :: w => sub w

/-- Exact evaluation semantics of `composeAuxTree`. -/
@[simp] theorem eval_composeAuxTree (A : Oracle) (sub : Word → QueryTree) (t : QueryTree) :
    (composeAuxTree t sub).eval A = t.eval (oracleSum A fun q => (sub q).eval A) := by
  unfold composeAuxTree
  rw [eval_composeTree]
  congr 1
  funext q
  cases q with
  | nil => rfl
  | cons b w =>
      cases b
      · simp [oracleSum, eval]
      · simp [oracleSum]

/-- Depth bound of `composeAuxTree` when every sub-tree has depth `≤ D` (with `1 ≤ D`). -/
theorem depth_composeAuxTree_le {sub : Word → QueryTree} {D : Nat} (hD : 1 ≤ D) (t : QueryTree)
    (hsub : ∀ w : Word, w.length ≤ t.maxQueryLen → (sub w).depth ≤ D) :
    (composeAuxTree t sub).depth ≤ t.depth * D := by
  refine depth_composeTree_le t ?_
  intro q hq
  cases q with
  | nil => simp [depth]
  | cons b w =>
      cases b
      · simp [depth]; exact hD
      · exact hsub w (by simp at hq; omega)

/-- Maximum query length bound of `composeAuxTree`. -/
theorem maxQueryLen_composeAuxTree_le {sub : Word → QueryTree} {L : Nat} (t : QueryTree)
    (htL : t.maxQueryLen ≤ L)
    (hsub : ∀ w : Word, w.length ≤ t.maxQueryLen → (sub w).maxQueryLen ≤ L) :
    (composeAuxTree t sub).maxQueryLen ≤ L := by
  refine maxQueryLen_composeTree_le t ?_
  intro q hq
  cases q with
  | nil => simp [maxQueryLen]
  | cons b w =>
      cases b
      · simp [maxQueryLen] at hq ⊢; omega
      · exact hsub w (by simp at hq; omega)

end QueryTree

/-! ## Section 3: Clocked Probabilistic Oracle Machines and Relativized Classes -/

/-- A clocked, oracle-capable probabilistic polynomial-time machine whose coins, query count,
and maximum query length are all bounded by `polyBound polyCoeff polyExp n`. -/
structure ProbOracleMachine where
  -- Polynomial bound coefficient `c`.
  polyCoeff : Nat
  -- Polynomial bound exponent `d`.
  polyExp : Nat
  -- Number of random coin bits consumed on inputs of length `n`.
  coinBound : Nat → Nat
  -- Coin length obeys the polynomial time bound.
  coinBound_le : ∀ n, coinBound n ≤ polyBound polyCoeff polyExp n
  -- Deterministic adaptive query tree produced on input `x` and coin string `r`.
  tree : (x : Word) → Fin (2 ^ coinBound x.length) → QueryTree
  -- Number of oracle queries along any path obeys the polynomial time bound.
  depth_le : ∀ x r, (tree x r).depth ≤ polyBound polyCoeff polyExp x.length
  -- Maximum query length obeys the polynomial time bound.
  qlen_le : ∀ x r, (tree x r).maxQueryLen ≤ polyBound polyCoeff polyExp x.length

/-- Polynomial time/query/coin bound of `M` on inputs of length `n`. -/
def ProbOracleMachine.timeBound (M : ProbOracleMachine) (n : Nat) : Nat :=
  polyBound M.polyCoeff M.polyExp n

/-- Execute `M` with oracle `A` on input `x` and coin string `r`. -/
def evalRun (M : ProbOracleMachine) (A : Oracle) (x : Word)
    (r : Fin (2 ^ M.coinBound x.length)) : Bool :=
  (M.tree x r).eval A

/-- Number of accepting coin strings of `M` with oracle `A` on input `x`. -/
def accCount (M : ProbOracleMachine) (A : Oracle) (x : Word) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) => evalRun M A x r = true).card

/-- Exact rational acceptance probability of `M` with oracle `A` on input `x`. -/
def accProb (M : ProbOracleMachine) (A : Oracle) (x : Word) : ℚ :=
  (accCount M A x : ℚ) / (2 ^ M.coinBound x.length : ℚ)

/-- Acceptance count is at most `2 ^ M.coinBound x.length`. -/
theorem accCount_le (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    accCount M A x ≤ 2 ^ M.coinBound x.length := by
  calc
    accCount M A x ≤ (Finset.univ : Finset (Fin (2 ^ M.coinBound x.length))).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ M.coinBound x.length := by simp

/-- Acceptance probability is always nonnegative. -/
theorem accProb_nonneg (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    0 ≤ accProb M A x := by
  unfold accProb
  positivity

/-- Acceptance probability is at most `1`. -/
theorem accProb_le_one (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    accProb M A x ≤ 1 := by
  unfold accProb
  have hpos : (0 : ℚ) < (2 ^ M.coinBound x.length : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast accCount_le M A x

/-- `0 < accProb M A x` iff there exists an accepting coin string. -/
theorem accProb_pos_iff (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    0 < accProb M A x ↔ ∃ r : Fin (2 ^ M.coinBound x.length), evalRun M A x r = true := by
  unfold accProb accCount
  have hpos : (0 : ℚ) < (2 ^ M.coinBound x.length : ℚ) := by positivity
  rw [div_pos_iff_of_pos_right hpos, Nat.cast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

/-- `accProb M A x = 0` iff every coin string rejects. -/
theorem accProb_eq_zero_iff (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    accProb M A x = 0 ↔ ∀ r : Fin (2 ^ M.coinBound x.length), evalRun M A x r = false := by
  unfold accProb accCount
  have hne : (2 ^ M.coinBound x.length : ℚ) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp [hne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `accProb M A x = 1` iff every coin string accepts. -/
theorem accProb_eq_one_iff (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    accProb M A x = 1 ↔ ∀ r : Fin (2 ^ M.coinBound x.length), evalRun M A x r = true := by
  unfold accProb accCount
  have hne : (2 ^ M.coinBound x.length : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hne]
  constructor
  · intro h r
    have hcard :
        (Finset.univ.filter fun s : Fin (2 ^ M.coinBound x.length) =>
          evalRun M A x s = true).card =
        (Finset.univ : Finset (Fin (2 ^ M.coinBound x.length))).card := by
      have hnat :
          (Finset.univ.filter fun s : Fin (2 ^ M.coinBound x.length) =>
            evalRun M A x s = true).card = 2 ^ M.coinBound x.length := by
        exact_mod_cast h
      simpa using hnat
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    have hmem : r ∈ Finset.univ.filter fun s : Fin (2 ^ M.coinBound x.length) =>
        evalRun M A x s = true := by
      rw [heq]
      exact Finset.mem_univ r
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have hfilt :
        (Finset.univ.filter fun s : Fin (2 ^ M.coinBound x.length) =>
          evalRun M A x s = true) = Finset.univ := by
      ext s
      simp [hall s]
    rw [hfilt]
    simp

/-- Negate the Boolean output of a `ProbOracleMachine`. -/
def complementMachine (M : ProbOracleMachine) : ProbOracleMachine where
  polyCoeff := M.polyCoeff
  polyExp := M.polyExp
  coinBound := M.coinBound
  coinBound_le := M.coinBound_le
  tree := fun x r => (M.tree x r).notTree
  depth_le := fun x r => by simpa using M.depth_le x r
  qlen_le := fun x r => by simpa using M.qlen_le x r

/-- `complementMachine` complements acceptance probability to `1 - accProb M A x`. -/
theorem accProb_complement (M : ProbOracleMachine) (A : Oracle) (x : Word) :
    accProb (complementMachine M) A x = 1 - accProb M A x := by
  unfold accProb accCount complementMachine evalRun
  simp only [QueryTree.eval_notTree, Bool.not_eq_true']
  have hsum :
      (Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) =>
        (M.tree x r).eval A = false).card +
      (Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) =>
        (M.tree x r).eval A = true).card = 2 ^ M.coinBound x.length := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ M.coinBound x.length))))
      (p := fun r => (M.tree x r).eval A = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hsumQ :
      ((Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) =>
        (M.tree x r).eval A = false).card : ℚ) +
      ((Finset.univ.filter fun r : Fin (2 ^ M.coinBound x.length) =>
        (M.tree x r).eval A = true).card : ℚ) = (2 ^ M.coinBound x.length : ℚ) := by
    exact_mod_cast hsum
  have hne : (2 ^ M.coinBound x.length : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Lift a machine querying `A` into a machine querying `oracleSum A E` (ignoring `E`). -/
def liftToBaseOracle (M : ProbOracleMachine) : ProbOracleMachine where
  polyCoeff := M.polyCoeff + 1
  polyExp := M.polyExp
  coinBound := M.coinBound
  coinBound_le := fun n =>
    le_trans (M.coinBound_le n) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  tree := fun x r => (M.tree x r).mapQuery (fun w => false :: w)
  depth_le := fun x r => by
    simp only [QueryTree.depth_mapQuery]
    exact le_trans (M.depth_le x r) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  qlen_le := fun x r => by
    have h1 := QueryTree.maxQueryLen_mapQuery_le (f := fun w => false :: w) (δ := 1)
      (fun w => by simp) (M.tree x r)
    have h2 := M.qlen_le x r
    have h3 : 1 ≤ (x.length + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [polyBound, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- `liftToBaseOracle M` has identical acceptance probability against `oracleSum A E` as `M` against `A`. -/
@[simp] theorem accProb_liftToBaseOracle (M : ProbOracleMachine) (A E : Oracle) (x : Word) :
    accProb (liftToBaseOracle M) (oracleSum A E) x = accProb M A x := by
  unfold accProb accCount liftToBaseOracle evalRun
  simp [oracleSum]

/-- Lift a machine querying `E` into a machine querying `oracleSum A E` (ignoring `A`). -/
def liftToAuxOracle (M : ProbOracleMachine) : ProbOracleMachine where
  polyCoeff := M.polyCoeff + 1
  polyExp := M.polyExp
  coinBound := M.coinBound
  coinBound_le := fun n =>
    le_trans (M.coinBound_le n) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  tree := fun x r => (M.tree x r).mapQuery (fun w => true :: w)
  depth_le := fun x r => by
    simp only [QueryTree.depth_mapQuery]
    exact le_trans (M.depth_le x r) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  qlen_le := fun x r => by
    have h1 := QueryTree.maxQueryLen_mapQuery_le (f := fun w => true :: w) (δ := 1)
      (fun w => by simp) (M.tree x r)
    have h2 := M.qlen_le x r
    have h3 : 1 ≤ (x.length + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [polyBound, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- `liftToAuxOracle M` has identical acceptance probability against `oracleSum A E` as `M` against `E`. -/
@[simp] theorem accProb_liftToAuxOracle (M : ProbOracleMachine) (A E : Oracle) (x : Word) :
    accProb (liftToAuxOracle M) (oracleSum A E) x = accProb M E x := by
  unfold accProb accCount liftToAuxOracle evalRun
  simp [oracleSum]

/-- `M` deterministically decides `L` relative to `A` (uses `0` coin bits and exact output). -/
def DecidesDet (M : ProbOracleMachine) (A : Oracle) (L : Language) : Prop :=
  (∀ n, M.coinBound n = 0) ∧
    ∀ x, accProb M A x = if L x then 1 else 0

/-- `M` decides `L` relative to `A` with two-sided error at most `ε`. -/
def DecidesWithError (M : ProbOracleMachine) (A : Oracle) (L : Language) (ε : ℚ) : Prop :=
  ∀ x, (L x = true → 1 - ε ≤ accProb M A x) ∧ (L x = false → accProb M A x ≤ ε)

/-- `M` decides `L` in `RP^A` (one-sided false-negative error `≤ 1/2`, zero false positives). -/
def DecidesRP (M : ProbOracleMachine) (A : Oracle) (L : Language) : Prop :=
  ∀ x, (L x = true → (1 / 2 : ℚ) ≤ accProb M A x) ∧ (L x = false → accProb M A x = 0)

/-- `M` decides `L` in `coRP^A` (zero false negatives, one-sided false-positive error `≤ 1/2`). -/
def DecidesCoRP (M : ProbOracleMachine) (A : Oracle) (L : Language) : Prop :=
  ∀ x, (L x = true → accProb M A x = 1) ∧ (L x = false → accProb M A x ≤ (1 / 2 : ℚ))

/-- `M` decides `L` in `BPP^A` (two-sided error `≤ 1/3`). -/
def DecidesBPP (M : ProbOracleMachine) (A : Oracle) (L : Language) : Prop :=
  DecidesWithError M A L (1 / 3)

/-- `M` decides promise problem `P` in `PromiseRP^A`. -/
def DecidesPromiseRP (M : ProbOracleMachine) (A : Oracle) (P : PromiseProblem) : Prop :=
  (∀ x, P.yes x → (1 / 2 : ℚ) ≤ accProb M A x) ∧ (∀ x, P.no x → accProb M A x = 0)

/-- `M` decides promise problem `P` in `PromiseBPP^A`. -/
def DecidesPromiseBPP (M : ProbOracleMachine) (A : Oracle) (P : PromiseProblem) : Prop :=
  (∀ x, P.yes x → (2 / 3 : ℚ) ≤ accProb M A x) ∧ (∀ x, P.no x → accProb M A x ≤ (1 / 3 : ℚ))

/-- `M` decides `L` in `NP^A` (exists accepting witness iff `L x = true`). -/
def DecidesNP (M : ProbOracleMachine) (A : Oracle) (L : Language) : Prop :=
  ∀ x, L x = true ↔ 0 < accProb M A x

/-- Relativized deterministic polynomial time `P^A`. -/
def InP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ProbOracleMachine, DecidesDet M A L

/-- Relativized one-sided randomized polynomial time `RP^A`. -/
def InRP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ProbOracleMachine, DecidesRP M A L

/-- Relativized co-one-sided randomized polynomial time `coRP^A`. -/
def InCoRP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ProbOracleMachine, DecidesCoRP M A L

/-- Relativized zero-error probabilistic polynomial time `ZPP^A = RP^A ∩ coRP^A`. -/
def InZPP (A : Oracle) (L : Language) : Prop :=
  InRP A L ∧ InCoRP A L

/-- Relativized bounded-error probabilistic polynomial time `BPP^A`. -/
def InBPP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ProbOracleMachine, DecidesBPP M A L

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNP (A : Oracle) (L : Language) : Prop :=
  ∃ M : ProbOracleMachine, DecidesNP M A L

/-- Relativized co-nondeterministic polynomial time `coNP^A`. -/
def InCoNP (A : Oracle) (L : Language) : Prop :=
  InNP A (fun x => !(L x))

/-- Relativized promise one-sided randomized polynomial time `PromiseRP^A`. -/
def InPromiseRP (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ M : ProbOracleMachine, DecidesPromiseRP M A P

/-- Relativized promise bounded-error polynomial time `PromiseBPP^A`. -/
def InPromiseBPP (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ M : ProbOracleMachine, DecidesPromiseBPP M A P

/-- Polynomial-time alternating verifier with two polynomial witness blocks. -/
structure AlternatingVerifier where
  -- Polynomial bound coefficient `c`.
  polyCoeff : Nat
  -- Polynomial bound exponent `d`.
  polyExp : Nat
  -- Outer witness bit-length bound.
  witBound₁ : Nat → Nat
  -- Inner witness bit-length bound.
  witBound₂ : Nat → Nat
  -- Outer witness length obeys the polynomial bound.
  witBound₁_le : ∀ n, witBound₁ n ≤ polyBound polyCoeff polyExp n
  -- Inner witness length obeys the polynomial bound.
  witBound₂_le : ∀ n, witBound₂ n ≤ polyBound polyCoeff polyExp n
  -- Deterministic polynomial-time oracle query tree on `(x, y, z)`.
  tree : (x : Word) → Fin (2 ^ witBound₁ x.length) → Fin (2 ^ witBound₂ x.length) → QueryTree
  -- Query depth bound.
  depth_le : ∀ x y z, (tree x y z).depth ≤ polyBound polyCoeff polyExp x.length
  -- Query length bound.
  qlen_le : ∀ x y z, (tree x y z).maxQueryLen ≤ polyBound polyCoeff polyExp x.length

/-- Relativized second-level existential polynomial hierarchy `Σ_2^{P,A}`. -/
def InSigma2 (A : Oracle) (L : Language) : Prop :=
  ∃ V : AlternatingVerifier,
    ∀ x, L x = true ↔ ∃ y, ∀ z, (V.tree x y z).eval A = true

/-- Relativized second-level universal polynomial hierarchy `Π_2^{P,A}`. -/
def InPi2 (A : Oracle) (L : Language) : Prop :=
  ∃ V : AlternatingVerifier,
    ∀ x, L x = true ↔ ∀ y, ∃ z, (V.tree x y z).eval A = true

/-- Relativized `P^{RP^A}`: deterministic poly-time with access to `A` and an `RP^A` language. -/
def InP_RP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InRP A E ∧ InP (oracleSum A E) L

/-- Relativized `P^{BPP^A}`: deterministic poly-time with access to `A` and a `BPP^A` language. -/
def InP_BPP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InBPP A E ∧ InP (oracleSum A E) L

/-- Relativized `ZPP^{NP^A}`: zero-error poly-time with access to `A` and an `NP^A` language. -/
def InZPP_NP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InNP A E ∧ InZPP (oracleSum A E) L

/-- Relativized `NP^{BPP^A}`: nondeterministic poly-time with access to `A` and a `BPP^A` language. -/
def InNP_BPP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InBPP A E ∧ InNP (oracleSum A E) L

/-- Relativized `NP^{RP^A}`: nondeterministic poly-time with access to `A` and an `RP^A` language. -/
def InNP_RP (A : Oracle) (L : Language) : Prop :=
  ∃ E : Language, InRP A E ∧ InNP (oracleSum A E) L

/-- Relativized `RP^{PromiseRP^A}`: an `RP` machine that succeeds for every oracle `O`
separating a fixed `PromiseRP^A` problem `P`. -/
def InRP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InPromiseRP A P ∧
    ∃ M : ProbOracleMachine, ∀ O : Oracle, SolvesPromise O P → DecidesRP M (oracleSum A O) L

/-- Relativized `coRP^{PromiseRP^A}`: a `coRP` machine working for every separator of `P ∈ PromiseRP^A`. -/
def InCoRP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InPromiseRP A P ∧
    ∃ M : ProbOracleMachine, ∀ O : Oracle, SolvesPromise O P → DecidesCoRP M (oracleSum A O) L

/-- Relativized `ZPP^{PromiseRP^A} = RP^{PromiseRP^A} ∩ coRP^{PromiseRP^A}`. -/
def InZPP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  InRP_PromiseRP A L ∧ InCoRP_PromiseRP A L

/-- Relativized `P^{PromiseRP^A}`: a deterministic machine working for every separator of `P ∈ PromiseRP^A`. -/
def InP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InPromiseRP A P ∧
    ∃ M : ProbOracleMachine, ∀ O : Oracle, SolvesPromise O P → DecidesDet M (oracleSum A O) L

/-- Relativized `NP^{PromiseRP^A}`: an `NP` machine working for every separator of `P ∈ PromiseRP^A`. -/
def InNP_PromiseRP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InPromiseRP A P ∧
    ∃ M : ProbOracleMachine, ∀ O : Oracle, SolvesPromise O P → DecidesNP M (oracleSum A O) L

/-- Relativized `NP^{PromiseBPP^A}`: an `NP` machine working for every separator of `P ∈ PromiseBPP^A`. -/
def InNP_PromiseBPP (A : Oracle) (L : Language) : Prop :=
  ∃ P : PromiseProblem, InPromiseBPP A P ∧
    ∃ M : ProbOracleMachine, ∀ O : Oracle, SolvesPromise O P → DecidesNP M (oracleSum A O) L

/-! ### Basic Lattice Inclusions and Complement Closures -/

/-- `P^A` is closed under complement. -/
theorem inP_compl {A : Oracle} {L : Language} (h : InP A L) : InP A (fun x => !(L x)) := by
  rcases h with ⟨M, hcoin, hacc⟩
  refine ⟨complementMachine M, hcoin, fun x => ?_⟩
  rw [accProb_complement, hacc x]
  cases hL : L x <;> simp [hL]

/-- `RP^A` complements correspond exactly to `coRP^A`. -/
theorem inRP_compl_iff_inCoRP (A : Oracle) (L : Language) :
    InRP A (fun x => !(L x)) ↔ InCoRP A L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨complementMachine M, fun x => ?_⟩
    rw [accProb_complement]
    constructor
    · intro hx
      have h0 := (hM x).2 (by simp [hx])
      linarith
    · intro hx
      have h1 := (hM x).1 (by simp [hx])
      linarith
  · rintro ⟨M, hM⟩
    refine ⟨complementMachine M, fun x => ?_⟩
    rw [accProb_complement]
    constructor
    · intro hx
      have hfalse : L x = false := by cases hL : L x <;> simp [hL] at hx ⊢
      have hle := (hM x).2 hfalse
      linarith
    · intro hx
      have htrue : L x = true := by cases hL : L x <;> simp [hL] at hx ⊢
      have heq := (hM x).1 htrue
      linarith

/-- `BPP^A` is closed under complement. -/
theorem inBPP_compl {A : Oracle} {L : Language} (h : InBPP A L) :
    InBPP A (fun x => !(L x)) := by
  rcases h with ⟨M, hM⟩
  refine ⟨complementMachine M, fun x => ?_⟩
  rw [accProb_complement]
  constructor
  · intro hx
    have hfalse : L x = false := by cases hL : L x <;> simp [hL] at hx ⊢
    have hle := (hM x).2 hfalse
    linarith
  · intro hx
    have htrue : L x = true := by cases hL : L x <;> simp [hL] at hx ⊢
    have hge := (hM x).1 htrue
    linarith

/-- `ZPP^A` is closed under complement. -/
theorem inZPP_compl {A : Oracle} {L : Language} (h : InZPP A L) :
    InZPP A (fun x => !(L x)) := by
  refine ⟨(inRP_compl_iff_inCoRP A L).2 h.2, ?_⟩
  rw [← inRP_compl_iff_inCoRP]
  simpa using h.1

/-- `Σ_2^{P,A}` complements correspond exactly to `Π_2^{P,A}`. -/
theorem inSigma2_compl_iff_inPi2 (A : Oracle) (L : Language) :
    InSigma2 A (fun x => !(L x)) ↔ InPi2 A L := by
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨{ V with
      tree := fun x y z => (V.tree x y z).notTree
      depth_le := fun x y z => by simpa using V.depth_le x y z
      qlen_le := fun x y z => by simpa using V.qlen_le x y z }, fun x => ?_⟩
    have hneg := hV x
    simp only [Bool.not_eq_true'] at hneg
    constructor
    · intro htrue y
      by_contra hno
      push Not at hno
      have hall : ∀ z, (V.tree x y z).eval A = true := by
        intro z
        have hz := hno z
        simp only [QueryTree.eval_notTree] at hz
        cases hev : (V.tree x y z).eval A <;> simp [hev] at hz ⊢
      have hfalse := hneg.2 ⟨y, hall⟩
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · intro hall
      by_contra hne
      have hfalse : L x = false := by cases hL : L x <;> simp [hL] at hne ⊢
      rcases hneg.1 hfalse with ⟨y, hy⟩
      rcases hall y with ⟨z, hz⟩
      simp only [QueryTree.eval_notTree, hy z] at hz
      exact Bool.noConfusion hz
  · rintro ⟨V, hV⟩
    refine ⟨{ V with
      tree := fun x y z => (V.tree x y z).notTree
      depth_le := fun x y z => by simpa using V.depth_le x y z
      qlen_le := fun x y z => by simpa using V.qlen_le x y z }, fun x => ?_⟩
    have hpos := hV x
    simp only [Bool.not_eq_true']
    constructor
    · intro hfalse
      by_contra hno
      push Not at hno
      have hall : ∀ y, ∃ z, (V.tree x y z).eval A = true := by
        intro y
        rcases hno y with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        simp only [QueryTree.eval_notTree] at hz
        cases hev : (V.tree x y z).eval A <;> simp [hev] at hz ⊢
      have htrue := hpos.2 hall
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · rintro ⟨y, hy⟩
      by_contra hne
      have htrue : L x = true := by cases hL : L x <;> simp [hL] at hne ⊢
      rcases (hpos.1 htrue) y with ⟨z, hz⟩
      have hfz := hy z
      simp only [QueryTree.eval_notTree, hz] at hfz
      exact Bool.noConfusion hfz

/-- `P^A ⊆ ZPP^A`. -/
theorem inP_subset_inZPP {A : Oracle} {L : Language} (h : InP A L) : InZPP A L := by
  rcases h with ⟨M, _, hacc⟩
  refine ⟨⟨M, fun x => ?_⟩, ⟨M, fun x => ?_⟩⟩
  · constructor
    · intro hx; rw [hacc x, hx]; norm_num
    · intro hx; rw [hacc x, hx]; norm_num
  · constructor
    · intro hx; rw [hacc x, hx]; norm_num
    · intro hx; rw [hacc x, hx]; norm_num

/-- `ZPP^A = RP^A ∩ coRP^A` by definition. -/
theorem inZPP_iff_rp_and_corp (A : Oracle) (L : Language) :
    InZPP A L ↔ InRP A L ∧ InCoRP A L :=
  Iff.rfl

/-- `ZPP^A ⊆ RP^A`. -/
theorem inZPP_subset_inRP {A : Oracle} {L : Language} (h : InZPP A L) : InRP A L :=
  h.1

/-- `ZPP^A ⊆ coRP^A`. -/
theorem inZPP_subset_inCoRP {A : Oracle} {L : Language} (h : InZPP A L) : InCoRP A L :=
  h.2

/-- `RP^A ⊆ NP^A`. -/
theorem inRP_subset_inNP {A : Oracle} {L : Language} (h : InRP A L) : InNP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨M, fun x => ?_⟩
  constructor
  · intro hx
    have hge := (hM x).1 hx
    linarith
  · intro hpos
    cases hL : L x with
    | true => rfl
    | false =>
        have h0 := (hM x).2 hL
        linarith

/-- `coRP^A ⊆ coNP^A`. -/
theorem inCoRP_subset_inCoNP {A : Oracle} {L : Language} (h : InCoRP A L) : InCoNP A L :=
  inRP_subset_inNP ((inRP_compl_iff_inCoRP A L).2 h)

/-- `P^A ⊆ P^{RP^A}`. -/
theorem inP_subset_inP_RP {A : Oracle} {L : Language} (h : InP A L) : InP_RP A L := by
  rcases h with ⟨M, hcoin, hacc⟩
  refine ⟨fun _ => false, ?_, liftToBaseOracle M, hcoin, fun x => ?_⟩
  · refine ⟨{
      polyCoeff := 0
      polyExp := 0
      coinBound := fun _ => 0
      coinBound_le := fun _ => le_rfl
      tree := fun _ _ => QueryTree.ret false
      depth_le := fun _ _ => le_rfl
      qlen_le := fun _ _ => le_rfl }, fun x => ?_⟩
    constructor
    · intro h; exact Bool.noConfusion h
    · intro _; simp [accProb, accCount, evalRun, QueryTree.eval]
  · rw [accProb_liftToBaseOracle, hacc x]

/-- `RP^A ⊆ P^{RP^A}` via a single auxiliary oracle query. -/
theorem inRP_subset_inP_RP {A : Oracle} {L : Language} (h : InRP A L) : InP_RP A L := by
  refine ⟨L, h, {
    polyCoeff := 2
    polyExp := 1
    coinBound := fun _ => 0
    coinBound_le := fun _ => Nat.zero_le _
    tree := fun x _ => QueryTree.query (true :: x) (QueryTree.ret false) (QueryTree.ret true)
    depth_le := fun x _ => by simp [QueryTree.depth, polyBound]; omega
    qlen_le := fun x _ => by simp [QueryTree.maxQueryLen, polyBound] },
    fun _ => rfl, fun x => ?_⟩
  simp only [accProb, accCount, evalRun, QueryTree.eval, oracleSum, pow_zero]
  by_cases hL : L x = true
  · simp [hL]
    exact Finset.card_univ.trans (Fintype.card_fin _)
  · simp [hL]

/-- `coRP^A ⊆ P^{RP^A}` via a single negated auxiliary oracle query. -/
theorem inCoRP_subset_inP_RP {A : Oracle} {L : Language} (h : InCoRP A L) : InP_RP A L := by
  have hcompl : InRP A (fun x => !(L x)) := (inRP_compl_iff_inCoRP A L).2 h
  refine ⟨fun x => !(L x), hcompl, {
    polyCoeff := 2
    polyExp := 1
    coinBound := fun _ => 0
    coinBound_le := fun _ => Nat.zero_le _
    tree := fun x _ => QueryTree.query (true :: x) (QueryTree.ret true) (QueryTree.ret false)
    depth_le := fun x _ => by simp [QueryTree.depth, polyBound]; omega
    qlen_le := fun x _ => by simp [QueryTree.maxQueryLen, polyBound] },
    fun _ => rfl, fun x => ?_⟩
  simp only [accProb, accCount, evalRun, QueryTree.eval, oracleSum, pow_zero]
  by_cases hL : L x = true
  · simp [hL]
    exact Finset.card_univ.trans (Fintype.card_fin _)
  · simp [hL]

/-! ## Section 4: Exact Rational Amplification Engine (`OR`, `AND`, and Chernoff Majority) -/

/-- Run `M` independently `k` times and accept iff at least one run accepts (`OR`-amplification). -/
def orAmplify (M : ProbOracleMachine) (k : Nat) : ProbOracleMachine where
  polyCoeff := k * M.polyCoeff
  polyExp := M.polyExp
  coinBound := fun n => k * M.coinBound n
  coinBound_le := fun n => by
    have h := M.coinBound_le n
    simp only [polyBound] at h ⊢
    calc
      k * M.coinBound n ≤ k * (M.polyCoeff * (n + 1) ^ M.polyExp) := Nat.mul_le_mul_left k h
      _ = k * M.polyCoeff * (n + 1) ^ M.polyExp := (Nat.mul_assoc _ _ _).symm
  tree := fun x r =>
    QueryTree.foldOrTree (List.ofFn fun i : Fin k => M.tree x (coinSlice k (M.coinBound x.length) r i))
  depth_le := fun x r => by
    have h := QueryTree.depth_foldOrTree_le (D := M.timeBound x.length)
      (List.ofFn fun i : Fin k => M.tree x (coinSlice k (M.coinBound x.length) r i)) (by
        intro t ht
        rw [List.mem_ofFn] at ht
        rcases ht with ⟨i, rfl⟩
        exact M.depth_le x _)
    simp only [List.length_ofFn, ProbOracleMachine.timeBound, polyBound] at h ⊢
    linarith
  qlen_le := fun x r => by
    cases k with
    | zero => simp [QueryTree.foldOrTree, QueryTree.maxQueryLen]
    | succ k' =>
        have h := QueryTree.maxQueryLen_foldOrTree_le (L := M.timeBound x.length)
          (List.ofFn fun i : Fin (k' + 1) =>
            M.tree x (coinSlice (k' + 1) (M.coinBound x.length) r i)) (by
            intro t ht
            rw [List.mem_ofFn] at ht
            rcases ht with ⟨i, rfl⟩
            exact M.qlen_le x _)
        have hmono : M.timeBound x.length ≤ polyBound ((k' + 1) * M.polyCoeff) M.polyExp x.length := by
          refine polyBound_mono_cd ?_ le_rfl
          exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k')
        exact le_trans h hmono

/-- Exact rational acceptance probability of `orAmplify M k`: `1 - (1 - p)^k`. -/
theorem orAmplify_accProb (M : ProbOracleMachine) (k : Nat) (A : Oracle) (x : Word) :
    accProb (orAmplify M k) A x = 1 - (1 - accProb M A x) ^ k := by
  let T := M.coinBound x.length
  let q : ℚ := 1 - accProb M A x
  have hcomp : accProb (orAmplify M k) A x = 1 - accProb (complementMachine (orAmplify M k)) A x := by
    rw [accProb_complement]; ring
  rw [hcomp]
  congr 1
  -- Count coin tuples where ALL `k` independent runs return `false`.
  let badSingle : Finset (Fin (2 ^ T)) :=
    Finset.univ.filter fun s => evalRun M A x s = false
  have hbadCard : (badSingle.card : ℚ) / (2 ^ T : ℚ) = 1 - accProb M A x := by
    have hc := accProb_complement M A x
    have hcard_eq : badSingle.card = accCount (complementMachine M) A x := by
      unfold badSingle accCount complementMachine evalRun
      congr 1
      ext s
      simp [QueryTree.eval_notTree]
    rw [hcard_eq]
    exact hc
  let badTuple : Finset (Fin k → Fin (2 ^ T)) :=
    Fintype.piFinset fun _ : Fin k => badSingle
  have hbij :
      accCount (complementMachine (orAmplify M k)) A x = badTuple.card := by
    unfold accCount complementMachine orAmplify evalRun
    refine Finset.card_bij (fun r _ => coinSlice k T r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_notTree,
        QueryTree.eval_foldOrTree, Bool.not_eq_true', List.any_eq_false] at hr
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi := hr (M.tree x (coinSlice k T r i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      dsimp only [evalRun]
      cases hev : (M.tree x (coinSlice k T r i)).eval A <;> simp [hev] at hi ⊢
    · intro r₁ _ r₂ _ heq
      have := congrArg (joinCoins k T) heq
      simpa [joinCoins_coinSlice] using this
    · intro f hf
      refine ⟨joinCoins k T f, ?_, funext (coinSlice_joinCoins k T f)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_notTree,
        QueryTree.eval_foldOrTree, Bool.not_eq_true', List.any_eq_false]
      intro t ht
      rw [List.mem_ofFn] at ht
      rcases ht with ⟨i, rfl⟩
      rw [coinSlice_joinCoins]
      rw [Fintype.mem_piFinset] at hf
      have hfi : evalRun M A x (f i) = false := (Finset.mem_filter.mp (hf i)).2
      simp [evalRun] at hfi
      simp [hfi]
  have hpi : badTuple.card = badSingle.card ^ k := by
    simp [badTuple, Fintype.card_piFinset]
  unfold accProb
  change (accCount (complementMachine (orAmplify M k)) A x : ℚ) / (2 ^ (k * T) : ℚ) =
    (1 - accProb M A x) ^ k
  rw [hbij, hpi, ← hbadCard, div_pow]
  have hpow : (2 ^ (k * T) : ℚ) = ((2 ^ T : ℚ)) ^ k := by
    rw [Nat.mul_comm, pow_mul]
  rw [hpow, Nat.cast_pow]

/-- `OR`-amplification preserves zero false positives and drives `RP^A` false negatives to `≤ (1/2)^k`. -/
theorem orAmplify_decidesRP_error {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesRP M A L) (k : Nat) (x : Word) :
    (L x = true → 1 - (1 / 2 : ℚ) ^ k ≤ accProb (orAmplify M k) A x) ∧
    (L x = false → accProb (orAmplify M k) A x = 0) := by
  rw [orAmplify_accProb]
  constructor
  · intro hx
    have hge := (hM x).1 hx
    have hle1 := accProb_le_one M A x
    have hpow : (1 - accProb M A x) ^ k ≤ (1 / 2 : ℚ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    linarith
  · intro hx
    rw [(hM x).2 hx]
    simp

/-- `RP^A ⊆ BPP^A` via `2`-fold `OR`-amplification (`1 - (1/2)^2 = 3/4 ≥ 2/3`). -/
theorem inRP_subset_inBPP {A : Oracle} {L : Language} (h : InRP A L) : InBPP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨orAmplify M 2, fun x => ?_⟩
  have hamp := orAmplify_decidesRP_error hM 2 x
  constructor
  · intro hx
    have hge := hamp.1 hx
    norm_num at hge ⊢
    linarith
  · intro hx
    rw [hamp.2 hx]
    norm_num

/-- `coRP^A ⊆ BPP^A`. -/
theorem inCoRP_subset_inBPP {A : Oracle} {L : Language} (h : InCoRP A L) : InBPP A L := by
  have hcompl : InBPP A (fun x => !(L x)) := inRP_subset_inBPP ((inRP_compl_iff_inCoRP A L).2 h)
  simpa using inBPP_compl hcompl

/-- Run `M` independently `k` times and accept iff all runs accept (`AND`-amplification). -/
def andAmplify (M : ProbOracleMachine) (k : Nat) : ProbOracleMachine :=
  complementMachine (orAmplify (complementMachine M) k)

/-- Exact rational acceptance probability of `andAmplify M k`: `p^k`. -/
theorem andAmplify_accProb (M : ProbOracleMachine) (k : Nat) (A : Oracle) (x : Word) :
    accProb (andAmplify M k) A x = (accProb M A x) ^ k := by
  unfold andAmplify
  rw [accProb_complement, orAmplify_accProb, accProb_complement]
  ring

/-- `AND`-amplification preserves zero false negatives and drives `coRP^A` false positives to `≤ (1/2)^k`. -/
theorem andAmplify_decidesCoRP_error {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesCoRP M A L) (k : Nat) (x : Word) :
    (L x = true → accProb (andAmplify M k) A x = 1) ∧
    (L x = false → accProb (andAmplify M k) A x ≤ (1 / 2 : ℚ) ^ k) := by
  rw [andAmplify_accProb]
  constructor
  · intro hx
    rw [(hM x).1 hx, one_pow]
  · intro hx
    exact pow_le_pow_left₀ (accProb_nonneg M A x) ((hM x).2 hx) k

/-- Core purely rational Chernoff–MGF bound on the product space `(Fin (2 * k + 1) → Fin (2 ^ T))`:
if `f : Fin (2 ^ T) → Bool` has acceptance density `p ≤ 1 / 3`, then the fraction of
`(2 * k + 1)`-tuples with majority `true` (`≥ k + 1` trues) is at most `(2 / 3) * (8 / 9) ^ k`. -/
theorem rational_chernoff_majority_bound {T : Nat} (f : Fin (2 ^ T) → Bool) (k : Nat)
    (hp : ((Finset.univ.filter fun s => f s = true).card : ℚ) / (2 ^ T : ℚ) ≤ 1 / 3) :
    ((Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ T) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (g i) = true).card).card : ℚ) /
      ((2 ^ T : ℚ) ^ (2 * k + 1)) ≤ (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
  let N : ℚ := (2 ^ T : ℚ)
  have hNpos : 0 < N := by positivity
  let c : ℕ := (Finset.univ.filter fun s : Fin (2 ^ T) => f s = true).card
  let p : ℚ := (c : ℚ) / N
  have hp_le : p ≤ 1 / 3 := hp
  have hp_nonneg : 0 ≤ p := by positivity
  let w : Fin (2 ^ T) → ℚ := fun s => if f s then 2 else 1
  have hw_sum : ∑ s : Fin (2 ^ T), w s = N * (1 + p) := by
    have hsplit :
        ∑ s : Fin (2 ^ T), w s =
          ∑ s ∈ Finset.univ.filter (fun s => f s = true), (2 : ℚ) +
          ∑ s ∈ Finset.univ.filter (fun s => f s ≠ true), (1 : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => f s = true) w]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        simp [(Finset.mem_filter.mp hs).2, w]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hns : f s = false := by
          have := (Finset.mem_filter.mp hs).2
          cases hf : f s <;> simp [hf] at this ⊢
        simp [hns, w]
    have hcard :
        (Finset.univ.filter (fun s : Fin (2 ^ T) => f s = true)).card +
        (Finset.univ.filter (fun s : Fin (2 ^ T) => f s ≠ true)).card = 2 ^ T := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ T)))) (p := fun s => f s = true)
    have hcardQ :
        ((Finset.univ.filter (fun s : Fin (2 ^ T) => f s = true)).card : ℚ) +
        ((Finset.univ.filter (fun s : Fin (2 ^ T) => f s ≠ true)).card : ℚ) = N := by
      dsimp only [N]
      exact_mod_cast hcard
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hNeq : N * p = (c : ℚ) := by
      dsimp [p]; field_simp [ne_of_gt hNpos]
    dsimp [c] at hNeq ⊢
    linarith
  -- Product of MGF weights over all tuples `g : Fin (2 * k + 1) → Fin (2 ^ T)`.
  have hprod_sum :
      ∑ g : Fin (2 * k + 1) → Fin (2 ^ T), ∏ i : Fin (2 * k + 1), w (g i) =
        (N * (1 + p)) ^ (2 * k + 1) := by
    have hfact := (Fintype.prod_sum (fun (_ : Fin (2 * k + 1)) (s : Fin (2 ^ T)) => w s)).symm
    rw [hfact]
    simp [hw_sum]
  -- Each majority tuple contributes at least `2 ^ (k + 1)` to the MGF sum.
  let majSet : Finset (Fin (2 * k + 1) → Fin (2 ^ T)) :=
    Finset.univ.filter fun g =>
      k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (g i) = true).card
  have hmarkov :
      (2 : ℚ) ^ (k + 1) * (majSet.card : ℚ) ≤
        ∑ g : Fin (2 * k + 1) → Fin (2 ^ T), ∏ i : Fin (2 * k + 1), w (g i) := by
    have h1 :
        ∑ g ∈ majSet, (2 : ℚ) ^ (k + 1) ≤
          ∑ g ∈ majSet, ∏ i : Fin (2 * k + 1), w (g i) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hcnt :
          k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (g i) = true).card :=
        (Finset.mem_filter.mp hg).2
      have hprod_eq :
          ∏ i : Fin (2 * k + 1), w (g i) =
            (2 : ℚ) ^ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (g i) = true).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i => f (g i) = true) (fun i => w (g i))]
        have htr :
            ∏ i ∈ Finset.univ.filter (fun i => f (g i) = true), w (g i) =
              (2 : ℚ) ^ (Finset.univ.filter fun i => f (g i) = true).card := by
          have hcongr :
              ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => f (g i) = true), w (g i) =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => f (g i) = true), (2 : ℚ) :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, w]
          rw [hcongr, Finset.prod_const]
        have hfa :
            ∏ i ∈ Finset.univ.filter (fun i => f (g i) ≠ true), w (g i) = 1 := by
          have hcongr :
              ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => f (g i) ≠ true), w (g i) =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => f (g i) ≠ true), (1 : ℚ) :=
            Finset.prod_congr rfl fun i hi => by
              have hns : f (g i) = false := by
                have := (Finset.mem_filter.mp hi).2
                cases hf : f (g i) <;> simp [hf] at this ⊢
              simp [hns, w]
          rw [hcongr, Finset.prod_const_one]
        rw [htr, hfa, mul_one]
      rw [hprod_eq]
      exact pow_le_pow_right₀ (by norm_num) hcnt
    have h2 :
        ∑ g ∈ majSet, ∏ i : Fin (2 * k + 1), w (g i) ≤
          ∑ g : Fin (2 * k + 1) → Fin (2 ^ T), ∏ i : Fin (2 * k + 1), w (g i) := by
      refine Finset.sum_le_univ_sum_of_nonneg fun g => ?_
      refine Finset.prod_nonneg fun i _ => ?_
      dsimp [w]
      split_ifs <;> norm_num
    calc
      (2 : ℚ) ^ (k + 1) * (majSet.card : ℚ)
          = ∑ _g ∈ majSet, (2 : ℚ) ^ (k + 1) := by simp [mul_comm]
      _ ≤ ∑ g ∈ majSet, ∏ i : Fin (2 * k + 1), w (g i) := h1
      _ ≤ ∑ g : Fin (2 * k + 1) → Fin (2 ^ T), ∏ i : Fin (2 * k + 1), w (g i) := h2
  rw [hprod_sum, mul_pow] at hmarkov
  have hdiv :
      (majSet.card : ℚ) / N ^ (2 * k + 1) ≤ (1 + p) ^ (2 * k + 1) / (2 : ℚ) ^ (k + 1) := by
    have hNpow : (0 : ℚ) < N ^ (2 * k + 1) := by positivity
    have h2pow : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
    rw [div_le_div_iff₀ hNpow h2pow]
    nlinarith
  have hbound :
      (1 + p) ^ (2 * k + 1) / (2 : ℚ) ^ (k + 1) ≤ (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
    have h1p : (1 + p) ^ (2 * k + 1) ≤ (4 / 3 : ℚ) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (2 * k + 1)
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
    have halg : (4 / 3 : ℚ) ^ (2 * k + 1) / (2 : ℚ) ^ (k + 1) = (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
      rw [pow_succ, pow_succ, pow_mul, ← div_mul_div_comm, ← div_pow]
      norm_num
      ring
    calc
      (1 + p) ^ (2 * k + 1) / (2 : ℚ) ^ (k + 1)
          ≤ (4 / 3 : ℚ) ^ (2 * k + 1) / (2 : ℚ) ^ (k + 1) :=
        div_le_div_of_nonneg_right h1p (le_of_lt h2pos)
      _ = (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := halg
  exact le_trans hdiv hbound

/-- Numerical Chernoff constant: `(2 / 3) * (8 / 9) ^ (6 * s) ≤ (1 / 2) ^ s`. -/
theorem chernoff_decay_le_inv_two_pow (s : Nat) :
    (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ (6 * s) ≤ (1 / 2 : ℚ) ^ s := by
  have hbase : ((8 / 9 : ℚ) ^ 6) ≤ 1 / 2 := by norm_num
  have hpow : (8 / 9 : ℚ) ^ (6 * s) ≤ (1 / 2 : ℚ) ^ s := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase s
  have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ s := by positivity
  linarith

/-- Majority amplification of `M` by `2 * k + 1` independent repetitions (constant `k`). -/
def majorityAmplify (M : ProbOracleMachine) (k : Nat) : ProbOracleMachine where
  polyCoeff := (2 * k + 1) * M.polyCoeff
  polyExp := M.polyExp
  coinBound := fun n => (2 * k + 1) * M.coinBound n
  coinBound_le := fun n => by
    have h := M.coinBound_le n
    simp only [polyBound] at h ⊢
    calc
      (2 * k + 1) * M.coinBound n
          ≤ (2 * k + 1) * (M.polyCoeff * (n + 1) ^ M.polyExp) := Nat.mul_le_mul_left _ h
      _ = (2 * k + 1) * M.polyCoeff * (n + 1) ^ M.polyExp := (Nat.mul_assoc _ _ _).symm
  tree := fun x r =>
    QueryTree.majTree
      (List.ofFn fun i : Fin (2 * k + 1) =>
        M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))
  depth_le := fun x r => by
    have h := QueryTree.depth_countTrueTree_le (D := M.timeBound x.length)
      (List.ofFn fun i : Fin (2 * k + 1) =>
        M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i)) 0
      ((List.ofFn fun i : Fin (2 * k + 1) =>
        M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i)).length / 2 + 1) (by
        intro t ht
        rw [List.mem_ofFn] at ht
        rcases ht with ⟨i, rfl⟩
        exact M.depth_le x _)
    simp only [List.length_ofFn, ProbOracleMachine.timeBound, polyBound] at h ⊢
    simpa [QueryTree.majTree, Nat.mul_assoc] using h
  qlen_le := fun x r => by
    have h := QueryTree.maxQueryLen_countTrueTree_le (L := M.timeBound x.length)
      (List.ofFn fun i : Fin (2 * k + 1) =>
        M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i)) 0
      ((List.ofFn fun i : Fin (2 * k + 1) =>
        M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i)).length / 2 + 1) (by
        intro t ht
        rw [List.mem_ofFn] at ht
        rcases ht with ⟨i, rfl⟩
        exact M.qlen_le x _)
    have hmono : M.timeBound x.length ≤ polyBound ((2 * k + 1) * M.polyCoeff) M.polyExp x.length :=
      polyBound_mono_cd (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl
    exact le_trans h hmono

/-- Polynomial-repetition majority amplification `polyMajorityAmplify M c d` running
`2 * (6 * s(n)) + 1 = 12 * s(n) + 1` repetitions where `s(n) = polyBound c d n` (with `c ≥ 1`). -/
def polyMajorityAmplify (M : ProbOracleMachine) (rep : Nat → Nat)
    (cR dR : Nat) (hrep : ∀ n, rep n ≤ polyBound cR dR n) : ProbOracleMachine where
  polyCoeff := (2 * cR + 1) * M.polyCoeff
  polyExp := dR + M.polyExp
  coinBound := fun n => (2 * rep n + 1) * M.coinBound n
  coinBound_le := fun n => by
    have h1 : 2 * rep n + 1 ≤ polyBound (2 * cR + 1) dR n := by
      have hr := hrep n
      have hone : 1 ≤ (n + 1) ^ dR := Nat.one_le_pow dR (n + 1) (Nat.succ_pos n)
      simp only [polyBound, Nat.add_mul, Nat.one_mul] at hr ⊢
      nlinarith
    have h2 := M.coinBound_le n
    calc
      (2 * rep n + 1) * M.coinBound n
          ≤ polyBound (2 * cR + 1) dR n * polyBound M.polyCoeff M.polyExp n :=
        Nat.mul_le_mul h1 h2
      _ = polyBound ((2 * cR + 1) * M.polyCoeff) (dR + M.polyExp) n :=
        polyBound_mul_eq _ _ _ _ _
  tree := fun x r =>
    QueryTree.majTree
      (List.ofFn fun i : Fin (2 * rep x.length + 1) =>
        M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i))
  depth_le := fun x r => by
    have h := QueryTree.depth_countTrueTree_le (D := M.timeBound x.length)
      (List.ofFn fun i : Fin (2 * rep x.length + 1) =>
        M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i)) 0
      ((List.ofFn fun i : Fin (2 * rep x.length + 1) =>
        M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i)).length / 2 + 1) (by
        intro t ht
        rw [List.mem_ofFn] at ht
        rcases ht with ⟨i, rfl⟩
        exact M.depth_le x _)
    simp only [List.length_ofFn, ProbOracleMachine.timeBound] at h
    have h1 : 2 * rep x.length + 1 ≤ polyBound (2 * cR + 1) dR x.length := by
      have hr := hrep x.length
      have hone : 1 ≤ (x.length + 1) ^ dR := Nat.one_le_pow dR (x.length + 1) (Nat.succ_pos _)
      simp only [polyBound, Nat.add_mul, Nat.one_mul] at hr ⊢
      nlinarith
    have hmaj_eq :
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * rep x.length + 1) =>
            M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i))).depth =
        (QueryTree.countTrueTree
          (List.ofFn fun i : Fin (2 * rep x.length + 1) =>
            M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i)) 0
          ((2 * rep x.length + 1) / 2 + 1)).depth := by
      simp [QueryTree.majTree]
    rw [hmaj_eq]
    calc
      (QueryTree.countTrueTree _ 0 _).depth
          ≤ (2 * rep x.length + 1) * polyBound M.polyCoeff M.polyExp x.length := h
      _ ≤ polyBound (2 * cR + 1) dR x.length * polyBound M.polyCoeff M.polyExp x.length :=
        Nat.mul_le_mul_right _ h1
      _ = polyBound ((2 * cR + 1) * M.polyCoeff) (dR + M.polyExp) x.length :=
        polyBound_mul_eq _ _ _ _ _
  qlen_le := fun x r => by
    have h := QueryTree.maxQueryLen_countTrueTree_le (L := M.timeBound x.length)
      (List.ofFn fun i : Fin (2 * rep x.length + 1) =>
        M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i)) 0
      ((List.ofFn fun i : Fin (2 * rep x.length + 1) =>
        M.tree x (coinSlice (2 * rep x.length + 1) (M.coinBound x.length) r i)).length / 2 + 1) (by
        intro t ht
        rw [List.mem_ofFn] at ht
        rcases ht with ⟨i, rfl⟩
        exact M.qlen_le x _)
    have hmono :
        M.timeBound x.length ≤ polyBound ((2 * cR + 1) * M.polyCoeff) (dR + M.polyExp) x.length :=
      polyBound_mono_cd (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
    exact le_trans h hmono

/-- Helper: the number of elements of `List.ofFn f` satisfying `p` equals the cardinality of
`Finset.univ.filter (fun i => p (f i) = true)`. -/
private theorem length_filter_ofFn {α : Type} {n : Nat} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i : Fin n => p (f i) = true).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext i
  simp

/-- Helper identifying the acceptance count of a `(2 * k + 1)`-fold majority tree with the
cardinality of the majority-accepting product set over `Fin (2 * k + 1) → Fin (2 ^ T)`. -/
private theorem majTree_accCount_eq (M : ProbOracleMachine) (A : Oracle) (x : Word) (k : Nat) :
    (Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
      (QueryTree.majTree
        (List.ofFn fun i : Fin (2 * k + 1) =>
          M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card =
    (Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length) =>
      k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        evalRun M A x (g i) = true).card).card := by
  let T := M.coinBound x.length
  refine Finset.card_bij (fun r _ => coinSlice (2 * k + 1) T r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.majTree,
      QueryTree.eval_countTrueTree, List.length_ofFn, Nat.zero_add, decide_eq_true_eq] at hr ⊢
    have hhalf : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    rw [hhalf, length_filter_ofFn] at hr
    exact hr
  · intro r₁ _ r₂ _ heq
    have := congrArg (joinCoins (2 * k + 1) T) heq
    simpa [joinCoins_coinSlice] using this
  · intro g hg
    refine ⟨joinCoins (2 * k + 1) T g, ?_, funext (coinSlice_joinCoins (2 * k + 1) T g)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.majTree,
      QueryTree.eval_countTrueTree, List.length_ofFn, Nat.zero_add, decide_eq_true_eq] at hg ⊢
    have hhalf : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    rw [hhalf, length_filter_ofFn]
    have hcard :
        (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          (M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length)
            (joinCoins (2 * k + 1) T g) i)).eval A = true).card =
        (Finset.univ.filter fun i : Fin (2 * k + 1) => evalRun M A x (g i) = true).card := by
      refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [T, coinSlice_joinCoins, evalRun] using hi
      · intro _ _ _ _ h; exact h
      · intro i hi
        refine ⟨i, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [T, coinSlice_joinCoins, evalRun] using hi
    omega

/-- Pointwise false-positive Chernoff bound for `(2 * k + 1)`-fold majority amplification. -/
theorem majority_false_bound (M : ProbOracleMachine) (A : Oracle) (x : Word) (k : Nat)
    (hle : accProb M A x ≤ 1 / 3) :
    ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
      (QueryTree.majTree
        (List.ofFn fun i : Fin (2 * k + 1) =>
          M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card : ℚ) /
      (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) ≤ (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
  rw [majTree_accCount_eq M A x k]
  have hpow :
      (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) =
        ((2 ^ M.coinBound x.length : ℚ)) ^ (2 * k + 1) := by
    rw [Nat.mul_comm, pow_mul]
  rw [hpow]
  exact rational_chernoff_majority_bound (fun s => evalRun M A x s) k hle

/-- Pointwise true-acceptance Chernoff bound for `(2 * k + 1)`-fold majority amplification. -/
theorem majority_true_bound (M : ProbOracleMachine) (A : Oracle) (x : Word) (k : Nat)
    (hge : 2 / 3 ≤ accProb M A x) :
    1 - (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k ≤
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card : ℚ) /
        (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) := by
  let M' := complementMachine M
  have hle' : accProb M' A x ≤ 1 / 3 := by
    rw [accProb_complement]; linarith
  have hbound' := majority_false_bound M' A x k hle'
  -- In `2 * k + 1` Boolean trials, `maj(M) = true ↔ maj(¬M) = false`.
  have hsum :
      (Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card +
      (Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M'.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M'.tree x (coinSlice (2 * k + 1) (M'.coinBound x.length) r i))).eval A = true).card =
      2 ^ ((2 * k + 1) * M.coinBound x.length) := by
    rw [majTree_accCount_eq M A x k, majTree_accCount_eq M' A x k]
    have hdisj :
        (Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length) =>
          k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            evalRun M' A x (g i) = true).card) =
        (Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length) =>
          ¬ (k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            evalRun M A x (g i) = true).card)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomp_cnt :
          (Finset.univ.filter fun i : Fin (2 * k + 1) => evalRun M A x (g i) = true).card +
          (Finset.univ.filter fun i : Fin (2 * k + 1) => evalRun M' A x (g i) = true).card =
          2 * k + 1 := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * k + 1))))
          (p := fun i => evalRun M A x (g i) = true)
        have hneg_eq :
            Finset.univ.filter (fun i : Fin (2 * k + 1) => evalRun M' A x (g i) = true) =
            Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ evalRun M A x (g i) = true) := by
          ext i
          simp [M', complementMachine, evalRun]
        rw [hneg_eq]
        simpa using hpart
      omega
    change
      (Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          evalRun M A x (g i) = true).card).card +
      (Finset.univ.filter fun g : Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length) =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) =>
          evalRun M' A x (g i) = true).card).card =
      2 ^ ((2 * k + 1) * M.coinBound x.length)
    rw [hdisj]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k + 1) → Fin (2 ^ M.coinBound x.length))))
      (p := fun g =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => evalRun M A x (g i) = true).card)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
    have hpow : (2 ^ M.coinBound x.length) ^ (2 * k + 1) =
        2 ^ ((2 * k + 1) * M.coinBound x.length) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    exact hpart.trans hpow
  have hsumQ :
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card : ℚ) +
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M'.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M'.tree x (coinSlice (2 * k + 1) (M'.coinBound x.length) r i))).eval A = true).card : ℚ) =
      (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) := by
    exact_mod_cast hsum
  have hpos : (0 : ℚ) < (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) := by positivity
  have h1 :
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M.tree x (coinSlice (2 * k + 1) (M.coinBound x.length) r i))).eval A = true).card : ℚ) /
        (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) +
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M'.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M'.tree x (coinSlice (2 * k + 1) (M'.coinBound x.length) r i))).eval A = true).card : ℚ) /
        (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) = 1 := by
    rw [← add_div, hsumQ, div_self (ne_of_gt hpos)]
  have hbound'' :
      ((Finset.univ.filter fun r : Fin (2 ^ ((2 * k + 1) * M'.coinBound x.length)) =>
        (QueryTree.majTree
          (List.ofFn fun i : Fin (2 * k + 1) =>
            M'.tree x (coinSlice (2 * k + 1) (M'.coinBound x.length) r i))).eval A = true).card : ℚ) /
        (2 ^ ((2 * k + 1) * M.coinBound x.length) : ℚ) ≤ (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k :=
    hbound'
  linarith

/-- Constant-`s` majority amplification drives `BPP^A` error below `(1 / 2) ^ s` in `12 * s + 1` runs. -/
theorem majorityAmplify_decidesBPP_error {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesBPP M A L) (s : Nat) :
    DecidesWithError (majorityAmplify M (6 * s)) A L ((1 / 2 : ℚ) ^ s) := by
  intro x
  have hdec := chernoff_decay_le_inv_two_pow s
  constructor
  · intro hx
    have hge : 2 / 3 ≤ accProb M A x := by
      have h1 := (hM x).1 hx; linarith
    have hmaj := majority_true_bound M A x (6 * s) hge
    change 1 - (1 / 2 : ℚ) ^ s ≤ accProb (majorityAmplify M (6 * s)) A x
    unfold accProb accCount majorityAmplify evalRun
    linarith
  · intro hx
    have hle : accProb M A x ≤ 1 / 3 := (hM x).2 hx
    have hmaj := majority_false_bound M A x (6 * s) hle
    change accProb (majorityAmplify M (6 * s)) A x ≤ (1 / 2 : ℚ) ^ s
    unfold accProb accCount majorityAmplify evalRun
    linarith

/-- Polynomial-in-`n` majority amplification drives `BPP^A` error below `(1 / 2) ^ (s x.length)`. -/
theorem polyMajorityAmplify_decidesBPP_error {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesBPP M A L) (s : Nat → Nat) (cS dS : Nat)
    (hs : ∀ n, s n ≤ polyBound cS dS n) (x : Word) :
    let Mamp := polyMajorityAmplify M (fun n => 6 * s n) (6 * cS) dS (fun n => by
      have h := hs n; simp only [polyBound] at h ⊢; nlinarith)
    (L x = true → 1 - (1 / 2 : ℚ) ^ s x.length ≤ accProb Mamp A x) ∧
    (L x = false → accProb Mamp A x ≤ (1 / 2 : ℚ) ^ s x.length) := by
  intro Mamp
  have hdec := chernoff_decay_le_inv_two_pow (s x.length)
  constructor
  · intro hx
    have hge : 2 / 3 ≤ accProb M A x := by
      have h1 := (hM x).1 hx; linarith
    have hmaj := majority_true_bound M A x (6 * s x.length) hge
    unfold accProb accCount Mamp polyMajorityAmplify evalRun
    linarith
  · intro hx
    have hle : accProb M A x ≤ 1 / 3 := (hM x).2 hx
    have hmaj := majority_false_bound M A x (6 * s x.length) hle
    unfold accProb accCount Mamp polyMajorityAmplify evalRun
    linarith

/-! ## Section 5: Sipser–Lautemann Shift-Covering Lemma and `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` -/

/-- Predicate asserting that `k` XOR shifts `s : Fin k → Fin (2 ^ m)` cover `{0,1}^m` by `S`. -/
def IsShiftCover (m k : Nat) (S : Fin (2 ^ m) → Bool) (shifts : Fin k → Fin (2 ^ m)) : Prop :=
  ∀ y : Fin (2 ^ m), ∃ i : Fin k, S (xorFin m y (shifts i)) = true

/-- Decidable Boolean check for `IsShiftCover` on a single point `y`. -/
def isCoveredAt (m k : Nat) (S : Fin (2 ^ m) → Bool)
    (shifts : Fin k → Fin (2 ^ m)) (y : Fin (2 ^ m)) : Bool :=
  (List.finRange k).any fun i => S (xorFin m y (shifts i))

/-- `isCoveredAt` equals `true` iff some shift covers `y`. -/
theorem isCoveredAt_eq_true_iff (m k : Nat) (S : Fin (2 ^ m) → Bool)
    (shifts : Fin k → Fin (2 ^ m)) (y : Fin (2 ^ m)) :
    isCoveredAt m k S shifts y = true ↔ ∃ i : Fin k, S (xorFin m y (shifts i)) = true := by
  simp [isCoveredAt, List.mem_finRange]

/-- Exact cardinality of shift tuples missing a fixed point `y` equals `(|S^c|)^k`. -/
theorem card_shifts_missing_point (m k : Nat) (S : Fin (2 ^ m) → Bool) (y : Fin (2 ^ m)) :
    (Finset.univ.filter fun shifts : Fin k → Fin (2 ^ m) =>
      ∀ i : Fin k, S (xorFin m y (shifts i)) = false).card =
    (Finset.univ.filter fun z : Fin (2 ^ m) => S z = false).card ^ k := by
  let badY : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter fun s => S (xorFin m y s) = false
  have hbad_eq :
      badY.card = (Finset.univ.filter fun z : Fin (2 ^ m) => S z = false).card := by
    refine Finset.card_bij (fun s _ => xorFin m y s) ?_ ?_ ?_
    · intro s hs
      simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ heq
      have := congrArg (xorFin m y) heq
      simpa using this
    · intro z hz
      refine ⟨xorFin m y z, ?_, xorFin_cancel_left m y z⟩
      simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simpa using hz
  have hfilt :
      (Finset.univ.filter fun shifts : Fin k → Fin (2 ^ m) =>
        ∀ i : Fin k, S (xorFin m y (shifts i)) = false) =
      Fintype.piFinset (fun _ : Fin k => badY) := by
    ext shifts
    simp [Fintype.mem_piFinset, badY]
  rw [hfilt, Fintype.card_piFinset]
  simp [hbad_eq]

/-- **Sipser–Lautemann Shift-Covering Lemma** (unconditional finite-hypercube counting theorem):
for any `S : Fin (2 ^ m) → Bool` and parameters `k, r` with `m + 1 ≤ k * r` and `2 * k ≤ 2 ^ r`:
1. **YES covering:** if `|S^c| * 2^r ≤ 2^m`, then strictly more than half (in fact at least
   `1 - 2^m / 2^{k*r} ≥ 1/2`) of all `k`-tuples of XOR shifts cover `{0,1}^m`, and in particular
   a covering shift tuple exists.
2. **NO non-covering:** if `|S| * 2^r ≤ 2^m`, then for **every** `k`-tuple of XOR shifts,
   at most half of `{0,1}^m` is covered (so at least half of `{0,1}^m` is uncovered, and no
   shift cover exists). -/
theorem sipser_lautemann_shift_cover (m k r : Nat) (S : Fin (2 ^ m) → Bool)
    (hyes_param : m + 1 ≤ k * r) (hno_param : 2 * k ≤ 2 ^ r) :
    let badCount := (Finset.univ.filter fun z : Fin (2 ^ m) => S z = false).card
    let goodCount := (Finset.univ.filter fun z : Fin (2 ^ m) => S z = true).card
    (badCount * 2 ^ r ≤ 2 ^ m →
      (1 / 2 : ℚ) ≤
        ((Finset.univ.filter fun shifts : Fin k → Fin (2 ^ m) =>
          ∀ y : Fin (2 ^ m), isCoveredAt m k S shifts y = true).card : ℚ) /
          ((2 ^ m : ℚ) ^ k) ∧
      ∃ shifts : Fin k → Fin (2 ^ m), IsShiftCover m k S shifts) ∧
    (goodCount * 2 ^ r ≤ 2 ^ m →
      ∀ shifts : Fin k → Fin (2 ^ m),
        (1 / 2 : ℚ) ≤
          ((Finset.univ.filter fun y : Fin (2 ^ m) =>
            isCoveredAt m k S shifts y = false).card : ℚ) / (2 ^ m : ℚ) ∧
        ¬ IsShiftCover m k S shifts) := by
  intro badCount goodCount
  constructor
  · -- YES direction: union bound over all `2 ^ m` points `y` for failing shift tuples.
    intro hbad
    let failSet : Finset (Fin k → Fin (2 ^ m)) :=
      Finset.univ.filter fun shifts =>
        ∃ y : Fin (2 ^ m), ∀ i : Fin k, S (xorFin m y (shifts i)) = false
    let missY (y : Fin (2 ^ m)) : Finset (Fin k → Fin (2 ^ m)) :=
      Finset.univ.filter fun shifts => ∀ i : Fin k, S (xorFin m y (shifts i)) = false
    have hsub : failSet ⊆ Finset.univ.biUnion missY := by
      intro shifts hsh
      rcases (Finset.mem_filter.mp hsh).2 with ⟨y, hy⟩
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hfail_le : failSet.card ≤ 2 ^ m * badCount ^ k := by
      calc
        failSet.card ≤ (Finset.univ.biUnion missY).card := Finset.card_le_card hsub
        _ ≤ ∑ y : Fin (2 ^ m), (missY y).card := Finset.card_biUnion_le
        _ = ∑ _y : Fin (2 ^ m), badCount ^ k := by
            refine Finset.sum_congr rfl fun y _ => card_shifts_missing_point m k S y
        _ = 2 ^ m * badCount ^ k := by simp
    have hpow_bad : badCount ^ k * 2 ^ (k * r) ≤ (2 ^ m) ^ k := by
      have h1 := Nat.pow_le_pow_left hbad k
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r k] at h1
      exact h1
    have h2fail : 2 * failSet.card ≤ (2 ^ m) ^ k := by
      have hpow_le : 2 * 2 ^ m ≤ 2 ^ (k * r) := by
        calc
          2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (k * r) := Nat.pow_le_pow_right (by omega) hyes_param
      calc
        2 * failSet.card ≤ 2 * (2 ^ m * badCount ^ k) := Nat.mul_le_mul_left 2 hfail_le
        _ = (2 * 2 ^ m) * badCount ^ k := by ring
        _ ≤ 2 ^ (k * r) * badCount ^ k := Nat.mul_le_mul_right _ hpow_le
        _ = badCount ^ k * 2 ^ (k * r) := Nat.mul_comm _ _
        _ ≤ (2 ^ m) ^ k := hpow_bad
    let coverSet : Finset (Fin k → Fin (2 ^ m)) :=
      Finset.univ.filter fun shifts =>
        ∀ y : Fin (2 ^ m), isCoveredAt m k S shifts y = true
    have hcover_add_fail : coverSet.card + failSet.card = (2 ^ m) ^ k := by
      have hcomp : failSet = Finset.univ.filter (fun shifts : Fin k → Fin (2 ^ m) =>
          ¬ (∀ y : Fin (2 ^ m), isCoveredAt m k S shifts y = true)) := by
        ext shifts
        simp only [failSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
        constructor
        · rintro ⟨y, hy⟩
          refine ⟨y, ?_⟩
          rw [isCoveredAt_eq_true_iff]
          rintro ⟨i, hi⟩
          rw [hy i] at hi
          exact Bool.noConfusion hi
        · rintro ⟨y, hy⟩
          refine ⟨y, fun i => ?_⟩
          cases hsi : S (xorFin m y (shifts i)) with
          | false => rfl
          | true =>
              exfalso
              exact hy ((isCoveredAt_eq_true_iff m k S shifts y).2 ⟨i, hsi⟩)
      rw [hcomp]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → Fin (2 ^ m))))
        (p := fun shifts => ∀ y : Fin (2 ^ m), isCoveredAt m k S shifts y = true)
      simpa using hpart
    have hcover_ge : (2 ^ m) ^ k ≤ 2 * coverSet.card := by omega
    have hrat : (1 / 2 : ℚ) ≤ (coverSet.card : ℚ) / ((2 ^ m : ℚ) ^ k) := by
      have hpos : (0 : ℚ) < (2 ^ m : ℚ) ^ k := by positivity
      rw [div_le_div_iff₀ (by norm_num) hpos]
      have hQ : ((2 ^ m : ℚ) ^ k) ≤ 2 * (coverSet.card : ℚ) := by exact_mod_cast hcover_ge
      linarith
    have hex : ∃ shifts : Fin k → Fin (2 ^ m), IsShiftCover m k S shifts := by
      have hpos_card : 0 < coverSet.card := by
        have hpos_pow : 0 < (2 ^ m) ^ k := by positivity
        omega
      rcases Finset.card_pos.mp hpos_card with ⟨shifts, hsh⟩
      refine ⟨shifts, fun y => ?_⟩
      exact (isCoveredAt_eq_true_iff m k S shifts y).1 ((Finset.mem_filter.mp hsh).2 y)
    exact ⟨hrat, hex⟩
  · -- NO direction: union bound over the `k` shifted copies of `S`.
    intro hgood shifts
    let covY : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun y => isCoveredAt m k S shifts y = true
    let shiftImg (i : Fin k) : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun y => S (xorFin m y (shifts i)) = true
    have himg_card : ∀ i : Fin k, (shiftImg i).card = goodCount := by
      intro i
      refine Finset.card_bij (fun y _ => xorFin m y (shifts i)) ?_ ?_ ?_
      · intro y hy
        simp only [shiftImg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ heq
        have := congrArg (fun z => xorFin m z (shifts i)) heq
        simpa using this
      · intro z hz
        refine ⟨xorFin m z (shifts i), ?_, xorFin_cancel_right m z (shifts i)⟩
        simp only [shiftImg, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simpa using hz
    have hsub : covY ⊆ Finset.univ.biUnion shiftImg := by
      intro y hy
      have hcov := (isCoveredAt_eq_true_iff m k S shifts y).1 (Finset.mem_filter.mp hy).2
      rcases hcov with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcov_le : covY.card ≤ k * goodCount := by
      calc
        covY.card ≤ (Finset.univ.biUnion shiftImg).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin k, (shiftImg i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin k, goodCount := Finset.sum_congr rfl fun i _ => himg_card i
        _ = k * goodCount := by simp
    have h2cov : 2 * covY.card ≤ 2 ^ m := by
      calc
        2 * covY.card ≤ 2 * (k * goodCount) := Nat.mul_le_mul_left 2 hcov_le
        _ = (2 * k) * goodCount := by ring
        _ ≤ 2 ^ r * goodCount := Nat.mul_le_mul_right goodCount hno_param
        _ = goodCount * 2 ^ r := Nat.mul_comm _ _
        _ ≤ 2 ^ m := hgood
    let uncovY : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun y => isCoveredAt m k S shifts y = false
    have hsum : covY.card + uncovY.card = 2 ^ m := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ m))))
        (p := fun y => isCoveredAt m k S shifts y = true)
      have hneg : uncovY = Finset.univ.filter (fun y => ¬ isCoveredAt m k S shifts y = true) := by
        ext y; simp [uncovY]
      rw [hneg]
      simpa [covY] using hpart
    have huncov_ge : 2 ^ m ≤ 2 * uncovY.card := by omega
    have hrat : (1 / 2 : ℚ) ≤ (uncovY.card : ℚ) / (2 ^ m : ℚ) := by
      have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
      rw [div_le_div_iff₀ (by norm_num) hpos]
      have hQ : (2 ^ m : ℚ) ≤ 2 * (uncovY.card : ℚ) := by exact_mod_cast huncov_ge
      linarith
    have hnot : ¬ IsShiftCover m k S shifts := by
      intro hcov_all
      have hpos_uncov : 0 < uncovY.card := by
        have hpos_pow : 0 < 2 ^ m := Nat.two_pow_pos m
        omega
      rcases Finset.card_pos.mp hpos_uncov with ⟨y, hy⟩
      have hfalse := (Finset.mem_filter.mp hy).2
      have htrue := (isCoveredAt_eq_true_iff m k S shifts y).2 (hcov_all y)
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    exact ⟨hrat, hnot⟩

/-- Standard Sipser–Lautemann shift count `k(T) = 13 * T + 2` for a base machine with `T` coins. -/
def slShiftCount (T : Nat) : Nat :=
  13 * T + 2

/-- Standard Sipser–Lautemann error exponent `r(T) = slShiftCount T + 2 = 13 * T + 4`. -/
def slErrorExp (T : Nat) : Nat :=
  slShiftCount T + 2

/-- Amplified coin length `m(T) = (12 * slErrorExp T + 1) * T` for Sipser–Lautemann. -/
def slAmpCoinLen (T : Nat) : Nat :=
  (12 * slErrorExp T + 1) * T

/-- Elementary verification that `slShiftCount T` and `slErrorExp T` satisfy both Sipser–Lautemann
parameter inequalities (`m + 1 ≤ k * r` and `2 * k ≤ 2 ^ r`) for every `T : Nat`. -/
theorem sl_params_valid (T : Nat) :
    slAmpCoinLen T + 1 ≤ slShiftCount T * slErrorExp T ∧
    2 * slShiftCount T ≤ 2 ^ slErrorExp T := by
  constructor
  · unfold slAmpCoinLen slShiftCount slErrorExp
    nlinarith
  · unfold slErrorExp
    have hlt : slShiftCount T < 2 ^ slShiftCount T := Nat.lt_two_pow_self
    have hpow : 2 ^ (slShiftCount T + 2) = 4 * 2 ^ slShiftCount T := by
      rw [Nat.pow_add]; ring
    omega

/-- Construct the amplified `BPP^A` machine used by Sipser–Lautemann for any `ProbOracleMachine M`. -/
def slAmplifiedMachine (M : ProbOracleMachine) : ProbOracleMachine :=
  polyMajorityAmplify M
    (fun n => 6 * slErrorExp (M.coinBound n))
    (6 * (13 * M.polyCoeff + 4)) M.polyExp
    (fun n => by
      have h := M.coinBound_le n
      have h1 : 1 ≤ (n + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only [slErrorExp, slShiftCount]
      unfold polyBound at h ⊢
      nlinarith)

/-- Exact coin length of `slAmplifiedMachine M` equals `slAmpCoinLen (M.coinBound n)`. -/
@[simp] theorem slAmplifiedMachine_coinBound (M : ProbOracleMachine) (n : Nat) :
    (slAmplifiedMachine M).coinBound n = slAmpCoinLen (M.coinBound n) := by
  simp only [slAmplifiedMachine, polyMajorityAmplify, slAmpCoinLen]
  ring

/-- Error guarantee of `slAmplifiedMachine M`: error at input `x` is at most `(1/2)^{slErrorExp (M.coinBound |x|)}`. -/
theorem slAmplifiedMachine_error {M : ProbOracleMachine} {A : Oracle} {L : Language}
    (hM : DecidesBPP M A L) (x : Word) :
    (L x = true →
      (Finset.univ.filter fun z : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
        evalRun (slAmplifiedMachine M) A x (z.cast (by simp)) = false).card *
        2 ^ slErrorExp (M.coinBound x.length) ≤ 2 ^ slAmpCoinLen (M.coinBound x.length)) ∧
    (L x = false →
      (Finset.univ.filter fun z : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
        evalRun (slAmplifiedMachine M) A x (z.cast (by simp)) = true).card *
        2 ^ slErrorExp (M.coinBound x.length) ≤ 2 ^ slAmpCoinLen (M.coinBound x.length)) := by
  let Mamp := slAmplifiedMachine M
  have hamp := polyMajorityAmplify_decidesBPP_error hM
    (fun n => slErrorExp (M.coinBound n))
    (13 * M.polyCoeff + 4) M.polyExp
    (fun n => by
      have h := M.coinBound_le n
      have h1 : 1 ≤ (n + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only [slErrorExp, slShiftCount]
      unfold polyBound at h ⊢
      nlinarith) x
  have hcast_eq :
      Mamp.coinBound x.length = slAmpCoinLen (M.coinBound x.length) :=
    slAmplifiedMachine_coinBound M x.length
  constructor
  · intro hx
    have hge : 1 - (1 / 2 : ℚ) ^ slErrorExp (M.coinBound x.length) ≤ accProb Mamp A x :=
      hamp.1 hx
    have hcomp : accProb (complementMachine Mamp) A x ≤ (1 / 2 : ℚ) ^ slErrorExp (M.coinBound x.length) := by
      rw [accProb_complement]; linarith
    have hcard_eq :
        (Finset.univ.filter fun z : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
          evalRun Mamp A x (z.cast (by simp [Mamp])) = false).card =
        accCount (complementMachine Mamp) A x := by
      unfold accCount complementMachine evalRun
      refine Finset.card_bij (fun z _ => z.cast (by simp [Mamp])) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_notTree,
          Bool.not_eq_true'] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ heq
        ext; simpa using congrArg Fin.val heq
      · intro z hz
        refine ⟨z.cast (by simp [Mamp]), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_notTree,
          Bool.not_eq_true'] at hz ⊢
        simpa using hz
    rw [hcard_eq]
    unfold accProb at hcomp
    change (accCount (complementMachine Mamp) A x : ℚ) / (2 ^ Mamp.coinBound x.length : ℚ) ≤ _ at hcomp
    rw [hcast_eq, one_div, inv_pow] at hcomp
    have hpos1 : (0 : ℚ) < (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ slErrorExp (M.coinBound x.length) : ℚ) := by positivity
    rw [div_le_iff₀ hpos1] at hcomp
    have hmul :
        (accCount (complementMachine Mamp) A x : ℚ) * (2 ^ slErrorExp (M.coinBound x.length) : ℚ) ≤
        ((2 ^ slErrorExp (M.coinBound x.length) : ℚ))⁻¹ *
          (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) *
          (2 ^ slErrorExp (M.coinBound x.length) : ℚ) :=
      mul_le_mul_of_nonneg_right hcomp (le_of_lt hpos2)
    have hsimp :
        ((2 ^ slErrorExp (M.coinBound x.length) : ℚ))⁻¹ *
          (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) *
          (2 ^ slErrorExp (M.coinBound x.length) : ℚ) =
        (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) := by
      field_simp [ne_of_gt hpos2]
    rw [hsimp] at hmul
    exact_mod_cast hmul
  · intro hx
    have hle : accProb Mamp A x ≤ (1 / 2 : ℚ) ^ slErrorExp (M.coinBound x.length) :=
      hamp.2 hx
    have hcard_eq :
        (Finset.univ.filter fun z : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
          evalRun Mamp A x (z.cast (by simp [Mamp])) = true).card =
        accCount Mamp A x := by
      unfold accCount evalRun
      refine Finset.card_bij (fun z _ => z.cast (by simp [Mamp])) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ heq
        ext; simpa using congrArg Fin.val heq
      · intro z hz
        refine ⟨z.cast (by simp [Mamp]), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simpa using hz
    rw [hcard_eq]
    unfold accProb at hle
    rw [hcast_eq, one_div, inv_pow] at hle
    have hpos1 : (0 : ℚ) < (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ slErrorExp (M.coinBound x.length) : ℚ) := by positivity
    rw [div_le_iff₀ hpos1] at hle
    have hmul :
        (accCount Mamp A x : ℚ) * (2 ^ slErrorExp (M.coinBound x.length) : ℚ) ≤
        ((2 ^ slErrorExp (M.coinBound x.length) : ℚ))⁻¹ *
          (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) *
          (2 ^ slErrorExp (M.coinBound x.length) : ℚ) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hpos2)
    have hsimp :
        ((2 ^ slErrorExp (M.coinBound x.length) : ℚ))⁻¹ *
          (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) *
          (2 ^ slErrorExp (M.coinBound x.length) : ℚ) =
        (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) := by
      field_simp [ne_of_gt hpos2]
    rw [hsimp] at hmul
    exact_mod_cast hmul

/-- **Relativizing Sipser–Gács–Lautemann Theorem (`BPP^A ⊆ Σ_2^{P,A}`):**
every `BPP^A` language admits an alternating `∃∀` polynomial-time oracle verifier via
XOR shift covering. -/
theorem bpp_subset_sigma2 {A : Oracle} {L : Language} (h : InBPP A L) : InSigma2 A L := by
  rcases h with ⟨M, hM⟩
  let Mamp := slAmplifiedMachine M
  let kFn : Nat → Nat := fun n => slShiftCount (M.coinBound n)
  let mFn : Nat → Nat := fun n => slAmpCoinLen (M.coinBound n)
  have hk_le : ∀ n, kFn n ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp n := by
    intro n
    have hcb := M.coinBound_le n
    have h1 : 1 ≤ (n + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [kFn, slShiftCount]
    unfold polyBound at hcb ⊢
    nlinarith
  have hm_le : ∀ n, mFn n ≤ polyBound Mamp.polyCoeff Mamp.polyExp n := by
    intro n
    show slAmpCoinLen (M.coinBound n) ≤ polyBound Mamp.polyCoeff Mamp.polyExp n
    rw [← slAmplifiedMachine_coinBound M n]
    exact Mamp.coinBound_le n
  let cTot := (13 * M.polyCoeff + 2) * Mamp.polyCoeff + Mamp.polyCoeff
  let dTot := M.polyExp + Mamp.polyExp
  have hkm_le : ∀ n, kFn n * mFn n ≤ polyBound cTot dTot n := by
    intro n
    calc
      kFn n * mFn n
          ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp n *
            polyBound Mamp.polyCoeff Mamp.polyExp n := Nat.mul_le_mul (hk_le n) (hm_le n)
      _ = polyBound ((13 * M.polyCoeff + 2) * Mamp.polyCoeff) dTot n :=
        polyBound_mul_eq _ _ _ _ _
      _ ≤ polyBound cTot dTot n := polyBound_mono_cd (Nat.le_add_right _ _) le_rfl
  have hm_tot : ∀ n, mFn n ≤ polyBound cTot dTot n := by
    intro n
    exact le_trans (hm_le n) (polyBound_mono_cd (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  refine ⟨{
    polyCoeff := cTot
    polyExp := dTot
    witBound₁ := fun n => kFn n * mFn n
    witBound₂ := mFn
    witBound₁_le := hkm_le
    witBound₂_le := hm_tot
    tree := fun x shiftsFlat y =>
      QueryTree.foldOrTree (List.ofFn fun i : Fin (kFn x.length) =>
        Mamp.tree x ((xorFin (mFn x.length) y
          (coinSlice (kFn x.length) (mFn x.length) shiftsFlat i)).cast
            (by simp [Mamp, mFn])))
    depth_le := fun x shiftsFlat y => by
      have hd := QueryTree.depth_foldOrTree_le (D := Mamp.timeBound x.length)
        (List.ofFn fun i : Fin (kFn x.length) =>
          Mamp.tree x ((xorFin (mFn x.length) y
            (coinSlice (kFn x.length) (mFn x.length) shiftsFlat i)).cast
              (by simp [Mamp, mFn]))) (by
          intro t ht
          rw [List.mem_ofFn] at ht
          rcases ht with ⟨i, rfl⟩
          exact Mamp.depth_le x _)
      simp only [List.length_ofFn, ProbOracleMachine.timeBound] at hd
      calc
        (QueryTree.foldOrTree _).depth
            ≤ kFn x.length * polyBound Mamp.polyCoeff Mamp.polyExp x.length := hd
        _ ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp x.length *
            polyBound Mamp.polyCoeff Mamp.polyExp x.length := Nat.mul_le_mul_right _ (hk_le _)
        _ = polyBound ((13 * M.polyCoeff + 2) * Mamp.polyCoeff) dTot x.length :=
          polyBound_mul_eq _ _ _ _ _
        _ ≤ polyBound cTot dTot x.length := polyBound_mono_cd (Nat.le_add_right _ _) le_rfl
    qlen_le := fun x shiftsFlat y => by
      have hq := QueryTree.maxQueryLen_foldOrTree_le (L := Mamp.timeBound x.length)
        (List.ofFn fun i : Fin (kFn x.length) =>
          Mamp.tree x ((xorFin (mFn x.length) y
            (coinSlice (kFn x.length) (mFn x.length) shiftsFlat i)).cast
              (by simp [Mamp, mFn]))) (by
          intro t ht
          rw [List.mem_ofFn] at ht
          rcases ht with ⟨i, rfl⟩
          exact Mamp.qlen_le x _)
      exact le_trans hq (polyBound_mono_cd (Nat.le_add_left _ _) (Nat.le_add_left _ _)) },
    fun x => ?_⟩
  let S : Fin (2 ^ mFn x.length) → Bool := fun z =>
    evalRun Mamp A x (z.cast (by simp [Mamp, mFn]))
  have hpar := sl_params_valid (M.coinBound x.length)
  have hsl := sipser_lautemann_shift_cover (mFn x.length) (kFn x.length)
    (slErrorExp (M.coinBound x.length)) S hpar.1 hpar.2
  have herr := slAmplifiedMachine_error hM x
  constructor
  · intro hx
    rcases (hsl.1 (herr.1 hx)).2 with ⟨shifts, hcov⟩
    refine ⟨joinCoins (kFn x.length) (mFn x.length) shifts, fun y => ?_⟩
    simp only [QueryTree.eval_foldOrTree, List.any_eq_true, List.mem_ofFn]
    rcases hcov y with ⟨i, hi⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [coinSlice_joinCoins]
    exact hi
  · rintro ⟨shiftsFlat, hall⟩
    cases hL : L x with
    | true => rfl
    | false =>
        exfalso
        have hnot := (hsl.2 (herr.2 hL) (coinSlice (kFn x.length) (mFn x.length) shiftsFlat)).2
        apply hnot
        intro y
        have hy := hall y
        simp only [QueryTree.eval_foldOrTree, List.any_eq_true, List.mem_ofFn] at hy
        rcases hy with ⟨_, ⟨i, rfl⟩, hi⟩
        exact ⟨i, hi⟩

/-- **Relativizing Sipser–Gács–Lautemann Theorem (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`):**
every `BPP^A` language lies in both `Σ_2^{P,A}` and `Π_2^{P,A}`. -/
theorem bpp_subset_sigma2_inter_pi2 {A : Oracle} {L : Language} (h : InBPP A L) :
    InSigma2 A L ∧ InPi2 A L :=
  ⟨bpp_subset_sigma2 h, (inSigma2_compl_iff_inPi2 A L).1 (bpp_subset_sigma2 (inBPP_compl h))⟩

/-- Summary of the basic relativizing probabilistic complexity lattice for every oracle `A`. -/
theorem bf99_basic_lattice (A : Oracle) (L : Language) :
    (InP A L → InZPP A L) ∧
    (InZPP A L ↔ InRP A L ∧ InCoRP A L) ∧
    (InRP A L → InBPP A L) ∧
    (InCoRP A L → InBPP A L) ∧
    (InRP A L → InNP A L) ∧
    (InBPP A L → InSigma2 A L ∧ InPi2 A L) :=
  ⟨inP_subset_inZPP, inZPP_iff_rp_and_corp A L, inRP_subset_inBPP,
   inCoRP_subset_inBPP, inRP_subset_inNP, bpp_subset_sigma2_inter_pi2⟩

end PNP.BF99OneSidedTwoSidedCore
