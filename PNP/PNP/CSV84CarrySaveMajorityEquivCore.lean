/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSV84AC0ReducibilityCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-!
# Constant-Depth Equivalence Web for Majority, Sorting, Counting, Carry-Save Addition, and Multiplication (CSV84)

This module formalizes the core symmetric, comparison, and arithmetic equivalence web of
Chandra, Stockmeyer, and Vishkin (*SIAM J. Comput.* 13(2):423–439, 1984, §§3–4):

1. **Core Families (`Section 1`):**
   - `thFamily` (`TH`: all thresholds `k ≤ hammingWeight x`),
   - `exactFamily` (`EXACT`: exact-weight indicators `hammingWeight x = k`),
   - `sortFamily` (`SORT`: descending-sorted `0/1` prefix `k + 1 ≤ hammingWeight x`),
   - `countFamily` (`COUNT`: binary representation of `hammingWeight x` in `bitWidth n` bits),
   - `iterAddFamily` (`ITER_ADD`: binary sum of `m = ⌊√n⌋` unsigned `m`-bit integers),
   - `multFamily` (`MULT`: `2 * ⌊n / 2⌋`-bit binary product of two `⌊n / 2⌋`-bit integers).
2. **Symmetric & Comparison Equivalences (`Section 2`):**
   - `MAJ ≡_{AC⁰} TH` (constant padding into `MAJ_{2n}` and direct threshold selection),
   - `SORT ≡_{AC⁰} TH` (shifted prefix identification),
   - `EXACT ≡_{AC⁰} TH` (`EXACT_k = TH_k ∧ ¬TH_{k+1}` and `TH_k = ⋁_{j ≥ k} EXACT_j`),
   - `COUNT ≡_{AC⁰} EXACT` / `TH ≤_{AC⁰} COUNT` (bitwise disjunction over exact weights and
     depth-`2` binary threshold comparison `geConstCircuit`).
3. **Carry-Save `3`-to-`2` Adder & `ITER_ADD ≤_{AC⁰} COUNT` (`Section 3`):**
   - Explicit `AC⁰` 3-to-2 carry-save adder (`csa3to2`) with exact arithmetic invariant
     `a + b + c = sum + 2 * carry`,
   - Two-pass column-counting reduction (`m → w₁ = bitWidth m → w₂ = bitWidth w₁`) followed by
     width-`b = bitWidth w₂` block-splitting (`2 ^ (w₂ * b) ≤ 1024 * (m + 1)`), depth-`2` DNF
     block-sum tables, and a single carry-lookahead `ADD_2` circuit, establishing
     `ITER_ADD ≤_{AC⁰} COUNT` in constant depth `≤ 9` and polynomial size `O(n⁵)`.
4. **Multiplication & CSV84 Bit-Packing (`Section 4`):**
   - `MULT ≤_{AC⁰} ITER_ADD` via schoolbook partial products in depth `≤ 2` and size `O(n²)`,
   - `COUNT ≤_{AC⁰} MULT` via CSV84's spaced bit-packing trick (`(∑ x_i 2^{i w}) · (∑ 2^{j w})`
     isolates `hammingWeight x` in block `n - 1` with zero carry overflow) in depth `1` and size
     `O(n²)`, closing the entire unconditional `MAJ ≡ TH ≡ EXACT ≡ SORT ≡ COUNT ≡ ITER_ADD ≡ MULT`
     equivalence web (`csv84_majority_equivalence_web`).
-/

namespace PNP.CSV84CarrySaveMajorityEquivCore

open PNP.CSV84AC0ReducibilityCore

private theorem bit_of_lt (F : BoolFnFamily) {n j : Nat} (hj : j < F.outLen n) (x : Fin n → Bool) :
    F.bit n j x = F.eval n x ⟨j, hj⟩ := by
  simp [BoolFnFamily.bit, hj]

private theorem bit_of_ge (F : BoolFnFamily) {n j : Nat} (hj : ¬ j < F.outLen n) (x : Fin n → Bool) :
    F.bit n j x = false := by
  simp [BoolFnFamily.bit, hj]

/-! ## Section 1: Bit-Width Arithmetic and Core CSV84 Function Families -/

/-- Binary bit-width `Nat.log2 n + 1`, sufficient to represent every natural number `≤ n`. -/
def bitWidth (n : Nat) : Nat :=
  Nat.log2 n + 1

/-- Every `bitWidth n` is at least `1`. -/
theorem bitWidth_pos (n : Nat) : 1 ≤ bitWidth n :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every natural number `n` satisfies `n < 2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  unfold bitWidth
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

/-- For every `n ≥ 1`, `2 ^ Nat.log2 n ≤ n`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  have hne : n ≠ 0 := by omega
  have hlog := Nat.log2_eq_log_two (n := n)
  rw [hlog]
  exact Nat.pow_log_le_self 2 hne

/-- For every `n ≥ 1`, `bitWidth n ≤ n`. -/
theorem bitWidth_le_self {n : Nat} (hn : 1 ≤ n) : bitWidth n ≤ n := by
  unfold bitWidth
  have hlt : Nat.log2 n < n := by
    have h1 := two_pow_log2_le hn
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega
  omega

/-- For every `n : Nat`, `bitWidth n ≤ n + 1`. -/
theorem bitWidth_le_add_one (n : Nat) : bitWidth n ≤ n + 1 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have := bitWidth_le_self (by omega : 1 ≤ n); omega

private theorem sq_le_two_pow_pred_of_ge_seven : ∀ u : Nat, 7 ≤ u → u * u ≤ 2 ^ (u - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, _ => by decide
  | u + 8, _ => by
      have ih := sq_le_two_pow_pred_of_ge_seven (u + 7) (by omega)
      have hstep : (u + 8) * (u + 8) ≤ 2 * ((u + 7) * (u + 7)) := by nlinarith
      have hpow : 2 * 2 ^ (u + 6) = 2 ^ (u + 7) := by
        rw [Nat.pow_succ 2 (u + 6), Nat.mul_comm]
      calc (u + 8) * (u + 8)
          ≤ 2 * ((u + 7) * (u + 7)) := hstep
        _ ≤ 2 * 2 ^ (u + 6) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (u + 7) := hpow

/-- Elementary quadratic-vs-exponential bound `u * u ≤ 2 ^ (u - 1) + 9` for all `u : Nat`. -/
theorem sq_le_two_pow_pred_add_nine : ∀ u : Nat, u * u ≤ 2 ^ (u - 1) + 9
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by decide
  | u + 7 => Nat.le_trans (sq_le_two_pow_pred_of_ge_seven (u + 7) (by omega)) (Nat.le_add_right _ 9)

/-- Two-pass block-size bound for CSV84 iterated addition: letting `w₁ = bitWidth m`,
`w₂ = bitWidth w₁`, and `b = bitWidth w₂`, we have `2 ^ (w₂ * b) ≤ 1024 * (m + 1)`. -/
theorem two_pow_block_bits_le (m : Nat) :
    2 ^ (bitWidth (bitWidth m) * bitWidth (bitWidth (bitWidth m))) ≤ 1024 * (m + 1) := by
  let w₁ := bitWidth m
  let w₂ := bitWidth w₁
  let b := bitWidth w₂
  have hw₁_pos : 1 ≤ w₁ := bitWidth_pos m
  have hw₂_pos : 1 ≤ w₂ := bitWidth_pos w₁
  have hb_le : b ≤ w₂ := bitWidth_le_self hw₂_pos
  have hpow_w₁ : 2 ^ (w₂ - 1) ≤ w₁ := by
    have hsub : w₂ - 1 = Nat.log2 w₁ := by dsimp only [w₂, bitWidth]; omega
    rw [hsub]
    exact two_pow_log2_le hw₁_pos
  have hexp : w₂ * b ≤ Nat.log2 m + 10 := by
    have h1 : w₂ * b ≤ w₂ * w₂ := Nat.mul_le_mul_left w₂ hb_le
    have h2 := sq_le_two_pow_pred_add_nine w₂
    dsimp only [w₁, bitWidth] at hpow_w₁
    omega
  have hlogm : 2 ^ Nat.log2 m ≤ m + 1 := by
    by_cases hm : m = 0
    · subst hm; decide
    · exact Nat.le_trans (two_pow_log2_le (by omega)) (Nat.le_succ m)
  calc 2 ^ (w₂ * b)
      ≤ 2 ^ (Nat.log2 m + 10) := Nat.pow_le_pow_right (by omega) hexp
    _ = 2 ^ Nat.log2 m * 2 ^ 10 := Nat.pow_add 2 (Nat.log2 m) 10
    _ = 1024 * 2 ^ Nat.log2 m := by ring
    _ ≤ 1024 * (m + 1) := Nat.mul_le_mul_left 1024 hlogm

/-- All-thresholds family `TH`: on an `n`-bit input `x`, output bit `k : Fin (n + 1)` is
`decide (k.val ≤ hammingWeight x)`. -/
def thFamily : BoolFnFamily where
  outLen n := n + 1
  eval _ x k := decide (k.val ≤ hammingWeight x)

/-- Exact-weight family `EXACT`: on an `n`-bit input `x`, output bit `k : Fin (n + 1)` is
`decide (hammingWeight x = k.val)`. -/
def exactFamily : BoolFnFamily where
  outLen n := n + 1
  eval _ x k := decide (hammingWeight x = k.val)

/-- Sorting family `SORT`: on an `n`-bit input `x`, output bit `k : Fin n` is
`decide (k.val + 1 ≤ hammingWeight x)` (the descending-sorted `1…10…0` permutation of `x`). -/
def sortFamily : BoolFnFamily where
  outLen n := n
  eval _ x k := decide (k.val + 1 ≤ hammingWeight x)

/-- `sortFamily` produces a sorted (monotone non-increasing) bit sequence: if bit `j` is `true`
and `i ≤ j`, then bit `i` is `true`. -/
theorem sortFamily_antitone {n : Nat} (x : Fin n → Bool) {i j : Fin n}
    (hij : i.val ≤ j.val) (hj : sortFamily.eval n x j = true) :
    sortFamily.eval n x i = true := by
  simp only [sortFamily, decide_eq_true_eq] at hj ⊢
  omega

/-- `sortFamily` preserves Hamming weight: `hammingWeight (sortFamily.eval n x) = hammingWeight x`. -/
theorem hammingWeight_sortFamily (n : Nat) (x : Fin n → Bool) :
    hammingWeight (sortFamily.eval n x) = hammingWeight x := by
  unfold hammingWeight sortFamily
  have hle := hammingWeight_le x
  have himg : (Finset.univ.filter fun k : Fin n => decide (k.val + 1 ≤ hammingWeight x) = true).image
      Fin.val = Finset.range (hammingWeight x) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro hj; exact ⟨⟨j, by omega⟩, Nat.succ_le_of_lt hj, rfl⟩
  calc (Finset.univ.filter fun k : Fin n => decide (k.val + 1 ≤ hammingWeight x) = true).card
      = ((Finset.univ.filter fun k : Fin n =>
          decide (k.val + 1 ≤ hammingWeight x) = true).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range (hammingWeight x)).card := by rw [himg]
    _ = hammingWeight x := Finset.card_range _

/-- Binary counting family `COUNT`: on an `n`-bit input `x`, outputs the `bitWidth n`-bit LSB-first
binary representation of `hammingWeight x`. -/
def countFamily : BoolFnFamily where
  outLen n := bitWidth n
  eval _ x j := (hammingWeight x).testBit j.val

/-- The output of `countFamily` decodes to the exact Hamming weight of `x`. -/
theorem bitsToNat_countFamily (n : Nat) (x : Fin n → Bool) :
    bitsToNat (countFamily.eval n x) = hammingWeight x := by
  apply bitsToNat_testBit
  exact Nat.lt_of_le_of_lt (hammingWeight_le x) (lt_two_pow_bitWidth n)

/-- Extracts the `r`-th `m`-bit unsigned integer (where `m = Nat.sqrt n`) from an `n`-bit input. -/
def iterAddRow (n : Nat) (x : Fin n → Bool) (r : Fin (Nat.sqrt n)) : Nat :=
  let m := Nat.sqrt n
  bitsToNat fun c : Fin m =>
    x ⟨r.val * m + c.val, by
      have hsq : m * m ≤ n := Nat.sqrt_le n
      have h1 : r.val * m + c.val < (r.val + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
      omega⟩

/-- Integer sum of the `m = Nat.sqrt n` unsigned `m`-bit integers encoded in `x : Fin n → Bool`. -/
def iterAddSum (n : Nat) (x : Fin n → Bool) : Nat :=
  ∑ r : Fin (Nat.sqrt n), iterAddRow n x r

/-- Upper bound: `iterAddSum n x < 2 ^ (Nat.sqrt n + bitWidth (Nat.sqrt n))`. -/
theorem iterAddSum_lt (n : Nat) (x : Fin n → Bool) :
    iterAddSum n x < 2 ^ (Nat.sqrt n + bitWidth (Nat.sqrt n)) := by
  let m := Nat.sqrt n
  have hle : iterAddSum n x ≤ m * 2 ^ m := by
    unfold iterAddSum
    calc (∑ r : Fin m, iterAddRow n x r)
        ≤ ∑ _r : Fin m, 2 ^ m :=
          Finset.sum_le_sum fun r _ => Nat.le_of_lt (bitsToNat_lt _)
      _ = m * 2 ^ m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmlt : m < 2 ^ bitWidth m := lt_two_pow_bitWidth m
  have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  calc iterAddSum n x
      ≤ m * 2 ^ m := hle
    _ < 2 ^ bitWidth m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hmlt hpow_pos
    _ = 2 ^ (m + bitWidth m) := by rw [Nat.pow_add, Nat.mul_comm]

/-- Iterated addition family `ITER_ADD`: sums `m = Nat.sqrt n` unsigned `m`-bit integers encoded
in `x`, outputting the `(m + bitWidth m)`-bit LSB-first binary sum. -/
def iterAddFamily : BoolFnFamily where
  outLen n := Nat.sqrt n + bitWidth (Nat.sqrt n)
  eval n x j := (iterAddSum n x).testBit j.val

/-- The output of `iterAddFamily` decodes to `iterAddSum n x`. -/
theorem bitsToNat_iterAddFamily (n : Nat) (x : Fin n → Bool) :
    bitsToNat (iterAddFamily.eval n x) = iterAddSum n x :=
  bitsToNat_testBit (iterAddSum_lt n x)

/-- Binary multiplication family `MULT`: splits an `n`-bit input into two `m = n / 2`-bit unsigned
integers `a` and `b`, and outputs the `(2 * m)`-bit LSB-first binary product `a * b`. -/
def multFamily : BoolFnFamily where
  outLen n := 2 * (n / 2)
  eval n x j :=
    let m := n / 2
    let a : Fin m → Bool := fun i => x ⟨i.val, by omega⟩
    let b : Fin m → Bool := fun i => x ⟨m + i.val, by omega⟩
    (bitsToNat a * bitsToNat b).testBit j.val

/-- The output of `multFamily` decodes to the exact integer product `a * b`. -/
theorem bitsToNat_multFamily (n : Nat) (x : Fin n → Bool) :
    bitsToNat (multFamily.eval n x) =
      bitsToNat (fun i : Fin (n / 2) => x ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin (n / 2) => x ⟨n / 2 + i.val, by omega⟩) := by
  apply bitsToNat_testBit
  dsimp only [multFamily]
  have ha := bitsToNat_lt (fun i : Fin (n / 2) => x ⟨i.val, by omega⟩)
  have hb := bitsToNat_lt (fun i : Fin (n / 2) => x ⟨n / 2 + i.val, by omega⟩)
  calc bitsToNat (fun i : Fin (n / 2) => x ⟨i.val, by omega⟩) *
        bitsToNat (fun i : Fin (n / 2) => x ⟨n / 2 + i.val, by omega⟩)
      < 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (2 * (n / 2)) := by rw [← Nat.pow_add, Nat.two_mul]

/-! ## Section 2: Symmetric & Comparison Equivalence Web (`MAJ ≡ TH ≡ SORT ≡ EXACT ≡ COUNT`) -/

/-- `TH ≤_{AC⁰} MAJ` in depth `≤ 1` and linear size `2 * n + 1` via `threshFromMajCircuit`. -/
theorem csv84_th_reduces_to_maj : AC0Reduces thFamily majFamily := by
  refine ⟨1, 2, 1, fun n k => threshFromMajCircuit n k.val, ?_, ?_, ?_⟩
  · intro n k; exact (threshFromMajCircuit_spec n k.val).1
  · intro n k
    dsimp only
    have h := (threshFromMajCircuit_spec n k.val).2.1
    rw [Nat.pow_one]
    omega
  · intro n k x
    exact (threshFromMajCircuit_spec n k.val).2.2 x

/-- `MAJ ≤_{AC⁰} TH` in depth `1` and linear size `n + 1` by selecting threshold `(n + 1) / 2`. -/
theorem csv84_maj_reduces_to_th : AC0Reduces majFamily thFamily := by
  refine ⟨1, 1, 1, fun n _ => .oracle ((n + 1) / 2) ((List.finRange n).map .var), ?_, ?_, ?_⟩
  · intro n _
    dsimp only [AC0OracleCircuit.depth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    omega
  · intro n _
    dsimp only [AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
    rw [Nat.one_mul, Nat.pow_one]
    omega
  · intro n _ x
    dsimp only
    rw [AC0OracleCircuit.eval_oracle]
    have hcongr :
        thFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))).length
          ((n + 1) / 2)
          (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := thFamily)))[i.val]).eval x) =
        thFamily.bit n ((n + 1) / 2) x := by
      apply BoolFnFamily.bit_congr thFamily (by simp) _
      intro i h1 h2; simp
    rw [hcongr]
    have hlt : (n + 1) / 2 < thFamily.outLen n := by dsimp only [thFamily]; omega
    rw [bit_of_lt thFamily hlt]
    dsimp only [thFamily, majFamily, BoolFnFamily.ofPred]
    exact decide_eq_decide.mpr (by omega)

/-- `MAJ ≡_{AC⁰} TH`. -/
theorem csv84_maj_equiv_th : AC0Equiv majFamily thFamily :=
  ⟨csv84_maj_reduces_to_th, csv84_th_reduces_to_maj⟩

/-- `SORT ≤_{AC⁰} TH` in depth `1` and size `n + 1`: bit `k` of `SORT_n` is `TH_{k + 1}^n`. -/
theorem csv84_sort_reduces_to_th : AC0Reduces sortFamily thFamily := by
  refine ⟨1, 1, 1, fun n k => .oracle (k.val + 1) ((List.finRange n).map .var), ?_, ?_, ?_⟩
  · intro n k
    dsimp only [AC0OracleCircuit.depth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    omega
  · intro n k
    dsimp only [AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
    rw [Nat.one_mul, Nat.pow_one]
    omega
  · intro n k x
    dsimp only
    rw [AC0OracleCircuit.eval_oracle]
    have hcongr :
        thFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))).length
          (k.val + 1)
          (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := thFamily)))[i.val]).eval x) =
        thFamily.bit n (k.val + 1) x := by
      apply BoolFnFamily.bit_congr thFamily (by simp) _
      intro i h1 h2; simp
    rw [hcongr]
    have hlt : k.val + 1 < thFamily.outLen n := by
      have hk := k.isLt; dsimp only [sortFamily] at hk; dsimp only [thFamily]; omega
    rw [bit_of_lt thFamily hlt]
    rfl

/-- `TH ≤_{AC⁰} SORT` in depth `1` and size `n + 1`: `TH_0 = true`, `TH_{k+1} = SORT_k`. -/
theorem csv84_th_reduces_to_sort : AC0Reduces thFamily sortFamily := by
  refine ⟨1, 1, 1, fun n k =>
    if k.val = 0 then .const true
    else .oracle (k.val - 1) ((List.finRange n).map .var), ?_, ?_, ?_⟩
  · intro n k
    dsimp only
    split_ifs
    · exact Nat.zero_le 1
    · dsimp only [AC0OracleCircuit.depth]
      have h0 : AC0OracleCircuit.depth.listMaxDepth
          ((List.finRange n).map (AC0OracleCircuit.var (G := sortFamily))) ≤ 0 := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
      omega
  · intro n k
    dsimp only
    split_ifs
    · dsimp only [AC0OracleCircuit.size]; rw [Nat.one_mul, Nat.pow_one]; omega
    · dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le 1
        ((List.finRange n).map (AC0OracleCircuit.var (G := sortFamily))) (by
          intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
      rw [Nat.one_mul, Nat.pow_one]
      omega
  · intro n k x
    dsimp only
    split_ifs with hk0
    · simp [thFamily, hk0]
    · rw [AC0OracleCircuit.eval_oracle]
      have hcongr :
          sortFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := sortFamily))).length
            (k.val - 1)
            (fun i => (((List.finRange n).map
              (AC0OracleCircuit.var (G := sortFamily)))[i.val]).eval x) =
          sortFamily.bit n (k.val - 1) x := by
        apply BoolFnFamily.bit_congr sortFamily (by simp) _
        intro i h1 h2; simp
      rw [hcongr]
      have hlt : k.val - 1 < sortFamily.outLen n := by
        have hk := k.isLt; dsimp only [thFamily] at hk; dsimp only [sortFamily]; omega
      rw [bit_of_lt sortFamily hlt]
      dsimp only [sortFamily, thFamily]
      exact decide_eq_decide.mpr (by omega)

/-- `SORT ≡_{AC⁰} TH`. -/
theorem csv84_sort_equiv_th : AC0Equiv sortFamily thFamily :=
  ⟨csv84_sort_reduces_to_th, csv84_th_reduces_to_sort⟩

/-- `EXACT ≤_{AC⁰} TH` in depth `2` and linear size `O(n)` via `EXACT_k = TH_k ∧ ¬TH_{k+1}`. -/
theorem csv84_exact_reduces_to_th : AC0Reduces exactFamily thFamily := by
  let mkCirc : (n : Nat) → Fin (exactFamily.outLen n) → AC0OracleCircuit thFamily n := fun n k =>
    let vars := (List.finRange n).map (AC0OracleCircuit.var (G := thFamily))
    .bigAnd [.oracle k.val vars, .neg (.oracle (k.val + 1) vars)]
  refine ⟨2, 3, 1, mkCirc, ?_, ?_, ?_⟩
  · intro n k
    dsimp only [mkCirc, AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    omega
  · intro n k
    dsimp only [mkCirc, AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
    have hsum := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
    rw [Nat.pow_one]
    omega
  · intro n k x
    dsimp only [mkCirc]
    simp only [AC0OracleCircuit.eval_bigAnd, List.all_cons, List.all_nil, Bool.and_true,
      AC0OracleCircuit.eval_neg, AC0OracleCircuit.eval_oracle]
    have hcongr1 :
        thFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))).length k.val
          (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := thFamily)))[i.val]).eval x) =
        thFamily.bit n k.val x := by
      apply BoolFnFamily.bit_congr thFamily (by simp) _
      intro i h1 h2; simp
    have hcongr2 :
        thFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := thFamily))).length
          (k.val + 1)
          (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := thFamily)))[i.val]).eval x) =
        thFamily.bit n (k.val + 1) x := by
      apply BoolFnFamily.bit_congr thFamily (by simp) _
      intro i h1 h2; simp
    rw [hcongr1, hcongr2]
    have hk_lt : k.val < thFamily.outLen n := k.isLt
    rw [bit_of_lt thFamily hk_lt]
    by_cases hk1 : k.val + 1 < thFamily.outLen n
    · rw [bit_of_lt thFamily hk1]
      dsimp only [thFamily, exactFamily]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    · rw [bit_of_ge thFamily hk1]
      dsimp only [thFamily, exactFamily]
      simp only [Bool.not_false, Bool.and_true]
      have hkeq : k.val = n := by
        have h1 := k.isLt; dsimp only [exactFamily] at h1
        dsimp only [thFamily] at hk1; omega
      have hwle := hammingWeight_le x
      exact decide_eq_decide.mpr (by omega)

/-- `TH ≤_{AC⁰} EXACT` in depth `2` and size `O(n²)` via `TH_k = ⋁_{j = k}^n EXACT_j`. -/
theorem csv84_th_reduces_to_exact : AC0Reduces thFamily exactFamily := by
  let mkCirc : (n : Nat) → Fin (thFamily.outLen n) → AC0OracleCircuit exactFamily n := fun n k =>
    let vars := (List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))
    .bigOr (((List.range (n + 1)).filter fun j => decide (k.val ≤ j)).map fun j =>
      .oracle j vars)
  refine ⟨2, 2, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n k
    dsimp only [mkCirc, AC0OracleCircuit.depth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        ((((List.range (n + 1)).filter fun j => decide (k.val ≤ j)).map fun j =>
          AC0OracleCircuit.oracle (G := exactFamily) j
            ((List.finRange n).map AC0OracleCircuit.var))) ≤ 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0OracleCircuit.depth]
      omega
    omega
  · intro n k
    dsimp only [mkCirc, AC0OracleCircuit.size]
    have hvars := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hvars
    have hsum := AC0OracleCircuit.listSumSize_le (n + 1)
      ((((List.range (n + 1)).filter fun j => decide (k.val ≤ j)).map fun j =>
        AC0OracleCircuit.oracle (G := exactFamily) j
          ((List.finRange n).map AC0OracleCircuit.var))) (by
        intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]
        omega)
    have hlen : (((List.range (n + 1)).filter fun j => decide (k.val ≤ j)).map fun j =>
        AC0OracleCircuit.oracle (G := exactFamily) j
          ((List.finRange n).map AC0OracleCircuit.var)).length ≤ n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hmul : (((List.range (n + 1)).filter fun j => decide (k.val ≤ j)).map fun j =>
        AC0OracleCircuit.oracle (G := exactFamily) j
          ((List.finRange n).map AC0OracleCircuit.var)).length * (n + 1) ≤ (n + 1) * (n + 1) :=
      Nat.mul_le_mul_right _ hlen
    have hq : 1 + (n + 1) * (n + 1) ≤ 2 * (n + 2) ^ 2 := by nlinarith
    omega
  · intro n k x
    dsimp only [mkCirc]
    rw [AC0OracleCircuit.eval_bigOr, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Function.comp_def, AC0OracleCircuit.eval_oracle, thFamily]
    constructor
    · rintro ⟨j, ⟨hjlt, hkj⟩, hev⟩
      have hcongr :
          exactFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))).length j
            (fun i => (((List.finRange n).map
              (AC0OracleCircuit.var (G := exactFamily)))[i.val]).eval x) =
          exactFamily.bit n j x := by
        apply BoolFnFamily.bit_congr exactFamily (by simp) _
        intro i h1 h2; simp
      rw [hcongr] at hev
      simp only [BoolFnFamily.bit, exactFamily, hjlt, ↓reduceDIte, decide_eq_true_eq] at hev
      omega
    · intro hkw
      have hwle := hammingWeight_le x
      refine ⟨hammingWeight x, ⟨by omega, hkw⟩, ?_⟩
      have hcongr :
          exactFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))).length
            (hammingWeight x)
            (fun i => (((List.finRange n).map
              (AC0OracleCircuit.var (G := exactFamily)))[i.val]).eval x) =
          exactFamily.bit n (hammingWeight x) x := by
        apply BoolFnFamily.bit_congr exactFamily (by simp) _
        intro i h1 h2; simp
      rw [hcongr]
      have hlt : hammingWeight x < exactFamily.outLen n := by dsimp only [exactFamily]; omega
      rw [bit_of_lt exactFamily hlt]
      simp [exactFamily]

/-- `EXACT ≡_{AC⁰} TH`. -/
theorem csv84_exact_equiv_th : AC0Equiv exactFamily thFamily :=
  ⟨csv84_exact_reduces_to_th, csv84_th_reduces_to_exact⟩

/-- `COUNT ≤_{AC⁰} EXACT` in depth `2` and size `O(n²)` via
`COUNT_n(x)[b] = ⋁_{k ≤ n, k.testBit b} EXACT_k^n(x)`. -/
theorem csv84_count_reduces_to_exact : AC0Reduces countFamily exactFamily := by
  let mkCirc : (n : Nat) → Fin (countFamily.outLen n) → AC0OracleCircuit exactFamily n := fun n b =>
    let vars := (List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))
    .bigOr (((List.range (n + 1)).filter fun k => k.testBit b.val).map fun k =>
      .oracle k vars)
  refine ⟨2, 2, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n b
    dsimp only [mkCirc, AC0OracleCircuit.depth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        ((((List.range (n + 1)).filter fun k => k.testBit b.val).map fun k =>
          AC0OracleCircuit.oracle (G := exactFamily) k
            ((List.finRange n).map AC0OracleCircuit.var))) ≤ 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0OracleCircuit.depth]
      omega
    omega
  · intro n b
    dsimp only [mkCirc, AC0OracleCircuit.size]
    have hvars := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hvars
    have hsum := AC0OracleCircuit.listSumSize_le (n + 1)
      ((((List.range (n + 1)).filter fun k => k.testBit b.val).map fun k =>
        AC0OracleCircuit.oracle (G := exactFamily) k
          ((List.finRange n).map AC0OracleCircuit.var))) (by
        intro c hc
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]
        omega)
    have hlen : (((List.range (n + 1)).filter fun k => k.testBit b.val).map fun k =>
        AC0OracleCircuit.oracle (G := exactFamily) k
          ((List.finRange n).map AC0OracleCircuit.var)).length ≤ n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hmul : (((List.range (n + 1)).filter fun k => k.testBit b.val).map fun k =>
        AC0OracleCircuit.oracle (G := exactFamily) k
          ((List.finRange n).map AC0OracleCircuit.var)).length * (n + 1) ≤ (n + 1) * (n + 1) :=
      Nat.mul_le_mul_right _ hlen
    have hq : 1 + (n + 1) * (n + 1) ≤ 2 * (n + 2) ^ 2 := by nlinarith
    omega
  · intro n b x
    dsimp only [mkCirc]
    rw [AC0OracleCircuit.eval_bigOr, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      AC0OracleCircuit.eval_oracle, countFamily]
    constructor
    · rintro ⟨k, ⟨hklt, hbit⟩, hev⟩
      have hcongr :
          exactFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))).length k
            (fun i => (((List.finRange n).map
              (AC0OracleCircuit.var (G := exactFamily)))[i.val]).eval x) =
          exactFamily.bit n k x := by
        apply BoolFnFamily.bit_congr exactFamily (by simp) _
        intro i h1 h2; simp
      rw [hcongr] at hev
      simp only [BoolFnFamily.bit, exactFamily, hklt, ↓reduceDIte, decide_eq_true_eq] at hev
      rwa [hev]
    · intro hbit
      have hwle := hammingWeight_le x
      refine ⟨hammingWeight x, ⟨by omega, hbit⟩, ?_⟩
      have hcongr :
          exactFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := exactFamily))).length
            (hammingWeight x)
            (fun i => (((List.finRange n).map
              (AC0OracleCircuit.var (G := exactFamily)))[i.val]).eval x) =
          exactFamily.bit n (hammingWeight x) x := by
        apply BoolFnFamily.bit_congr exactFamily (by simp) _
        intro i h1 h2; simp
      rw [hcongr]
      have hlt : hammingWeight x < exactFamily.outLen n := by dsimp only [exactFamily]; omega
      rw [bit_of_lt exactFamily hlt]
      simp [exactFamily]

/-- Bitwise lexicographic characterization of `k ≤ v` for two `w`-bit unsigned integers
`k, v < 2 ^ w`. -/
theorem le_iff_testBit_lex : ∀ (w k v : Nat), k < 2 ^ w → v < 2 ^ w →
    (k ≤ v ↔
      (∀ i < w, v.testBit i = k.testBit i) ∨
      ∃ b < w, v.testBit b = true ∧ k.testBit b = false ∧
        ∀ j, b < j → j < w → v.testBit j = k.testBit j)
  | 0, k, v, hk, hv => by
      have hk0 : k = 0 := by omega
      have hv0 : v = 0 := by omega
      subst hk0; subst hv0
      simp
  | w + 1, k, v, hk, hv => by
      have hks : k = k % 2 ^ w + (if k.testBit w then 2 ^ w else 0) := by
        have hdiv : k / 2 ^ w = if k.testBit w then 1 else 0 := by
          have hlt2 : k / 2 ^ w < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
            simpa only [Nat.pow_succ, Nat.mul_comm] using hk
          rw [Nat.testBit_eq_decide_div_mod_eq]
          cases hq : k / 2 ^ w with
          | zero => simp
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
        have hmod := Nat.div_add_mod k (2 ^ w)
        rw [hdiv] at hmod
        split_ifs at hmod ⊢ <;> omega
      have hvs : v = v % 2 ^ w + (if v.testBit w then 2 ^ w else 0) := by
        have hdiv : v / 2 ^ w = if v.testBit w then 1 else 0 := by
          have hlt2 : v / 2 ^ w < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
            simpa only [Nat.pow_succ, Nat.mul_comm] using hv
          rw [Nat.testBit_eq_decide_div_mod_eq]
          cases hq : v / 2 ^ w with
          | zero => simp
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
        have hmod := Nat.div_add_mod v (2 ^ w)
        rw [hdiv] at hmod
        split_ifs at hmod ⊢ <;> omega
      have hkm : k % 2 ^ w < 2 ^ w := Nat.mod_lt k (Nat.pow_pos (by omega))
      have hvm : v % 2 ^ w < 2 ^ w := Nat.mod_lt v (Nat.pow_pos (by omega))
      have hkbit : ∀ i < w, (k % 2 ^ w).testBit i = k.testBit i := fun i hi => by
        rw [Nat.testBit_mod_two_pow]; simp [hi]
      have hvbit : ∀ i < w, (v % 2 ^ w).testBit i = v.testBit i := fun i hi => by
        rw [Nat.testBit_mod_two_pow]; simp [hi]
      cases hvw : v.testBit w <;> cases hkw : k.testBit w
      · -- both false
        have hiff := le_iff_testBit_lex w (k % 2 ^ w) (v % 2 ^ w) hkm hvm
        simp only [hvw, hkw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hks hvs
        have hle_iff : k ≤ v ↔ k % 2 ^ w ≤ v % 2 ^ w := by omega
        rw [hle_iff, hiff]
        constructor
        · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
          · left; intro i hi
            by_cases hiw : i < w
            · rw [← hvbit i hiw, ← hkbit i hiw]; exact heq i hiw
            · have hieq : i = w := by omega
              subst hieq; rw [hvw, hkw]
          · right; refine ⟨b, by omega, by rwa [← hvbit b hbw], by rwa [← hkbit b hbw], ?_⟩
            intro j hbj hjw
            by_cases hj : j < w
            · rw [← hvbit j hj, ← hkbit j hj]; exact hhi j hbj hj
            · have hjeq : j = w := by omega
              subst hjeq; rw [hvw, hkw]
        · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
          · left; intro i hi; rw [hvbit i hi, hkbit i hi]; exact heq i (by omega)
          · have hblt : b < w := by
              by_contra hge
              have hbe : b = w := by omega
              subst hbe; rw [hvw] at hvb; cases hvb
            right; refine ⟨b, hblt, by rwa [hvbit b hblt], by rwa [hkbit b hblt], ?_⟩
            intro j hbj hjw
            rw [hvbit j hjw, hkbit j hjw]; exact hhi j hbj (by omega)
      · -- v.testBit w = false, k.testBit w = true => v < k
        simp only [hvw, hkw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hks hvs
        constructor
        · intro hle; omega
        · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
          · have hw := heq w (Nat.lt_succ_self w); rw [hvw, hkw] at hw; cases hw
          · by_cases hblt : b < w
            · have hw := hhi w hblt (Nat.lt_succ_self w); rw [hvw, hkw] at hw; cases hw
            · have hbe : b = w := by omega
              subst hbe; rw [hvw] at hvb; cases hvb
      · -- v.testBit w = true, k.testBit w = false => k < v
        simp only [hvw, hkw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hks hvs
        constructor
        · intro _
          right
          exact ⟨w, Nat.lt_succ_self w, hvw, hkw, fun j h1 h2 => by omega⟩
        · intro _; omega
      · -- both true
        have hiff := le_iff_testBit_lex w (k % 2 ^ w) (v % 2 ^ w) hkm hvm
        simp only [hvw, hkw, ↓reduceIte] at hks hvs
        have hle_iff : k ≤ v ↔ k % 2 ^ w ≤ v % 2 ^ w := by omega
        rw [hle_iff, hiff]
        constructor
        · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
          · left; intro i hi
            by_cases hiw : i < w
            · rw [← hvbit i hiw, ← hkbit i hiw]; exact heq i hiw
            · have hieq : i = w := by omega
              subst hieq; rw [hvw, hkw]
          · right; refine ⟨b, by omega, by rwa [← hvbit b hbw], by rwa [← hkbit b hbw], ?_⟩
            intro j hbj hjw
            by_cases hj : j < w
            · rw [← hvbit j hj, ← hkbit j hj]; exact hhi j hbj hj
            · have hjeq : j = w := by omega
              subst hjeq; rw [hvw, hkw]
        · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
          · left; intro i hi; rw [hvbit i hi, hkbit i hi]; exact heq i (by omega)
          · have hblt : b < w := by
              by_contra hge
              have hbe : b = w := by omega
              subst hbe; rw [hkw] at hkb; cases hkb
            right; refine ⟨b, hblt, by rwa [hvbit b hblt], by rwa [hkbit b hblt], ?_⟩
            intro j hbj hjw
            rw [hvbit j hjw, hkbit j hjw]; exact hhi j hbj (by omega)

/-- Depth-`2` `AC⁰` circuit testing whether the `w`-bit unsigned integer represented by `cs` is
at least the constant `k` (`k ≤ bitsToNat cs`). -/
def geConstCircuit {G : BoolFnFamily} {n : Nat}
    (cs : List (AC0OracleCircuit G n)) (w k : Nat) : AC0OracleCircuit G n :=
  let lit (i : Nat) (b : Bool) : AC0OracleCircuit G n :=
    if b then cs.getD i (.const false) else .neg (cs.getD i (.const false))
  let eqTerm : AC0OracleCircuit G n :=
    .bigAnd ((List.range w).map fun i => lit i (k.testBit i))
  let gtTerms : List (AC0OracleCircuit G n) :=
    ((List.range w).filter fun b => !(k.testBit b)).map fun b =>
      .bigAnd (cs.getD b (.const false) ::
        ((List.range (w - (b + 1))).map fun t => lit (b + 1 + t) (k.testBit (b + 1 + t))))
  .bigOr (eqTerm :: gtTerms)

/-- Full specification (depth `≤ D + 2`, size `≤ O(w² · M)`, exact evaluation) of
`geConstCircuit`. -/
theorem geConstCircuit_spec {G : BoolFnFamily} {n : Nat}
    (cs : List (AC0OracleCircuit G n)) {w D M : Nat} (hM : 1 ≤ M)
    (hlen : cs.length = w)
    (hd : ∀ c ∈ cs, c.depth ≤ D) (hs : ∀ c ∈ cs, c.size ≤ M)
    (k : Nat) (hk : k < 2 ^ w) :
    (geConstCircuit cs w k).depth ≤ D + 2 ∧
    (geConstCircuit cs w k).size ≤ 1 + (w + 1) * (1 + w * (M + 1)) ∧
    ∀ x : Fin n → Bool,
      (geConstCircuit cs w k).eval x =
        decide (k ≤ bitsToNat (fun i : Fin w => (cs[i.val]'(by omega)).eval x)) := by
  have hget_d : ∀ i, (cs.getD i (.const false)).depth ≤ D := fun i => by
    by_cases h : i < cs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hd _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.depth]
      exact Nat.zero_le D
  have hget_s : ∀ i, (cs.getD i (.const false)).size ≤ M := fun i => by
    by_cases h : i < cs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hs _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.size]
      exact hM
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [geConstCircuit, AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        (AC0OracleCircuit.bigAnd ((List.range w).map fun i =>
            if k.testBit i then cs.getD i (.const false) else .neg (cs.getD i (.const false))) ::
          (((List.range w).filter fun b => !(k.testBit b)).map fun b =>
            AC0OracleCircuit.bigAnd (cs.getD b (.const false) ::
              ((List.range (w - (b + 1))).map fun t =>
                if k.testBit (b + 1 + t) then cs.getD (b + 1 + t) (.const false)
                else .neg (cs.getD (b + 1 + t) (.const false)))))) ≤ D + 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hr
      · dsimp only [AC0OracleCircuit.depth]
        have h1 : AC0OracleCircuit.depth.listMaxDepth ((List.range w).map fun i =>
            if k.testBit i then cs.getD i (.const false) else .neg (cs.getD i (.const false))) ≤ D := by
          apply AC0OracleCircuit.listMaxDepth_le
          intro a ha
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          split_ifs <;> exact hget_d i
        omega
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
        dsimp only [AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
        have h1 : AC0OracleCircuit.depth.listMaxDepth ((List.range (w - (b + 1))).map fun t =>
            if k.testBit (b + 1 + t) then cs.getD (b + 1 + t) (.const false)
            else .neg (cs.getD (b + 1 + t) (.const false))) ≤ D := by
          apply AC0OracleCircuit.listMaxDepth_le
          intro a ha
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
          split_ifs <;> exact hget_d (b + 1 + t)
        have hb := hget_d b
        omega
    omega
  · dsimp only [geConstCircuit, AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le (1 + w * (M + 1))
      (AC0OracleCircuit.bigAnd ((List.range w).map fun i =>
          if k.testBit i then cs.getD i (.const false) else .neg (cs.getD i (.const false))) ::
        (((List.range w).filter fun b => !(k.testBit b)).map fun b =>
          AC0OracleCircuit.bigAnd (cs.getD b (.const false) ::
            ((List.range (w - (b + 1))).map fun t =>
              if k.testBit (b + 1 + t) then cs.getD (b + 1 + t) (.const false)
              else .neg (cs.getD (b + 1 + t) (.const false)))))) (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hr
        · dsimp only [AC0OracleCircuit.size]
          have h1 := AC0OracleCircuit.listSumSize_le (M + 1) ((List.range w).map fun i =>
              if k.testBit i then cs.getD i (.const false) else .neg (cs.getD i (.const false))) (by
              intro a ha
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
              have hi := hget_s i
              split_ifs <;> [omega; (dsimp only [AC0OracleCircuit.size]; omega)])
          rw [List.length_map, List.length_range] at h1
          omega
        · obtain ⟨b, hbmem, rfl⟩ := List.mem_map.mp hr
          have hbw : b < w := List.mem_range.mp (List.mem_filter.mp hbmem).1
          dsimp only [AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
          have h1 := AC0OracleCircuit.listSumSize_le (M + 1)
            ((List.range (w - (b + 1))).map fun t =>
              if k.testBit (b + 1 + t) then cs.getD (b + 1 + t) (.const false)
              else .neg (cs.getD (b + 1 + t) (.const false))) (by
              intro a ha
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
              have ht := hget_s (b + 1 + t)
              split_ifs <;> [omega; (dsimp only [AC0OracleCircuit.size]; omega)])
          rw [List.length_map, List.length_range] at h1
          have hsb := hget_s b
          have hmul : (w - (b + 1)) * (M + 1) + (M + 1) ≤ w * (M + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right (M + 1) (by omega)
          omega)
    have hlen_list :
        (AC0OracleCircuit.bigAnd ((List.range w).map fun i =>
            if k.testBit i then cs.getD i (.const false) else .neg (cs.getD i (.const false))) ::
          (((List.range w).filter fun b => !(k.testBit b)).map fun b =>
            AC0OracleCircuit.bigAnd (cs.getD b (.const false) ::
              ((List.range (w - (b + 1))).map fun t =>
                if k.testBit (b + 1 + t) then cs.getD (b + 1 + t) (.const false)
                else .neg (cs.getD (b + 1 + t) (.const false)))))).length ≤ w + 1 := by
      simp only [List.length_cons, List.length_map]
      have hf := List.length_filter_le (fun b => !(k.testBit b)) (List.range w)
      rw [List.length_range] at hf
      omega
    have hmul := Nat.mul_le_mul_right (1 + w * (M + 1)) hlen_list
    omega
  · intro x
    let vVec : Fin w → Bool := fun i => (cs[i.val]'(by omega)).eval x
    let v : Nat := bitsToNat vVec
    have hv_lt : v < 2 ^ w := bitsToNat_lt vVec
    have hlit : ∀ (i : Nat) (hi : i < w) (b : Bool),
        (if b then cs.getD i (.const false) else .neg (cs.getD i (.const false))).eval x = true ↔
        v.testBit i = b := by
      intro i hi b
      have hget : cs.getD i (.const false) = cs[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hlen, hi]
      have hvt : v.testBit i = (cs[i]'(by omega)).eval x := by
        dsimp only [v]
        rw [testBit_bitsToNat]
        simp [hi, vVec]
      rw [hget, hvt]
      cases b <;> simp
    dsimp only [geConstCircuit]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, le_iff_testBit_lex w k v hk hv_lt]
    simp only [AC0OracleCircuit.eval_bigOr, List.any_cons, Bool.or_eq_true, List.any_map,
      List.any_eq_true, List.mem_filter, List.mem_range, Bool.not_eq_true', Function.comp_def,
      AC0OracleCircuit.eval_bigAnd, List.all_cons, List.all_map, List.all_eq_true, Bool.and_eq_true]
    constructor
    · rintro (heq | ⟨b, ⟨hbw, hkb⟩, ⟨hvb, hhi⟩⟩)
      · left; intro i hi
        exact (hlit i hi (k.testBit i)).mp (heq i hi)
      · right
        have hgetb : cs.getD b (.const false) = cs[b]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, hlen, hbw]
        have hvbt : v.testBit b = true := by
          rw [hgetb] at hvb
          dsimp only [v]
          rw [testBit_bitsToNat]
          simpa [hbw, vVec] using hvb
        refine ⟨b, hbw, hvbt, hkb, fun j hbj hjw => ?_⟩
        have ht := hhi (j - (b + 1)) (by omega)
        have hidx : b + 1 + (j - (b + 1)) = j := by omega
        rw [hidx] at ht
        exact (hlit j hjw (k.testBit j)).mp ht
    · rintro (heq | ⟨b, hbw, hvb, hkb, hhi⟩)
      · left; intro i hi
        exact (hlit i hi (k.testBit i)).mpr (heq i hi)
      · right
        refine ⟨b, ⟨hbw, hkb⟩, ?_, ?_⟩
        · have hgetb : cs.getD b (.const false) = cs[b]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, hlen, hbw]
          rw [hgetb]
          dsimp only [v] at hvb
          rw [testBit_bitsToNat] at hvb
          simpa [hbw, vVec] using hvb
        · intro t ht
          have htw : b + 1 + t < w := by omega
          exact (hlit (b + 1 + t) htw (k.testBit (b + 1 + t))).mpr (hhi (b + 1 + t) (by omega) htw)

/-- `TH ≤_{AC⁰} COUNT` in depth `≤ 3` and polynomial size `O(n³)` via `geConstCircuit`. -/
theorem csv84_th_reduces_to_count : AC0Reduces thFamily countFamily := by
  let mkCirc : (n : Nat) → Fin (thFamily.outLen n) → AC0OracleCircuit countFamily n := fun n k =>
    let vars := (List.finRange n).map (AC0OracleCircuit.var (G := countFamily))
    let cs := (List.range (bitWidth n)).map fun j => AC0OracleCircuit.oracle j vars
    geConstCircuit cs (bitWidth n) k.val
  refine ⟨3, 4, 3, mkCirc, ?_, ?_, ?_⟩
  · intro n k
    dsimp only [mkCirc]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    have hvars := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hvars
    have hklt : k.val < 2 ^ bitWidth n :=
      Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) (lt_two_pow_bitWidth n)
    have hspec := geConstCircuit_spec (G := countFamily) (n := n)
      ((List.range (bitWidth n)).map fun j =>
        AC0OracleCircuit.oracle j ((List.finRange n).map AC0OracleCircuit.var))
      (w := bitWidth n) (D := 1) (M := n + 1) (by omega) (by simp)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.depth]; omega)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]; omega)
      k.val hklt
    exact hspec.1
  · intro n k
    dsimp only [mkCirc]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
    have hvars := AC0OracleCircuit.listSumSize_le 1
      ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) (by
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at hvars
    have hklt : k.val < 2 ^ bitWidth n :=
      Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) (lt_two_pow_bitWidth n)
    have hspec := geConstCircuit_spec (G := countFamily) (n := n)
      ((List.range (bitWidth n)).map fun j =>
        AC0OracleCircuit.oracle j ((List.finRange n).map AC0OracleCircuit.var))
      (w := bitWidth n) (D := 1) (M := n + 1) (by omega) (by simp)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.depth]; omega)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]; omega)
      k.val hklt
    have hbw : bitWidth n ≤ n + 1 := bitWidth_le_add_one n
    have hq : 1 + (bitWidth n + 1) * (1 + bitWidth n * (n + 1 + 1)) ≤ 4 * (n + 2) ^ 3 := by
      have h1 : bitWidth n * (n + 2) ≤ (n + 1) * (n + 2) := Nat.mul_le_mul_right _ hbw
      have h2 : (bitWidth n + 1) * (1 + bitWidth n * (n + 2)) ≤
          (n + 2) * (1 + (n + 1) * (n + 2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    exact Nat.le_trans hspec.2.1 hq
  · intro n k x
    dsimp only [mkCirc]
    have hklt : k.val < 2 ^ bitWidth n :=
      Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) (lt_two_pow_bitWidth n)
    have hspec := geConstCircuit_spec (G := countFamily) (n := n)
      ((List.range (bitWidth n)).map fun j =>
        AC0OracleCircuit.oracle j ((List.finRange n).map AC0OracleCircuit.var))
      (w := bitWidth n) (D := 1) (M := n + 1) (by omega) (by simp)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.depth]
        have h0 : AC0OracleCircuit.depth.listMaxDepth
            ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) ≤ 0 := by
          apply AC0OracleCircuit.listMaxDepth_le
          intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl
        omega)
      (fun c hc => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]
        have hvars := AC0OracleCircuit.listSumSize_le 1
          ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))) (by
            intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_refl 1)
        simp only [List.length_map, List.length_finRange, Nat.mul_one] at hvars
        omega)
      k.val hklt
    rw [hspec.2.2 x]
    have hval : bitsToNat (fun i : Fin (bitWidth n) =>
        (((List.range (bitWidth n)).map fun j =>
          AC0OracleCircuit.oracle (G := countFamily) j
            ((List.finRange n).map AC0OracleCircuit.var))[i.val]'(by simp)).eval x) =
        hammingWeight x := by
      have heq : (fun i : Fin (bitWidth n) =>
          (((List.range (bitWidth n)).map fun j =>
            AC0OracleCircuit.oracle (G := countFamily) j
              ((List.finRange n).map AC0OracleCircuit.var))[i.val]'(by simp)).eval x) =
          countFamily.eval n x := by
        funext i
        simp only [List.getElem_map, List.getElem_range, AC0OracleCircuit.eval_oracle]
        have hcongr :
            countFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := countFamily))).length
              i.val
              (fun q => (AC0OracleCircuit.var (G := countFamily) (List.finRange n)[q.val]).eval x) =
            countFamily.bit n i.val x := by
          apply BoolFnFamily.bit_congr countFamily (by simp) _
          intro q h1 h2; simp
        rw [hcongr]
        have hilt : i.val < countFamily.outLen n := i.isLt
        rw [bit_of_lt countFamily hilt]
        rfl
      rw [heq]
      exact bitsToNat_countFamily n x
    rw [hval]
    rfl

/-- `COUNT ≡_{AC⁰} TH`. -/
theorem csv84_count_equiv_th : AC0Equiv countFamily thFamily :=
  ⟨ac0Reduces_trans csv84_count_reduces_to_exact csv84_exact_reduces_to_th,
   csv84_th_reduces_to_count⟩

/-! ## Section 3: Carry-Save `3`-to-`2` Adder and `ITER_ADD ≤_{AC⁰} COUNT` -/

/-- Exact 3-to-2 carry-save adder sum bit `a_i ⊕ b_i ⊕ c_i`. -/
def csa3to2Sum {w : Nat} (a b c : Fin w → Bool) : Fin (w + 1) → Bool := fun i =>
  if h : i.val < w then xor (xor (a ⟨i.val, h⟩) (b ⟨i.val, h⟩)) (c ⟨i.val, h⟩) else false

/-- Exact 3-to-2 carry-save adder shifted carry bit: bit `i + 1` is `MAJ_3(a_i, b_i, c_i)`,
and bit `0` is `false`. -/
def csa3to2Carry {w : Nat} (a b c : Fin w → Bool) : Fin (w + 1) → Bool := fun i =>
  if h : 0 < i.val then
    let k : Fin w := ⟨i.val - 1, by omega⟩
    (a k && b k) || (a k && c k) || (b k && c k)
  else false

/-- Exact arithmetic invariant of the 3-to-2 carry-save adder:
`bitsToNat (csa3to2Sum a b c) + bitsToNat (csa3to2Carry a b c) = a + b + c`. -/
theorem csa3to2_sum_invariant {w : Nat} (a b c : Fin w → Bool) :
    bitsToNat (csa3to2Sum a b c) + bitsToNat (csa3to2Carry a b c) =
      bitsToNat a + bitsToNat b + bitsToNat c := by
  have hsum : bitsToNat (csa3to2Sum a b c) =
      ∑ i : Fin w, if xor (xor (a i) (b i)) (c i) then 2 ^ i.val else 0 := by
    unfold bitsToNat csa3to2Sum
    rw [Fin.sum_univ_castSucc]
    simp
  have hcarry : bitsToNat (csa3to2Carry a b c) =
      ∑ i : Fin w,
        if (a i && b i) || (a i && c i) || (b i && c i) then 2 * 2 ^ i.val else 0 := by
    unfold bitsToNat csa3to2Carry
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hsum, hcarry]
  unfold bitsToNat
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases c i <;> simp <;> omega

/-- Depth-`2` `AC⁰` 3-input majority circuit `MAJ_3(a, b, c) = (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)`. -/
def maj3Circuit {G : BoolFnFamily} {n : Nat}
    (a b c : AC0OracleCircuit G n) : AC0OracleCircuit G n :=
  .bigOr [.bigAnd [a, b], .bigAnd [a, c], .bigAnd [b, c]]

/-- Evaluation, depth (`≤ D + 2`), and size of `maj3Circuit`. -/
theorem maj3Circuit_spec {G : BoolFnFamily} {n : Nat}
    (a b c : AC0OracleCircuit G n) {D : Nat}
    (ha : a.depth ≤ D) (hb : b.depth ≤ D) (hc : c.depth ≤ D) :
    (maj3Circuit a b c).depth ≤ D + 2 ∧
    (maj3Circuit a b c).size ≤ 2 * (a.size + b.size + c.size) + 4 ∧
    ∀ x : Fin n → Bool,
      (maj3Circuit a b c).eval x =
        ((a.eval x && b.eval x) || (a.eval x && c.eval x) || (b.eval x && c.eval x)) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · dsimp only [maj3Circuit, AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]; omega
  · dsimp only [maj3Circuit, AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]; omega
  · simp [maj3Circuit, Bool.or_assoc]

/-- One column-counting pass reducing `R` rows of `L`-bit circuits into `W = bitWidth R` rows
of `(L + W)`-bit circuits using one layer of `COUNT_R` oracle gates. -/
def columnCountPass {n R L : Nat}
    (mat : Fin R → Fin L → AC0OracleCircuit countFamily n) :
    Fin (bitWidth R) → Fin (L + bitWidth R) → AC0OracleCircuit countFamily n := fun k j =>
  if h : k.val ≤ j.val ∧ j.val < k.val + L then
    .oracle k.val ((List.finRange R).map fun r => mat r ⟨j.val - k.val, by omega⟩)
  else
    .const false

/-- Depth, size, and exact row-sum preservation of `columnCountPass`. -/
theorem columnCountPass_spec {n R L D M : Nat} (_hM : 1 ≤ M)
    (mat : Fin R → Fin L → AC0OracleCircuit countFamily n)
    (hd : ∀ r c, (mat r c).depth ≤ D) (hs : ∀ r c, (mat r c).size ≤ M) :
    (∀ k j, (columnCountPass mat k j).depth ≤ D + 1) ∧
    (∀ k j, (columnCountPass mat k j).size ≤ 1 + R * M) ∧
    ∀ x : Fin n → Bool,
      (∑ k : Fin (bitWidth R), bitsToNat fun j : Fin (L + bitWidth R) =>
          (columnCountPass mat k j).eval x) =
      ∑ r : Fin R, bitsToNat fun c : Fin L => (mat r c).eval x := by
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    dsimp only [columnCountPass]
    split_ifs
    · dsimp only [AC0OracleCircuit.depth]
      have hmax : AC0OracleCircuit.depth.listMaxDepth
          ((List.finRange R).map fun r => mat r ⟨j.val - k.val, by omega⟩) ≤ D := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro a ha
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
        exact hd r _
      omega
    · exact Nat.zero_le _
  · intro k j
    dsimp only [columnCountPass]
    split_ifs
    · dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le M
        ((List.finRange R).map fun r => mat r ⟨j.val - k.val, by omega⟩) (by
          intro a ha
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
          exact hs r _)
      rw [List.length_map, List.length_finRange] at hsum
      omega
    · dsimp only [AC0OracleCircuit.size]; omega
  · intro x
    let colWt (c : Fin L) : Nat := hammingWeight fun r : Fin R => (mat r c).eval x
    have heval : ∀ (k : Fin (bitWidth R)) (j : Fin (L + bitWidth R)),
        (columnCountPass mat k j).eval x =
          if h : k.val ≤ j.val ∧ j.val < k.val + L then
            (colWt ⟨j.val - k.val, by omega⟩).testBit k.val
          else false := by
      intro k j
      dsimp only [columnCountPass]
      split_ifs with h
      · rw [AC0OracleCircuit.eval_oracle]
        have hcongr :
            countFamily.bit ((List.finRange R).map fun r => mat r ⟨j.val - k.val, by omega⟩).length
              k.val
              (fun i => (((List.finRange R).map fun r =>
                mat r ⟨j.val - k.val, by omega⟩)[i.val]).eval x) =
            countFamily.bit R k.val (fun r : Fin R => (mat r ⟨j.val - k.val, by omega⟩).eval x) := by
          apply BoolFnFamily.bit_congr countFamily (by simp) k.val
          intro i h1 h2; simp
        rw [hcongr]
        simp [BoolFnFamily.bit, countFamily, k.isLt, colWt]
      · simp
    have hrow : ∀ k : Fin (bitWidth R),
        bitsToNat (fun j : Fin (L + bitWidth R) => (columnCountPass mat k j).eval x) =
          ∑ c : Fin L, if (colWt c).testBit k.val then 2 ^ (k.val + c.val) else 0 := by
      intro k
      unfold bitsToNat
      have h1 : (∑ j : Fin (L + bitWidth R),
            if (columnCountPass mat k j).eval x = true then 2 ^ j.val else 0) =
          ∑ j : Fin (L + bitWidth R),
            if h : k.val ≤ j.val ∧ j.val < k.val + L then
              if (colWt ⟨j.val - k.val, by omega⟩).testBit k.val then 2 ^ j.val else 0
            else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [heval k j]
        by_cases h : k.val ≤ j.val ∧ j.val < k.val + L
        · simp [h]
        · simp [h]
      rw [h1]
      have hfilt :
          (∑ j : Fin (L + bitWidth R),
            if h : k.val ≤ j.val ∧ j.val < k.val + L then
              if (colWt ⟨j.val - k.val, by omega⟩).testBit k.val then 2 ^ j.val else 0
            else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (L + bitWidth R) =>
              k.val ≤ j.val ∧ j.val < k.val + L),
            if h : k.val ≤ j.val ∧ j.val < k.val + L then
              if (colWt ⟨j.val - k.val, by omega⟩).testBit k.val then 2 ^ j.val else 0
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : k.val ≤ j.val ∧ j.val < k.val + L <;> simp [h]
      rw [hfilt]
      symm
      refine Finset.sum_bij
        (fun c _ => (⟨k.val + c.val, by omega⟩ : Fin (L + bitWidth R)))
        ?_ ?_ ?_ ?_
      · intro c _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro c₁ _ c₂ _ heq
        have hval : k.val + c₁.val = k.val + c₂.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        have hcond := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val - k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro c _
        have hcond : k.val ≤ k.val + c.val ∧ k.val + c.val < k.val + L := ⟨by omega, by omega⟩
        simp [hcond]
    calc (∑ k : Fin (bitWidth R),
            bitsToNat fun j : Fin (L + bitWidth R) => (columnCountPass mat k j).eval x)
        = ∑ k : Fin (bitWidth R),
            ∑ c : Fin L, if (colWt c).testBit k.val then 2 ^ (k.val + c.val) else 0 :=
          Finset.sum_congr rfl fun k _ => hrow k
      _ = ∑ c : Fin L,
            ∑ k : Fin (bitWidth R),
              (if (colWt c).testBit k.val then 2 ^ k.val else 0) * 2 ^ c.val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · rw [Nat.pow_add]
          · simp
      _ = ∑ c : Fin L,
            (∑ k : Fin (bitWidth R), if (colWt c).testBit k.val then 2 ^ k.val else 0) *
              2 ^ c.val :=
          Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ c : Fin L, colWt c * 2 ^ c.val := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hlt : colWt c < 2 ^ bitWidth R :=
            Nat.lt_of_le_of_lt (hammingWeight_le _) (lt_two_pow_bitWidth R)
          have hdec : (∑ k : Fin (bitWidth R), if (colWt c).testBit k.val then 2 ^ k.val else 0) =
              colWt c := bitsToNat_testBit hlt
          rw [hdec]
      _ = ∑ c : Fin L, ∑ r : Fin R, if (mat r c).eval x then 2 ^ c.val else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [colWt]
          rw [hammingWeight_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
      _ = ∑ r : Fin R, bitsToNat fun c : Fin L => (mat r c).eval x := by
          rw [Finset.sum_comm]
          rfl

/-- Exact integer block sum of `R` rows of `b`-bit values packed into a single `(R * b)`-bit
mask `α : Nat`. -/
def blockSumVal (R b α : Nat) : Nat :=
  ∑ r : Fin R, ∑ t : Fin b, if α.testBit (r.val * b + t.val) then 2 ^ t.val else 0

/-- Depth-`2` DNF truth-table circuit computing output bit `s` of the block sum of `R` rows of
`b`-bit subcircuits (`K = R * b` input wires). -/
def blockSumBitCircuit {G : BoolFnFamily} {n R b : Nat} (hb : 0 < b)
    (blk : Fin R → Fin b → AC0OracleCircuit G n) (s : Nat) : AC0OracleCircuit G n :=
  let K := R * b
  let wire (idx : Fin K) : AC0OracleCircuit G n :=
    blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
        ⟨idx.val % b, Nat.mod_lt _ hb⟩
  .bigOr (((List.range (2 ^ K)).filter fun α => (blockSumVal R b α).testBit s).map fun α =>
    .bigAnd ((List.finRange K).map fun idx =>
      if α.testBit idx.val then wire idx else .neg (wire idx)))

/-- Depth (`≤ D + 2`), size (`≤ 1 + 2^(R*b) * (1 + R*b * (M + 1))`), and exact evaluation
specification of `blockSumBitCircuit`. -/
theorem blockSumBitCircuit_spec {G : BoolFnFamily} {n R b D M : Nat} (hb : 0 < b)
    (blk : Fin R → Fin b → AC0OracleCircuit G n)
    (hd : ∀ r t, (blk r t).depth ≤ D) (hs : ∀ r t, (blk r t).size ≤ M) (s : Nat) :
    (blockSumBitCircuit hb blk s).depth ≤ D + 2 ∧
    (blockSumBitCircuit hb blk s).size ≤ 1 + 2 ^ (R * b) * (1 + R * b * (M + 1)) ∧
    ∀ x : Fin n → Bool,
      (blockSumBitCircuit hb blk s).eval x =
        (∑ r : Fin R, bitsToNat fun t : Fin b => (blk r t).eval x).testBit s := by
  let K := R * b
  let wire (idx : Fin K) : AC0OracleCircuit G n :=
    blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
        ⟨idx.val % b, Nat.mod_lt _ hb⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [blockSumBitCircuit, AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        (((List.range (2 ^ (R * b))).filter fun α => (blockSumVal R b α).testBit s).map fun α =>
          AC0OracleCircuit.bigAnd ((List.finRange (R * b)).map fun idx =>
            if α.testBit idx.val then
              blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                  ⟨idx.val % b, Nat.mod_lt _ hb⟩
            else .neg (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                           ⟨idx.val % b, Nat.mod_lt _ hb⟩))) ≤ D + 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0OracleCircuit.depth]
      have h1 : AC0OracleCircuit.depth.listMaxDepth ((List.finRange (R * b)).map fun idx =>
          if α.testBit idx.val then
            blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                ⟨idx.val % b, Nat.mod_lt _ hb⟩
          else .neg (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                         ⟨idx.val % b, Nat.mod_lt _ hb⟩)) ≤ D := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro a ha
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
        split_ifs <;> exact hd _ _
      omega
    omega
  · dsimp only [blockSumBitCircuit, AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le (1 + R * b * (M + 1))
      (((List.range (2 ^ (R * b))).filter fun α => (blockSumVal R b α).testBit s).map fun α =>
        AC0OracleCircuit.bigAnd ((List.finRange (R * b)).map fun idx =>
          if α.testBit idx.val then
            blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                ⟨idx.val % b, Nat.mod_lt _ hb⟩
          else .neg (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                         ⟨idx.val % b, Nat.mod_lt _ hb⟩))) (by
        intro c hc
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size]
        have h1 := AC0OracleCircuit.listSumSize_le (M + 1) ((List.finRange (R * b)).map fun idx =>
            if α.testBit idx.val then
              blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                  ⟨idx.val % b, Nat.mod_lt _ hb⟩
            else .neg (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                           ⟨idx.val % b, Nat.mod_lt _ hb⟩)) (by
            intro a ha
            obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
            have hw := hs ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
              ⟨idx.val % b, Nat.mod_lt _ hb⟩
            split_ifs
            · exact Nat.le_trans hw (Nat.le_succ M)
            · dsimp only [AC0OracleCircuit.size]; omega)
        rw [List.length_map, List.length_finRange] at h1
        omega)
    have hlen : (((List.range (2 ^ (R * b))).filter fun α =>
        (blockSumVal R b α).testBit s).map fun α =>
        AC0OracleCircuit.bigAnd ((List.finRange (R * b)).map fun idx =>
          if α.testBit idx.val then
            blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                ⟨idx.val % b, Nat.mod_lt _ hb⟩
          else .neg (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
                         ⟨idx.val % b, Nat.mod_lt _ hb⟩))).length ≤ 2 ^ (R * b) := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hmul := Nat.mul_le_mul_right (1 + R * b * (M + 1)) hlen
    omega
  · intro x
    let αx : Nat := bitsToNat fun idx : Fin K => (wire idx).eval x
    have hαx_lt : αx < 2 ^ K := bitsToNat_lt _
    have hαx_bit : ∀ idx : Fin K, αx.testBit idx.val = (wire idx).eval x := fun idx => by
      dsimp only [αx]
      rw [testBit_bitsToNat]
      simp [idx.isLt]
    have hval_eq : blockSumVal R b αx = ∑ r : Fin R, bitsToNat fun t : Fin b => (blk r t).eval x := by
      unfold blockSumVal bitsToNat
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      have hidx_lt : r.val * b + t.val < K := by
        have h1 : r.val * b + t.val < (r.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r.val + 1) * b ≤ R * b := Nat.mul_le_mul_right b r.isLt
        omega
      have hbit := hαx_bit ⟨r.val * b + t.val, hidx_lt⟩
      have hdiv : (r.val * b + t.val) / b = r.val := by
        rw [Nat.mul_comm r.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
      have hmod : (r.val * b + t.val) % b = t.val := by
        rw [Nat.mul_comm r.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hw_eq : wire ⟨r.val * b + t.val, hidx_lt⟩ = blk r t := by
        dsimp only [wire]
        congr 1 <;> exact Fin.ext (by omega)
      rw [hbit, hw_eq]
    rw [← hval_eq]
    dsimp only [blockSumBitCircuit]
    rw [AC0OracleCircuit.eval_bigOr, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      AC0OracleCircuit.eval_bigAnd, List.all_map, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · rintro ⟨α, ⟨hαlt, hbit⟩, hmatch⟩
      have hα_eq : α = αx := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < K
        · have hm := hmatch ⟨i, hi⟩
          rw [hαx_bit ⟨i, hi⟩]
          dsimp only [wire]
          cases htb : α.testBit i <;> simp [htb] at hm ⊢ <;> exact hm
        · have h1 : α < 2 ^ i :=
            Nat.lt_of_lt_of_le hαlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
          have h2 : αx < 2 ^ i :=
            Nat.lt_of_lt_of_le hαx_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1,
              Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]
      rwa [← hα_eq]
    · intro hbit
      refine ⟨αx, ⟨hαx_lt, hbit⟩, fun idx => ?_⟩
      have hb' := hαx_bit idx
      dsimp only [wire] at hb'
      rw [hb']
      cases hval : (blk ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm R b ▸ idx.isLt)⟩
          ⟨idx.val % b, Nat.mod_lt _ hb⟩).eval x <;> simp [hval]

private theorem bitsToNat_block_decomp {Q b : Nat} (hb : 0 < b) (f : Fin ((Q + 1) * b) → Bool) :
    bitsToNat f =
      ∑ q : Fin (Q + 1),
        (∑ t : Fin b, if f ⟨q.val * b + t.val, by
            have h1 : q.val * b + t.val < (q.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (q.val + 1) * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b q.isLt
            omega⟩ then 2 ^ t.val else 0) * 2 ^ (q.val * b) := by
  unfold bitsToNat
  have hmul : ∀ q : Fin (Q + 1),
      (∑ t : Fin b, if f ⟨q.val * b + t.val, by
            have h1 : q.val * b + t.val < (q.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (q.val + 1) * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b q.isLt
            omega⟩ then 2 ^ t.val else 0) * 2 ^ (q.val * b) =
      ∑ t : Fin b, if f ⟨q.val * b + t.val, by
            have h1 : q.val * b + t.val < (q.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (q.val + 1) * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b q.isLt
            omega⟩ then 2 ^ (q.val * b + t.val) else 0 := fun q => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [Nat.pow_add, Nat.mul_comm]
    · simp
  simp_rw [hmul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun qt _ => (⟨qt.1.val * b + qt.2.val, by
      have h1 : qt.1.val * b + qt.2.val < (qt.1.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (qt.1.val + 1) * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b qt.1.isLt
      omega⟩ : Fin ((Q + 1) * b)))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q₁, t₁⟩ _ ⟨q₂, t₂⟩ _ heq
    have hval : q₁.val * b + t₁.val = q₂.val * b + t₂.val := congrArg Fin.val heq
    have hq : q₁.val = q₂.val := by
      have h1 : (q₁.val * b + t₁.val) / b = q₁.val := by
        rw [Nat.mul_comm q₁.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t₁.isLt, Nat.add_zero]
      have h2 : (q₂.val * b + t₂.val) / b = q₂.val := by
        rw [Nat.mul_comm q₂.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t₂.isLt, Nat.add_zero]
      rw [hval] at h1; omega
    have ht : t₁.val = t₂.val := by
      have h1 : (q₁.val * b + t₁.val) % b = t₁.val := by
        rw [Nat.mul_comm q₁.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt]
      have h2 : (q₂.val * b + t₂.val) % b = t₂.val := by
        rw [Nat.mul_comm q₂.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t₂.isLt]
      rw [hval] at h1; omega
    exact Prod.ext (Fin.ext hq) (Fin.ext ht)
  · intro p _
    refine ⟨(⟨p.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm (Q + 1) b ▸ p.isLt)⟩,
             ⟨p.val % b, Nat.mod_lt _ hb⟩), Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    have := Nat.div_add_mod p.val b
    rw [Nat.mul_comm]
    omega

/-- **Chandra–Stockmeyer–Vishkin (1984, §3): `ITER_ADD ≤_{AC⁰} COUNT`.**
Two column-counting passes reduce `m = ⌊√n⌋` integers to `w₂ = bitWidth (bitWidth m)` integers,
width-`b = bitWidth w₂` block-splitting compresses them to two integers via depth-`2` DNF block
tables (`2 ^ (w₂ * b) ≤ 1024 * (m + 1)`), and a single carry-lookahead `ADD_2` circuit computes
the final binary sum in constant depth `≤ 9` and polynomial size `O(n⁶)`. -/
theorem csv84_iterAdd_reduces_to_count : AC0Reduces iterAddFamily countFamily := by
  let mkCirc : (n : Nat) → Fin (iterAddFamily.outLen n) → AC0OracleCircuit countFamily n :=
    fun n j =>
      let m := Nat.sqrt n
      let w₁ := bitWidth m
      let w₂ := bitWidth w₁
      let b := bitWidth w₂
      have hb : 0 < b := bitWidth_pos w₂
      let M0 : Fin m → Fin m → AC0OracleCircuit countFamily n := fun r c =>
        .var ⟨r.val * m + c.val, by
          have hsq : m * m ≤ n := Nat.sqrt_le n
          have h1 : r.val * m + c.val < (r.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
          omega⟩
      let M1 := columnCountPass M0
      let M2 := columnCountPass M1
      let L₂ := m + w₁ + w₂
      let Q := L₂ / b + 1
      let Wtot := (Q + 1) * b
      let blk (q : Fin Q) : Fin w₂ → Fin b → AC0OracleCircuit countFamily n := fun r t =>
        if h : q.val * b + t.val < L₂ then M2 r ⟨q.val * b + t.val, h⟩ else .const false
      let lowList : List (AC0OracleCircuit countFamily n) :=
        (List.finRange Wtot).map fun p =>
          if hq : p.val / b < Q then
            blockSumBitCircuit hb (blk ⟨p.val / b, hq⟩) (p.val % b)
          else .const false
      let highList : List (AC0OracleCircuit countFamily n) :=
        (List.finRange Wtot).map fun p =>
          if hq : 0 < p.val / b ∧ p.val / b - 1 < Q then
            blockSumBitCircuit hb (blk ⟨p.val / b - 1, hq.2⟩) (b + p.val % b)
          else .const false
      add2SubcircuitBit lowList highList Wtot j.val
  refine ⟨9, 10 ^ 8, 6, mkCirc, ?_, ?_, ?_⟩
  · intro n j
    dsimp only [mkCirc]
    let m := Nat.sqrt n
    let w₁ := bitWidth m
    let w₂ := bitWidth w₁
    let b := bitWidth w₂
    have hb : 0 < b := bitWidth_pos w₂
    let M0 : Fin m → Fin m → AC0OracleCircuit countFamily n := fun r c =>
      .var ⟨r.val * m + c.val, by
        have hsq : m * m ≤ n := Nat.sqrt_le n
        have h1 : r.val * m + c.val < (r.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
        omega⟩
    let M1 := columnCountPass M0
    let M2 := columnCountPass M1
    have hM1 := columnCountPass_spec (Nat.le_refl 1) M0 (fun _ _ => Nat.le_refl 0)
      (fun _ _ => Nat.le_refl 1)
    have hM2 := columnCountPass_spec (by omega : 1 ≤ 1 + m * 1) M1 hM1.1 hM1.2.1
    let L₂ := m + w₁ + w₂
    let Q := L₂ / b + 1
    let Wtot := (Q + 1) * b
    let blk (q : Fin Q) : Fin w₂ → Fin b → AC0OracleCircuit countFamily n := fun r t =>
      if h : q.val * b + t.val < L₂ then M2 r ⟨q.val * b + t.val, h⟩ else .const false
    have hblk_d : ∀ q r t, (blk q r t).depth ≤ 2 := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.1 r _; exact Nat.zero_le 2
    have hblk_s : ∀ q r t, (blk q r t).size ≤ 1 + w₁ * (1 + m * 1) := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.2.1 r _; dsimp only [AC0OracleCircuit.size]; omega
    have hL2_le : L₂ ≤ Q * b := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod L₂ b
      have hmod := Nat.mod_lt L₂ hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (L₂ / b) b]
      omega
    have hj_lt : j.val < Wtot + 1 := by
      have hj := j.isLt
      dsimp only [iterAddFamily] at hj
      have hQ : Q * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ Q)
      change j.val < (Q + 1) * b + 1
      have hle_mw : m + w₁ ≤ L₂ := by dsimp only [L₂]; omega
      have hjmw : j.val < m + w₁ := hj
      omega
    let lowList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : p.val / b < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b, hq⟩) (p.val % b)
        else .const false
    let highList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : 0 < p.val / b ∧ p.val / b - 1 < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b - 1, hq.2⟩) (b + p.val % b)
        else .const false
    have hspec := add2SubcircuitBit_spec lowList highList
      (w := Wtot) (D := 4)
      (M := 1 + 2 ^ (w₂ * b) * (1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1))) (by omega)
      (by simp [lowList]) (by simp [highList])
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      ⟨j.val, hj_lt⟩
    exact hspec.1
  · intro n j
    dsimp only [mkCirc]
    let m := Nat.sqrt n
    let w₁ := bitWidth m
    let w₂ := bitWidth w₁
    let b := bitWidth w₂
    have hb : 0 < b := bitWidth_pos w₂
    let M0 : Fin m → Fin m → AC0OracleCircuit countFamily n := fun r c =>
      .var ⟨r.val * m + c.val, by
        have hsq : m * m ≤ n := Nat.sqrt_le n
        have h1 : r.val * m + c.val < (r.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
        omega⟩
    let M1 := columnCountPass M0
    let M2 := columnCountPass M1
    have hM1 := columnCountPass_spec (Nat.le_refl 1) M0 (fun _ _ => Nat.le_refl 0)
      (fun _ _ => Nat.le_refl 1)
    have hM2 := columnCountPass_spec (by omega : 1 ≤ 1 + m * 1) M1 hM1.1 hM1.2.1
    let L₂ := m + w₁ + w₂
    let Q := L₂ / b + 1
    let Wtot := (Q + 1) * b
    let blk (q : Fin Q) : Fin w₂ → Fin b → AC0OracleCircuit countFamily n := fun r t =>
      if h : q.val * b + t.val < L₂ then M2 r ⟨q.val * b + t.val, h⟩ else .const false
    have hblk_d : ∀ q r t, (blk q r t).depth ≤ 2 := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.1 r _; exact Nat.zero_le 2
    have hblk_s : ∀ q r t, (blk q r t).size ≤ 1 + w₁ * (1 + m * 1) := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.2.1 r _; dsimp only [AC0OracleCircuit.size]; omega
    have hL2_le : L₂ ≤ Q * b := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod L₂ b
      have hmod := Nat.mod_lt L₂ hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (L₂ / b) b]
      omega
    have hj_lt : j.val < Wtot + 1 := by
      have hj := j.isLt
      dsimp only [iterAddFamily] at hj
      have hQ : Q * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ Q)
      change j.val < (Q + 1) * b + 1
      have hle_mw : m + w₁ ≤ L₂ := by dsimp only [L₂]; omega
      have hjmw : j.val < m + w₁ := hj
      omega
    let Mblk := 1 + 2 ^ (w₂ * b) * (1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1))
    let lowList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : p.val / b < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b, hq⟩) (p.val % b)
        else .const false
    let highList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : 0 < p.val / b ∧ p.val / b - 1 < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b - 1, hq.2⟩) (b + p.val % b)
        else .const false
    have hspec := add2SubcircuitBit_spec lowList highList
      (w := Wtot) (D := 4) (M := Mblk) (by omega)
      (by simp [lowList]) (by simp [highList])
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      ⟨j.val, hj_lt⟩
    -- Polynomial size algebra: m ≤ n, w₁ ≤ m + 1, w₂ ≤ w₁, b ≤ w₂, 2^(w₂*b) ≤ 1024*(m+1).
    have hm_le : m ≤ n := Nat.sqrt_le_self n
    have hw₁_le : w₁ ≤ m + 1 := bitWidth_le_add_one m
    have hw₂_le : w₂ ≤ w₁ := bitWidth_le_self (bitWidth_pos m)
    have hb_le : b ≤ w₂ := bitWidth_le_self (bitWidth_pos w₁)
    have h2K : 2 ^ (w₂ * b) ≤ 1024 * (m + 1) := two_pow_block_bits_le m
    have hN : 2 ≤ n + 2 := by omega
    have hM2_le : 1 + w₁ * (1 + m * 1) + 1 ≤ 2 * (n + 2) ^ 2 := by
      have h1 : w₁ * (1 + m) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hK_le : w₂ * b ≤ 1024 * (n + 2) := by
      have hlt : w₂ * b < 2 ^ (w₂ * b) := Nat.lt_two_pow_self
      omega
    have hMblk_le : Mblk ≤ 4 * 10 ^ 6 * (n + 2) ^ 4 := by
      dsimp only [Mblk]
      have h1 : w₂ * b * (1 + w₁ * (1 + m * 1) + 1) ≤ (1024 * (n + 2)) * (2 * (n + 2) ^ 2) :=
        Nat.mul_le_mul hK_le hM2_le
      have h2 : 1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1) ≤ 3000 * (n + 2) ^ 3 := by
        have hpos : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
        nlinarith
      have h3 : 2 ^ (w₂ * b) * (1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1)) ≤
          (1024 * (n + 2)) * (3000 * (n + 2) ^ 3) :=
        Nat.mul_le_mul (by omega) h2
      have hpos4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
      nlinarith
    have hWtot_le : Wtot ≤ 5 * (n + 2) := by
      dsimp only [Wtot, Q, L₂]
      have hmul_div : L₂ / b * b ≤ L₂ := Nat.div_mul_le_self L₂ b
      have hW_eq : (L₂ / b + 1 + 1) * b = L₂ / b * b + 2 * b := by ring
      rw [hW_eq]
      dsimp only [L₂] at hmul_div ⊢
      omega
    have hfinal : 4 * (1 + Wtot * (1 + (Wtot + 1) * (2 * Mblk + 1))) + 8 * Mblk + 11 ≤
        10 ^ 8 * (n + 2) ^ 6 := by
      have h1 : 2 * Mblk + 1 ≤ 9 * 10 ^ 6 * (n + 2) ^ 4 := by
        have hpos4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
        omega
      have hW1 : Wtot + 1 ≤ 6 * (n + 2) := by omega
      have h2 : (Wtot + 1) * (2 * Mblk + 1) ≤ (6 * (n + 2)) * (9 * 10 ^ 6 * (n + 2) ^ 4) :=
        Nat.mul_le_mul hW1 h1
      have h3 : 1 + (Wtot + 1) * (2 * Mblk + 1) ≤ 55 * 10 ^ 6 * (n + 2) ^ 5 := by
        have hpos5 : 1 ≤ (n + 2) ^ 5 := Nat.pow_pos (by omega)
        have : (6 * (n + 2)) * (9 * 10 ^ 6 * (n + 2) ^ 4) = 54 * 10 ^ 6 * (n + 2) ^ 5 := by ring
        omega
      have h4 : Wtot * (1 + (Wtot + 1) * (2 * Mblk + 1)) ≤
          (5 * (n + 2)) * (55 * 10 ^ 6 * (n + 2) ^ 5) :=
        Nat.mul_le_mul hWtot_le h3
      have h5 : (5 * (n + 2)) * (55 * 10 ^ 6 * (n + 2) ^ 5) = 275 * 10 ^ 6 * (n + 2) ^ 6 := by ring
      -- Tighter bound: Wtot ≤ 5*(n+2), Mblk ≤ 4*10^6*(n+2)^4 -> 4 * 275*10^6 > 10^8, so use
      -- hMblk_le with 2^(w₂*b) ≤ 1024*(m+1) and 1024 * 2048 < 3*10^6, wait: we can bound
      -- w₂*b directly: w₂*b ≤ w₁ + 9 ≤ m + 10 ≤ 6*(n+2)!!
      have hK_tight : w₂ * b ≤ 6 * (n + 2) := by
        have hw1_t : 2 ^ (w₂ - 1) ≤ w₁ := by
          have hsub : w₂ - 1 = Nat.log2 w₁ := by dsimp only [w₂, bitWidth]; omega
          rw [hsub]; exact two_pow_log2_le (bitWidth_pos m)
        have hsq := sq_le_two_pow_pred_add_nine w₂
        have hmul_b : w₂ * b ≤ w₂ * w₂ := Nat.mul_le_mul_left w₂ hb_le
        omega
      have hMblk_tight : Mblk ≤ 16000 * (n + 2) ^ 4 := by
        dsimp only [Mblk]
        have ha : w₂ * b * (1 + w₁ * (1 + m * 1) + 1) ≤ (6 * (n + 2)) * (2 * (n + 2) ^ 2) :=
          Nat.mul_le_mul hK_tight hM2_le
        have hb' : 1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1) ≤ 13 * (n + 2) ^ 3 := by
          have hpos3 : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
          have : (6 * (n + 2)) * (2 * (n + 2) ^ 2) = 12 * (n + 2) ^ 3 := by ring
          omega
        have hc : 2 ^ (w₂ * b) * (1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1)) ≤
            (1024 * (n + 2)) * (13 * (n + 2) ^ 3) :=
          Nat.mul_le_mul (by omega) hb'
        have hpos4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
        have : (1024 * (n + 2)) * (13 * (n + 2) ^ 3) = 13312 * (n + 2) ^ 4 := by ring
        omega
      have h1' : 2 * Mblk + 1 ≤ 33000 * (n + 2) ^ 4 := by
        have hpos4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
        omega
      have h2' : (Wtot + 1) * (2 * Mblk + 1) ≤ (6 * (n + 2)) * (33000 * (n + 2) ^ 4) :=
        Nat.mul_le_mul hW1 h1'
      have h3' : 1 + (Wtot + 1) * (2 * Mblk + 1) ≤ 200000 * (n + 2) ^ 5 := by
        have hpos5 : 1 ≤ (n + 2) ^ 5 := Nat.pow_pos (by omega)
        have : (6 * (n + 2)) * (33000 * (n + 2) ^ 4) = 198000 * (n + 2) ^ 5 := by ring
        omega
      have h4' : Wtot * (1 + (Wtot + 1) * (2 * Mblk + 1)) ≤
          (5 * (n + 2)) * (200000 * (n + 2) ^ 5) :=
        Nat.mul_le_mul hWtot_le h3'
      have hpos4 : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
      have hpos6 : (n + 2) ^ 4 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have h5' : (5 * (n + 2)) * (200000 * (n + 2) ^ 5) = 1000000 * (n + 2) ^ 6 := by ring
      omega
    exact Nat.le_trans hspec.2.1 hfinal
  · intro n j x
    dsimp only [mkCirc]
    let m := Nat.sqrt n
    let w₁ := bitWidth m
    let w₂ := bitWidth w₁
    let b := bitWidth w₂
    have hb : 0 < b := bitWidth_pos w₂
    let M0 : Fin m → Fin m → AC0OracleCircuit countFamily n := fun r c =>
      .var ⟨r.val * m + c.val, by
        have hsq : m * m ≤ n := Nat.sqrt_le n
        have h1 : r.val * m + c.val < (r.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m r.isLt
        omega⟩
    let M1 := columnCountPass M0
    let M2 := columnCountPass M1
    have hM1 := columnCountPass_spec (Nat.le_refl 1) M0 (fun _ _ => Nat.le_refl 0)
      (fun _ _ => Nat.le_refl 1)
    have hM2 := columnCountPass_spec (by omega : 1 ≤ 1 + m * 1) M1 hM1.1 hM1.2.1
    let L₂ := m + w₁ + w₂
    let Q := L₂ / b + 1
    let Wtot := (Q + 1) * b
    let blk (q : Fin Q) : Fin w₂ → Fin b → AC0OracleCircuit countFamily n := fun r t =>
      if h : q.val * b + t.val < L₂ then M2 r ⟨q.val * b + t.val, h⟩ else .const false
    have hblk_d : ∀ q r t, (blk q r t).depth ≤ 2 := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.1 r _; exact Nat.zero_le 2
    have hblk_s : ∀ q r t, (blk q r t).size ≤ 1 + w₁ * (1 + m * 1) := fun q r t => by
      dsimp only [blk]; split_ifs; exact hM2.2.1 r _; dsimp only [AC0OracleCircuit.size]; omega
    have hL2_le : L₂ ≤ Q * b := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod L₂ b
      have hmod := Nat.mod_lt L₂ hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (L₂ / b) b]
      omega
    have hj_lt : j.val < Wtot + 1 := by
      have hj := j.isLt
      dsimp only [iterAddFamily] at hj
      have hQ : Q * b ≤ (Q + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ Q)
      change j.val < (Q + 1) * b + 1
      have hle_mw : m + w₁ ≤ L₂ := by dsimp only [L₂]; omega
      have hjmw : j.val < m + w₁ := hj
      omega
    let lowList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : p.val / b < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b, hq⟩) (p.val % b)
        else .const false
    let highList : List (AC0OracleCircuit countFamily n) :=
      (List.finRange Wtot).map fun p =>
        if hq : 0 < p.val / b ∧ p.val / b - 1 < Q then
          blockSumBitCircuit hb (blk ⟨p.val / b - 1, hq.2⟩) (b + p.val % b)
        else .const false
    have hspec := add2SubcircuitBit_spec lowList highList
      (w := Wtot) (D := 4)
      (M := 1 + 2 ^ (w₂ * b) * (1 + w₂ * b * (1 + w₁ * (1 + m * 1) + 1))) (by omega)
      (by simp [lowList]) (by simp [highList])
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).1
        · exact Nat.zero_le 4)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        split_ifs
        · exact (blockSumBitCircuit_spec hb (blk _) (hblk_d _) (hblk_s _) _).2.1
        · dsimp only [AC0OracleCircuit.size]; omega)
      ⟨j.val, hj_lt⟩
    rw [hspec.2.2 x]
    let T (q : Fin Q) : Nat := ∑ r : Fin w₂, bitsToNat fun t : Fin b => (blk q r t).eval x
    have hT_lt : ∀ q : Fin Q, T q < 2 ^ (2 * b) := fun q => by
      dsimp only [T]
      have h1 : (∑ r : Fin w₂, bitsToNat fun t : Fin b => (blk q r t).eval x) ≤ w₂ * 2 ^ b := by
        calc (∑ r : Fin w₂, bitsToNat fun t : Fin b => (blk q r t).eval x)
            ≤ ∑ _r : Fin w₂, 2 ^ b := Finset.sum_le_sum fun r _ => Nat.le_of_lt (bitsToNat_lt _)
          _ = w₂ * 2 ^ b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hw2_lt : w₂ < 2 ^ b := lt_two_pow_bitWidth w₂
      have hpow_pos : 0 < 2 ^ b := Nat.pow_pos (by omega)
      calc (∑ r : Fin w₂, bitsToNat fun t : Fin b => (blk q r t).eval x)
          ≤ w₂ * 2 ^ b := h1
        _ < 2 ^ b * 2 ^ b := Nat.mul_lt_mul_of_pos_right hw2_lt hpow_pos
        _ = 2 ^ (2 * b) := by rw [← Nat.pow_add, Nat.two_mul]
    have hlow_sum :
        bitsToNat (fun i : Fin Wtot => (lowList[i.val]'(by simp [lowList])).eval x) =
          ∑ q : Fin Q, (T q % 2 ^ b) * 2 ^ (q.val * b) := by
      rw [bitsToNat_block_decomp hb, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast : ∀ (t : Fin b) (ht : Q * b + t.val < lowList.length),
          (lowList[Q * b + t.val]'ht).eval x = false := by
        intro t ht
        have hdiv : (Q * b + t.val) / b = Q := by
          rw [Nat.mul_comm Q b, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
        simp [lowList, hdiv]
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, Nat.zero_mul,
        Nat.add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hinner : ∀ (t : Fin b) (ht : q.val * b + t.val < lowList.length),
          (lowList[q.val * b + t.val]'ht).eval x = (T q % 2 ^ b).testBit t.val := by
        intro t ht
        have hdiv : (q.val * b + t.val) / b = q.val := by
          rw [Nat.mul_comm q.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
        have hmod : (q.val * b + t.val) % b = t.val := by
          rw [Nat.mul_comm q.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        have hev : (lowList[q.val * b + t.val]'ht).eval x = (T q).testBit t.val := by
          simp only [lowList, List.getElem_map, List.getElem_finRange, Fin.val_cast, hdiv, hmod,
            q.isLt, ↓reduceDIte]
          exact (blockSumBitCircuit_spec hb (blk q) (hblk_d q) (hblk_s q) t.val).2.2 x
        rw [hev, Nat.testBit_mod_two_pow]
        simp [t.isLt]
      simp only [hinner]
      exact bitsToNat_testBit (Nat.mod_lt _ (Nat.pow_pos (by omega)))
    have hhigh_sum :
        bitsToNat (fun i : Fin Wtot => (highList[i.val]'(by simp [highList])).eval x) =
          ∑ q : Fin Q, (T q / 2 ^ b) * 2 ^ ((q.val + 1) * b) := by
      rw [bitsToNat_block_decomp hb, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      have hfirst : ∀ (t : Fin b) (ht : 0 * b + t.val < highList.length),
          (highList[0 * b + t.val]'ht).eval x = false := by
        intro t ht
        have hnot : ¬ (0 < b ∧ b ≤ t.val) := by have := t.isLt; omega
        simp [highList, hnot]
      simp only [hfirst, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      rw [Nat.zero_mul, Nat.zero_add]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hinner : ∀ (t : Fin b) (ht : (q.val + 1) * b + t.val < highList.length),
          (highList[(q.val + 1) * b + t.val]'ht).eval x = (T q / 2 ^ b).testBit t.val := by
        intro t ht
        have hdiv : ((q.val + 1) * b + t.val) / b = q.val + 1 := by
          rw [Nat.mul_comm (q.val + 1) b, Nat.mul_add_div hb, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
        have hmod : ((q.val + 1) * b + t.val) % b = t.val := by
          rw [Nat.mul_comm (q.val + 1) b, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        have hev : (highList[(q.val + 1) * b + t.val]'ht).eval x = (T q).testBit (b + t.val) := by
          have hcond1 : 0 < q.val + 1 := Nat.succ_pos _
          have hcond2 : q.val + 1 - 1 < Q := by omega
          simp only [highList, List.getElem_map, List.getElem_finRange, Fin.val_cast, hdiv, hmod,
            hcond1, hcond2, and_self, ↓reduceDIte]
          have hqeq : (⟨q.val + 1 - 1, hcond2⟩ : Fin Q) = q :=
            Fin.ext (Nat.add_sub_cancel q.val 1)
          rw [hqeq]
          exact (blockSumBitCircuit_spec hb (blk q) (hblk_d q) (hblk_s q) (b + t.val)).2.2 x
        rw [hev, Nat.testBit_div_two_pow, Nat.add_comm]
      simp only [hinner]
      have hdiv_lt : T q / 2 ^ b < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add, ← Nat.two_mul]
        exact hT_lt q
      exact bitsToNat_testBit hdiv_lt
    have hsum_total :
        bitsToNat (fun i : Fin Wtot => (lowList[i.val]'(by simp [lowList])).eval x) +
        bitsToNat (fun i : Fin Wtot => (highList[i.val]'(by simp [highList])).eval x) =
        iterAddSum n x := by
      rw [hlow_sum, hhigh_sum, ← Finset.sum_add_distrib]
      have hcombine :
          (∑ q : Fin Q,
            ((T q % 2 ^ b) * 2 ^ (q.val * b) + (T q / 2 ^ b) * 2 ^ ((q.val + 1) * b))) =
          ∑ q : Fin Q, T q * 2 ^ (q.val * b) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hpow : 2 ^ ((q.val + 1) * b) = 2 ^ b * 2 ^ (q.val * b) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.mul_assoc, ← Nat.add_mul]
        congr 1
        have hdm := Nat.div_add_mod (T q) (2 ^ b)
        rw [Nat.mul_comm (2 ^ b)] at hdm
        omega
      rw [hcombine]
      have hT_expand :
          (∑ q : Fin Q, T q * 2 ^ (q.val * b)) =
          ∑ r : Fin w₂, bitsToNat fun c : Fin L₂ => (M2 r c).eval x := by
        calc (∑ q : Fin Q, T q * 2 ^ (q.val * b))
            = ∑ q : Fin Q, ∑ r : Fin w₂,
                (bitsToNat fun t : Fin b => (blk q r t).eval x) * 2 ^ (q.val * b) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
          _ = ∑ r : Fin w₂, ∑ q : Fin Q,
                (bitsToNat fun t : Fin b => (blk q r t).eval x) * 2 ^ (q.val * b) :=
              Finset.sum_comm
          _ = ∑ r : Fin w₂, bitsToNat fun c : Fin L₂ => (M2 r c).eval x := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hpad :
                  (∑ q : Fin Q,
                    (bitsToNat fun t : Fin b => (blk q r t).eval x) * 2 ^ (q.val * b)) =
                  ∑ q : Fin Q, ∑ t : Fin b,
                    if h : q.val * b + t.val < L₂ then
                      if (M2 r ⟨q.val * b + t.val, h⟩).eval x then 2 ^ (q.val * b + t.val) else 0
                    else 0 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                unfold bitsToNat
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                dsimp only [blk]
                by_cases h1 : q.val * b + t.val < L₂
                · simp only [h1, ↓reduceDIte]
                  split_ifs
                  · rw [Nat.pow_add, Nat.mul_comm]
                  · simp
                · simp [h1]
              rw [hpad, ← Finset.sum_product', Finset.univ_product_univ]
              have hfilt :
                  (∑ qt : Fin Q × Fin b,
                    if h : qt.1.val * b + qt.2.val < L₂ then
                      if (M2 r ⟨qt.1.val * b + qt.2.val, h⟩).eval x then
                        2 ^ (qt.1.val * b + qt.2.val) else 0
                    else 0) =
                  ∑ qt ∈ Finset.univ.filter (fun qt : Fin Q × Fin b =>
                      qt.1.val * b + qt.2.val < L₂),
                    if h : qt.1.val * b + qt.2.val < L₂ then
                      if (M2 r ⟨qt.1.val * b + qt.2.val, h⟩).eval x then
                        2 ^ (qt.1.val * b + qt.2.val) else 0
                    else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun qt _ => ?_
                by_cases h : qt.1.val * b + qt.2.val < L₂ <;> simp [h]
              rw [hfilt]
              unfold bitsToNat
              refine Finset.sum_bij
                (fun qt hqt => (⟨qt.1.val * b + qt.2.val, (Finset.mem_filter.mp hqt).2⟩ : Fin L₂))
                (fun _ _ => Finset.mem_univ _)
                ?_ ?_ (fun qt hqt => by
                  have hlt := (Finset.mem_filter.mp hqt).2
                  simp [hlt])
              · rintro ⟨q₁, t₁⟩ _ ⟨q₂, t₂⟩ _ heq
                have hval : q₁.val * b + t₁.val = q₂.val * b + t₂.val := congrArg Fin.val heq
                have hq : q₁.val = q₂.val := by
                  have h1 : (q₁.val * b + t₁.val) / b = q₁.val := by
                    rw [Nat.mul_comm q₁.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t₁.isLt,
                      Nat.add_zero]
                  have h2 : (q₂.val * b + t₂.val) / b = q₂.val := by
                    rw [Nat.mul_comm q₂.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt t₂.isLt,
                      Nat.add_zero]
                  rw [hval] at h1; omega
                have ht : t₁.val = t₂.val := by
                  have h1 : (q₁.val * b + t₁.val) % b = t₁.val := by
                    rw [Nat.mul_comm q₁.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt]
                  have h2 : (q₂.val * b + t₂.val) % b = t₂.val := by
                    rw [Nat.mul_comm q₂.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt t₂.isLt]
                  rw [hval] at h1; omega
                exact Prod.ext (Fin.ext hq) (Fin.ext ht)
              · intro c _
                have hc_lt : c.val < Q * b := Nat.lt_of_lt_of_le c.isLt hL2_le
                have hq_lt : c.val / b < Q :=
                  Nat.div_lt_of_lt_mul (Nat.mul_comm Q b ▸ hc_lt)
                have hrec : c.val / b * b + c.val % b = c.val := by
                  have := Nat.div_add_mod c.val b; rw [Nat.mul_comm]; omega
                refine ⟨(⟨c.val / b, hq_lt⟩, ⟨c.val % b, Nat.mod_lt _ hb⟩),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext hrec⟩
      rw [hT_expand, hM2.2.2 x, hM1.2.2 x]
      unfold iterAddSum iterAddRow
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold bitsToNat
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [M0, m]
    rw [hsum_total]
    rfl

/-! ## Section 4: `MULT ≤_{AC⁰} ITER_ADD`, CSV84 Bit-Packing `COUNT ≤_{AC⁰} MULT`, and Equivalence Web -/

/-- **Chandra–Stockmeyer–Vishkin (1984, §4): `MULT ≤_{AC⁰} ITER_ADD`.**
Multiplying two `m = n / 2`-bit integers reduces to summing `2 * m` shifted `(2 * m)`-bit partial
products `a_{c - r} ∧ b_r` via a single `ITER_ADD` oracle gate of arity `(2 * m)²` (depth `≤ 2`,
size `O(n²)`). -/
theorem csv84_mult_reduces_to_iterAdd : AC0Reduces multFamily iterAddFamily := by
  let mkCirc : (n : Nat) → Fin (multFamily.outLen n) → AC0OracleCircuit iterAddFamily n :=
    fun n j =>
      let m := n / 2
      let M := 2 * m
      let wires : List (AC0OracleCircuit iterAddFamily n) :=
        (List.finRange (M * M)).map fun idx =>
          let r := idx.val / M
          let c := idx.val % M
          if h : r < m ∧ r ≤ c ∧ c < r + m then
            .bigAnd [.var ⟨c - r, by omega⟩, .var ⟨m + r, by omega⟩]
          else
            .const false
      .oracle j.val wires
  refine ⟨2, 16, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n j
    dsimp only [mkCirc]
    let m := n / 2
    let M := 2 * m
    let wires : List (AC0OracleCircuit iterAddFamily n) :=
      (List.finRange (M * M)).map fun idx =>
        let r := idx.val / M
        let c := idx.val % M
        if h : r < m ∧ r ≤ c ∧ c < r + m then
          .bigAnd [.var ⟨c - r, by omega⟩, .var ⟨m + r, by omega⟩]
        else .const false
    change (AC0OracleCircuit.oracle j.val wires).depth ≤ 2
    dsimp only [AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth wires ≤ 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc
      dsimp only
      split_ifs
      · dsimp only [AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]; omega
      · exact Nat.zero_le 1
    omega
  · intro n j
    dsimp only [mkCirc]
    let m := n / 2
    let M := 2 * m
    let wires : List (AC0OracleCircuit iterAddFamily n) :=
      (List.finRange (M * M)).map fun idx =>
        let r := idx.val / M
        let c := idx.val % M
        if h : r < m ∧ r ≤ c ∧ c < r + m then
          .bigAnd [.var ⟨c - r, by omega⟩, .var ⟨m + r, by omega⟩]
        else .const false
    change (AC0OracleCircuit.oracle j.val wires).size ≤ 16 * (n + 2) ^ 2
    dsimp only [AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le 3 wires (by
        intro c hc
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc
        dsimp only
        split_ifs
        · dsimp only [AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]; omega
        · dsimp only [AC0OracleCircuit.size]; omega)
    have hlen : wires.length = M * M := by simp [wires]
    rw [hlen] at hsum
    have hM : M ≤ n := by dsimp only [M, m]; omega
    have hsq : M * M ≤ n * n := Nat.mul_le_mul hM hM
    have hq : 1 + M * M * 3 ≤ 16 * (n + 2) ^ 2 := by nlinarith
    omega
  · intro n j x
    dsimp only [mkCirc]
    let m := n / 2
    let M := 2 * m
    let wires : List (AC0OracleCircuit iterAddFamily n) :=
      (List.finRange (M * M)).map fun idx =>
        let r := idx.val / M
        let c := idx.val % M
        if h : r < m ∧ r ≤ c ∧ c < r + m then
          .bigAnd [.var ⟨c - r, by omega⟩, .var ⟨m + r, by omega⟩]
        else .const false
    change (AC0OracleCircuit.oracle j.val wires).eval x = multFamily.eval n x j
    rw [AC0OracleCircuit.eval_oracle]
    let y : Fin (M * M) → Bool := fun idx =>
      let r := idx.val / M
      let c := idx.val % M
      if h : r < m ∧ r ≤ c ∧ c < r + m then
        x ⟨c - r, by omega⟩ && x ⟨m + r, by omega⟩
      else false
    have hcongr :
        iterAddFamily.bit wires.length j.val (fun i => (wires[i.val]).eval x) =
        iterAddFamily.bit (M * M) j.val y := by
      apply BoolFnFamily.bit_congr iterAddFamily (by simp [wires]) j.val
      intro i h1 h2
      simp only [wires, y, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      split_ifs <;> simp
    rw [hcongr]
    have hsqrt : Nat.sqrt (M * M) = M := Nat.sqrt_eq M
    have hj_lt : j.val < iterAddFamily.outLen (M * M) := by
      dsimp only [iterAddFamily]
      rw [hsqrt]
      have hj := j.isLt
      dsimp only [multFamily] at hj
      omega
    rw [bit_of_lt iterAddFamily hj_lt]
    dsimp only [iterAddFamily, multFamily]
    congr 1
    -- Prove `iterAddSum (M * M) y = bitsToNat a * bitsToNat b`.
    let a : Fin m → Bool := fun i => x ⟨i.val, by omega⟩
    let b : Fin m → Bool := fun i => x ⟨m + i.val, by omega⟩
    have hsum_eq : iterAddSum (M * M) y = bitsToNat a * bitsToNat b := by
      unfold iterAddSum
      let e : Fin (Nat.sqrt (M * M)) ≃ Fin M := finCongr hsqrt
      have hrow_val : ∀ r : Fin M,
          iterAddRow (M * M) y (e.symm r) =
            if hr : r.val < m then
              if b ⟨r.val, hr⟩ then bitsToNat a * 2 ^ r.val else 0
            else 0 := fun r => by
        unfold iterAddRow
        have hMpos : 0 < M ∨ m = 0 := by omega
        rcases hMpos with hMp | hm0
        · let ec : Fin (Nat.sqrt (M * M)) ≃ Fin M := finCongr hsqrt
          unfold bitsToNat
          have hec_sum :
              (∑ c : Fin (Nat.sqrt (M * M)),
                if y ⟨(e.symm r).val * Nat.sqrt (M * M) + c.val, by
                    have h1 := (e.symm r).isLt; have h2 := c.isLt
                    have h3 : (e.symm r).val * Nat.sqrt (M * M) + c.val <
                        ((e.symm r).val + 1) * Nat.sqrt (M * M) := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    have h4 : ((e.symm r).val + 1) * Nat.sqrt (M * M) ≤
                        Nat.sqrt (M * M) * Nat.sqrt (M * M) := Nat.mul_le_mul_right _ h1
                    have h5 := Nat.sqrt_le (M * M)
                    omega⟩ = true then 2 ^ c.val else 0) =
              ∑ c : Fin M,
                if y ⟨(e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val, by
                    have h1 := (e.symm r).isLt; have h2 := (ec.symm c).isLt
                    have h3 : (e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val <
                        ((e.symm r).val + 1) * Nat.sqrt (M * M) := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    have h4 : ((e.symm r).val + 1) * Nat.sqrt (M * M) ≤
                        Nat.sqrt (M * M) * Nat.sqrt (M * M) := Nat.mul_le_mul_right _ h1
                    have h5 := Nat.sqrt_le (M * M)
                    omega⟩ = true then 2 ^ (ec.symm c).val else 0 := by
            symm
            exact Finset.sum_equiv ec.symm (s := Finset.univ) (t := Finset.univ) (by simp)
              (fun _ _ => rfl)
          rw [hec_sum]
          have hterm : ∀ c : Fin M,
              (if y ⟨(e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val, by
                  have h1 := (e.symm r).isLt; have h2 := (ec.symm c).isLt
                  have h3 : (e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val <
                      ((e.symm r).val + 1) * Nat.sqrt (M * M) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  have h4 : ((e.symm r).val + 1) * Nat.sqrt (M * M) ≤
                      Nat.sqrt (M * M) * Nat.sqrt (M * M) := Nat.mul_le_mul_right _ h1
                  have h5 := Nat.sqrt_le (M * M)
                  omega⟩ = true then 2 ^ (ec.symm c).val else 0) =
              if hr : r.val < m then
                if hc : r.val ≤ c.val ∧ c.val < r.val + m then
                  if a ⟨c.val - r.val, by omega⟩ && b ⟨r.val, hr⟩ then 2 ^ c.val else 0
                else 0
              else 0 := fun c => by
            have heval_r : (e.symm r).val = r.val := by simp [e]
            have heval_c : (ec.symm c).val = c.val := by simp [ec]
            have hidx : (e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val = r.val * M + c.val := by
              rw [heval_r, heval_c, hsqrt]
            have hdiv : (r.val * M + c.val) / M = r.val := by
              rw [Nat.mul_comm r.val M, Nat.mul_add_div hMp, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
            have hmod : (r.val * M + c.val) % M = c.val := by
              rw [Nat.mul_comm r.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
            have hy_eq :
                y ⟨(e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val, by
                  have h1 := (e.symm r).isLt; have h2 := (ec.symm c).isLt
                  have h3 : (e.symm r).val * Nat.sqrt (M * M) + (ec.symm c).val <
                      ((e.symm r).val + 1) * Nat.sqrt (M * M) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  have h4 : ((e.symm r).val + 1) * Nat.sqrt (M * M) ≤
                      Nat.sqrt (M * M) * Nat.sqrt (M * M) := Nat.mul_le_mul_right _ h1
                  have h5 := Nat.sqrt_le (M * M)
                  omega⟩ =
                if hr : r.val < m then
                  if hc : r.val ≤ c.val ∧ c.val < r.val + m then
                    a ⟨c.val - r.val, by omega⟩ && b ⟨r.val, hr⟩
                  else false
                else false := by
              dsimp only [y]
              simp only [hidx, hdiv, hmod]
              by_cases hr : r.val < m <;> by_cases hc : r.val ≤ c.val ∧ c.val < r.val + m <;>
                simp [hr, hc, a, b]
            rw [hy_eq, heval_c]
            by_cases hr : r.val < m
            · by_cases hc : r.val ≤ c.val ∧ c.val < r.val + m
              · simp only [hr, hc.1, hc.2, and_self, ↓reduceDIte]
              · simp only [hr, hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            · simp only [hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          simp_rw [hterm]
          by_cases hr : r.val < m
          · simp only [hr, ↓reduceDIte]
            cases hbr : b ⟨r.val, hr⟩
            · simp
            · simp only [Bool.and_true, ↓reduceIte]
              have hfilt :
                  (∑ c : Fin M,
                    if hc : r.val ≤ c.val ∧ c.val < r.val + m then
                      if a ⟨c.val - r.val, by omega⟩ = true then 2 ^ c.val else 0
                    else 0) =
                  ∑ c ∈ Finset.univ.filter (fun c : Fin M => r.val ≤ c.val ∧ c.val < r.val + m),
                    if hc : r.val ≤ c.val ∧ c.val < r.val + m then
                      if a ⟨c.val - r.val, by omega⟩ = true then 2 ^ c.val else 0
                    else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun c _ => ?_
                by_cases h : r.val ≤ c.val ∧ c.val < r.val + m
                · simp only [h.1, h.2, and_self, ↓reduceIte, ↓reduceDIte]
                · simp only [h, ↓reduceIte, ↓reduceDIte]
              rw [hfilt, Finset.sum_mul]
              symm
              refine Finset.sum_bij
                (fun i _ => (⟨r.val + i.val, by omega⟩ : Fin M))
                (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
                (fun i₁ _ i₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))
                (fun c hc => by
                  have hcond := (Finset.mem_filter.mp hc).2
                  exact ⟨⟨c.val - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
                (fun i _ => by
                  have hcond1 : r.val ≤ r.val + i.val := by omega
                  have hcond2 : r.val + i.val < r.val + m := by omega
                  dsimp only
                  simp only [hcond1, hcond2, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
                  by_cases hai : a i = true
                  · simp [hai, Nat.pow_add, Nat.mul_comm]
                  · simp [hai])
          · simp [hr]
        · exfalso; have := r.isLt; omega
      have hsum_e :
          (∑ x : Fin (Nat.sqrt (M * M)), iterAddRow (M * M) y x) =
          ∑ r : Fin M, iterAddRow (M * M) y (e.symm r) := by
        symm
        exact Finset.sum_equiv e.symm (s := Finset.univ) (t := Finset.univ) (by simp)
          (fun _ _ => rfl)
      rw [hsum_e]
      have hsum1 : (∑ r : Fin M, iterAddRow (M * M) y (e.symm r)) =
          ∑ r : Fin M,
            if hr : r.val < m then
              if b ⟨r.val, hr⟩ then bitsToNat a * 2 ^ r.val else 0
            else 0 := Finset.sum_congr rfl fun r _ => hrow_val r
      rw [hsum1]
      have hfilt_r :
          (∑ r : Fin M,
            if hr : r.val < m then
              if b ⟨r.val, hr⟩ then bitsToNat a * 2 ^ r.val else 0
            else 0) =
          ∑ r : Fin m, if b r then bitsToNat a * 2 ^ r.val else 0 := by
        have hf :
            (∑ r : Fin M,
              if hr : r.val < m then
                if b ⟨r.val, hr⟩ then bitsToNat a * 2 ^ r.val else 0
              else 0) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin M => r.val < m),
              if hr : r.val < m then
                if b ⟨r.val, hr⟩ then bitsToNat a * 2 ^ r.val else 0
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h : r.val < m <;> simp [h]
        rw [hf]
        symm
        refine Finset.sum_bij
          (fun r _ => (⟨r.val, by omega⟩ : Fin M))
          (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
          (fun r₁ _ r₂ _ heq => Fin.ext (congrArg (fun z : Fin M => z.val) heq))
          (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun r _ => by simp [r.isLt])
      rw [hfilt_r]
      unfold bitsToNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    exact hsum_eq

private theorem block_sum_lt_pow {w : Nat} : ∀ (k : Nat) (c : Fin k → Nat),
    (∀ s, c s < 2 ^ w) → (∑ s : Fin k, c s * 2 ^ (s.val * w)) < 2 ^ (k * w)
  | 0, _, _ => by simp
  | k + 1, c, hc => by
      rw [Fin.sum_univ_castSucc]
      have ih := block_sum_lt_pow k (fun s => c s.castSucc) (fun s => hc s.castSucc)
      have hlast : c (Fin.last k) ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hc (Fin.last k))
      have hpow_pos : 1 ≤ 2 ^ w := Nat.pow_pos (by omega)
      have hmul : c (Fin.last k) * 2 ^ (k * w) ≤ (2 ^ w - 1) * 2 ^ (k * w) :=
        Nat.mul_le_mul_right _ hlast
      have hstep : 2 ^ (k * w) + (2 ^ w - 1) * 2 ^ (k * w) = 2 ^ ((k + 1) * w) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (k * w)) (2 ^ w)]
        have h1 : 1 * 2 ^ (k * w) + (2 ^ w - 1) * 2 ^ (k * w) =
            (1 + (2 ^ w - 1)) * 2 ^ (k * w) := (Nat.add_mul 1 (2 ^ w - 1) (2 ^ (k * w))).symm
        rw [Nat.one_mul] at h1
        rw [h1, Nat.add_sub_of_le hpow_pos]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

/-- Core bit-packing identity of Chandra–Stockmeyer–Vishkin (1984, §4):
multiplying the spaced vector `A = ∑_{i < n} x_i · 2^{i w}` by the spaced all-ones mask
`B = ∑_{j < n} 2^{j w}` (with `n < 2 ^ w`) yields `hammingWeight x` verbatim in block `n - 1`
(bits `(n - 1) * w + b` for `b < w`), with zero carry contamination from lower or higher blocks. -/
theorem csv84_bitpacking_extract {n w : Nat} (hn : 1 ≤ n) (hw : n < 2 ^ w)
    (x : Fin n → Bool) (b : Fin w) :
    ((∑ i : Fin n, if x i then 2 ^ (i.val * w) else 0) *
      (∑ j : Fin n, 2 ^ (j.val * w))).testBit ((n - 1) * w + b.val) =
      (hammingWeight x).testBit b.val := by
  let a (i : Fin n) : Nat := if x i then 1 else 0
  have hprod :
      (∑ i : Fin n, if x i then 2 ^ (i.val * w) else 0) * (∑ j : Fin n, 2 ^ (j.val * w)) =
      ∑ ij : Fin n × Fin n, a ij.1 * 2 ^ ((ij.1.val + ij.2.val) * w) := by
    rw [Finset.sum_mul, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a]
    split_ifs
    · rw [Nat.one_mul, ← Nat.pow_add, ← Nat.add_mul]
    · simp
  let lowSet := Finset.univ.filter fun ij : Fin n × Fin n => ij.1.val + ij.2.val < n - 1
  let midSet := Finset.univ.filter fun ij : Fin n × Fin n => ij.1.val + ij.2.val = n - 1
  let hiSet := Finset.univ.filter fun ij : Fin n × Fin n => n ≤ ij.1.val + ij.2.val
  let f (ij : Fin n × Fin n) : Nat := a ij.1 * 2 ^ ((ij.1.val + ij.2.val) * w)
  have hpart :
      (∑ ij : Fin n × Fin n, f ij) =
      (∑ ij ∈ lowSet, f ij) + (∑ ij ∈ midSet, f ij) + (∑ ij ∈ hiSet, f ij) := by
    have h1 : (∑ ij : Fin n × Fin n, f ij) =
        (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val ≤ n - 1), f ij) +
        (∑ ij ∈ hiSet, f ij) := by
      have hcompl : hiSet =
          Finset.univ.filter (fun ij : Fin n × Fin n => ¬ (ij.1.val + ij.2.val ≤ n - 1)) := by
        ext ij; simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcompl, Finset.sum_filter_add_sum_filter_not]
    have h2 :
        (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val ≤ n - 1), f ij) =
        (∑ ij ∈ lowSet, f ij) + (∑ ij ∈ midSet, f ij) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      split_ifs <;> omega
    rw [h1, h2]
  -- 1. Lower blocks sum to strictly less than 2^((n-1)*w).
  have hlow_lt : (∑ ij ∈ lowSet, f ij) < 2 ^ ((n - 1) * w) := by
    let c (s : Fin (n - 1)) : Nat :=
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val), a ij.1
    have hc_lt : ∀ s : Fin (n - 1), c s < 2 ^ w := fun s => by
      dsimp only [c]
      have hcard :
          (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val),
            a ij.1) ≤ n := by
        calc (∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val),
              a ij.1)
            ≤ ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val),
                1 := Finset.sum_le_sum fun ij _ => by dsimp only [a]; split_ifs <;> omega
          _ = (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val)).card := by
                simp
          _ ≤ (Finset.univ : Finset (Fin n)).card := by
                refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
                intro p hp q hq hfsteq
                have hp' := (Finset.mem_filter.mp hp).2
                have hq' := (Finset.mem_filter.mp hq).2
                exact Prod.ext hfsteq (Fin.ext (by have := congrArg Fin.val hfsteq; omega))
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hlow_eq : (∑ ij ∈ lowSet, f ij) = ∑ s : Fin (n - 1), c s * 2 ^ (s.val * w) := by
      have hfib : (∑ ij ∈ lowSet, f ij) =
          ∑ s : Fin (n - 1),
            ∑ ij ∈ lowSet.filter (fun ij => ij.1.val + ij.2.val = s.val), f ij := by
        dsimp only [lowSet]
        rw [Finset.sum_filter]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => ?_
        by_cases hlt : ij.1.val + ij.2.val < n - 1
        · simp only [hlt, ↓reduceIte]
          have hmem : (⟨ij.1.val + ij.2.val, hlt⟩ : Fin (n - 1)) ∈ Finset.univ :=
            Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨ij.1.val + ij.2.val, hlt⟩]
          · simp
          · intro s _ hne
            have hv : ¬ ij.1.val + ij.2.val = s.val := fun h => hne (Fin.ext h.symm)
            simp [hv]
          · intro h; exact absurd hmem h
        · simp only [hlt, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro s _
          have hv : ¬ ij.1.val + ij.2.val = s.val := by omega
          simp
      rw [hfib]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      have hflt : lowSet.filter (fun ij => ij.1.val + ij.2.val = s.val) =
          Finset.univ.filter (fun ij : Fin n × Fin n => ij.1.val + ij.2.val = s.val) := by
        ext ij; simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [hflt]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have heq := (Finset.mem_filter.mp hij).2
      dsimp only [f]
      rw [heq]
    rw [hlow_eq]
    exact block_sum_lt_pow (n - 1) c hc_lt
  -- 2. Middle block equals hammingWeight x * 2^((n-1)*w).
  have hmid_eq : (∑ ij ∈ midSet, f ij) = hammingWeight x * 2 ^ ((n - 1) * w) := by
    rw [hammingWeight_eq_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij
      (fun i _ => (i, (⟨n - 1 - i.val, by omega⟩ : Fin n)))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun i₁ _ i₂ _ heq => congrArg Prod.fst heq)
      (fun ij hij => by
        have heq := (Finset.mem_filter.mp hij).2
        exact ⟨ij.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩)
      (fun i _ => by
        dsimp only [f, a]
        have hsum : i.val + (n - 1 - i.val) = n - 1 := by omega
        rw [hsum])
  -- 3. Upper blocks are divisible by 2^(n * w).
  have hhi_dvd : ∃ H : Nat, (∑ ij ∈ hiSet, f ij) = H * 2 ^ (n * w) := by
    refine ⟨∑ ij ∈ hiSet, a ij.1 * 2 ^ ((ij.1.val + ij.2.val - n) * w), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hge := (Finset.mem_filter.mp hij).2
    dsimp only [f]
    rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel hge]
  obtain ⟨H, hH⟩ := hhi_dvd
  rw [hprod, hpart, hmid_eq, hH]
  let L := ∑ ij ∈ lowSet, f ij
  have hpow_hi : 2 ^ (n * w) = 2 ^ w * 2 ^ ((n - 1) * w) := by
    rw [← Nat.pow_add]
    congr 1
    calc n * w = (1 + (n - 1)) * w := by rw [Nat.add_comm, Nat.sub_add_cancel hn]
      _ = 1 * w + (n - 1) * w := Nat.add_mul 1 (n - 1) w
      _ = w + (n - 1) * w := by rw [Nat.one_mul]
  have hpow_split : 2 ^ ((n - 1) * w + b.val) = 2 ^ ((n - 1) * w) * 2 ^ b.val := Nat.pow_add _ _ _
  have hdiv1 : (L + hammingWeight x * 2 ^ ((n - 1) * w) + H * 2 ^ (n * w)) / 2 ^ ((n - 1) * w) =
      hammingWeight x + H * 2 ^ w := by
    rw [hpow_hi, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  have hdiv2 :
      (L + hammingWeight x * 2 ^ ((n - 1) * w) + H * 2 ^ (n * w)) / 2 ^ ((n - 1) * w + b.val) =
      hammingWeight x / 2 ^ b.val + H * 2 ^ (w - b.val) := by
    rw [hpow_split, ← Nat.div_div_eq_div_mul, hdiv1]
    have hpow_w : 2 ^ w = 2 ^ (w - b.val) * 2 ^ b.val := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt b.isLt)]
    rw [hpow_w, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
  have heven : (H * 2 ^ (w - b.val)) % 2 = 0 := by
    have hpos : 1 ≤ w - b.val := by omega
    rw [show w - b.val = (w - b.val - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ 2
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod,
    ← Nat.testBit_eq_decide_div_mod_eq]

/-- **Chandra–Stockmeyer–Vishkin (1984, §4): `COUNT ≤_{AC⁰} MULT` via Bit-Packing.**
Computes the `bitWidth n`-bit binary Hamming weight of `x` in depth **`1`** and size `O(n²)`
using a single `MULT` oracle gate on the spaced input `A` and spaced all-ones mask `B`. -/
theorem csv84_count_reduces_to_mult : AC0Reduces countFamily multFamily := by
  let mkCirc : (n : Nat) → Fin (countFamily.outLen n) → AC0OracleCircuit multFamily n :=
    fun n b =>
      if hn : 1 ≤ n then
        let w := bitWidth n
        let M := n * w
        let aWires : List (AC0OracleCircuit multFamily n) :=
          (List.finRange M).map fun idx =>
            if h : idx.val % w = 0 then
              .var ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩
            else .const false
        let bWires : List (AC0OracleCircuit multFamily n) :=
          (List.finRange M).map fun idx =>
            if idx.val % w = 0 then .const true else .const false
        .oracle ((n - 1) * w + b.val) (aWires ++ bWires)
      else .const false
  refine ⟨1, 4, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n b
    dsimp only [mkCirc]
    split_ifs with hn
    · dsimp only [AC0OracleCircuit.depth]
      have h0 : AC0OracleCircuit.depth.listMaxDepth
          (((List.finRange (n * bitWidth n)).map fun idx =>
              if h : idx.val % bitWidth n = 0 then
                AC0OracleCircuit.var (G := multFamily) (n := n)
                  ⟨idx.val / bitWidth n,
                    Nat.div_lt_of_lt_mul (Nat.mul_comm n (bitWidth n) ▸ idx.isLt)⟩
              else .const false) ++
           ((List.finRange (n * bitWidth n)).map fun idx =>
              if idx.val % bitWidth n = 0 then AC0OracleCircuit.const (G := multFamily) true
              else .const false)) ≤ 0 := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp h1; split_ifs <;> rfl
        · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp h2; split_ifs <;> rfl
      omega
    · exact Nat.zero_le 1
  · intro n b
    dsimp only [mkCirc]
    split_ifs with hn
    · let w := bitWidth n
      let M := n * w
      let aWires : List (AC0OracleCircuit multFamily n) :=
        (List.finRange M).map fun idx =>
          if h : idx.val % w = 0 then
            .var ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩
          else .const false
      let bWires : List (AC0OracleCircuit multFamily n) :=
        (List.finRange M).map fun idx =>
          if idx.val % w = 0 then .const true else .const false
      change (AC0OracleCircuit.oracle ((n - 1) * w + b.val) (aWires ++ bWires)).size ≤ 4 * (n + 2) ^ 2
      dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le 1 (aWires ++ bWires) (by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp h1; split_ifs <;> exact Nat.le_refl 1
        · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp h2; split_ifs <;> exact Nat.le_refl 1)
      have hlen : (aWires ++ bWires).length = 2 * M := by
        simp only [aWires, bWires, List.length_append, List.length_map, List.length_finRange]
        omega
      rw [hlen, Nat.mul_one] at hsum
      have hw : w ≤ n + 1 := bitWidth_le_add_one n
      have hM : M ≤ n * (n + 1) := Nat.mul_le_mul_left n hw
      have hq : 1 + 2 * M ≤ 4 * (n + 2) ^ 2 := by nlinarith
      omega
    · dsimp only [AC0OracleCircuit.size]; nlinarith
  · intro n b x
    dsimp only [mkCirc]
    split_ifs with hn
    · let w := bitWidth n
      have hw_pos : 0 < w := bitWidth_pos n
      let M := n * w
      let aWires : List (AC0OracleCircuit multFamily n) :=
        (List.finRange M).map fun idx =>
          if h : idx.val % w = 0 then
            .var ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩
          else .const false
      let bWires : List (AC0OracleCircuit multFamily n) :=
        (List.finRange M).map fun idx =>
          if idx.val % w = 0 then .const true else .const false
      change (AC0OracleCircuit.oracle ((n - 1) * w + b.val) (aWires ++ bWires)).eval x =
        countFamily.eval n x b
      rw [AC0OracleCircuit.eval_oracle]
      let y : Fin (2 * M) → Bool := fun idx =>
        if h : idx.val < M then
          if idx.val % w = 0 then
            x ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ h)⟩
          else false
        else
          decide ((idx.val - M) % w = 0)
      have hlen_ab : (aWires ++ bWires).length = 2 * M := by
        simp only [aWires, bWires, List.length_append, List.length_map, List.length_finRange]; omega
      have hcongr :
          multFamily.bit (aWires ++ bWires).length ((n - 1) * w + b.val)
            (fun i => ((aWires ++ bWires)[i.val]).eval x) =
          multFamily.bit (2 * M) ((n - 1) * w + b.val) y := by
        apply BoolFnFamily.bit_congr multFamily hlen_ab _
        intro i h1 h2
        dsimp only [y]
        by_cases hiM : i < M
        · have ha_len : aWires.length = M := by simp [aWires]
          rw [List.getElem_append_left (by omega)]
          simp only [aWires, List.getElem_map, List.getElem_finRange, Fin.val_cast, hiM, ↓reduceDIte]
          split_ifs <;> simp
        · have ha_len : aWires.length = M := by simp [aWires]
          rw [List.getElem_append_right (by omega)]
          simp only [aWires, bWires, List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.val_cast, hiM, ↓reduceDIte]
          split_ifs <;> simp_all
      rw [hcongr]
      have hidx_lt : (n - 1) * w + b.val < multFamily.outLen (2 * M) := by
        dsimp only [multFamily]
        have hdiv : 2 * M / 2 = M := Nat.mul_div_right M (by omega)
        rw [hdiv]
        have hb_lt : b.val < w := b.isLt
        have h1 : (n - 1) * w + b.val < n * w := by
          have : (n - 1) * w + w = n * w := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
          omega
        omega
      rw [bit_of_lt multFamily hidx_lt]
      dsimp only [multFamily, countFamily]
      have hhalf : 2 * M / 2 = M := Nat.mul_div_right M (by omega)
      -- Evaluate `bitsToNat` of the first half `y_A` and second half `y_B`.
      have hA :
          bitsToNat (fun i : Fin (2 * M / 2) => y ⟨i.val, by omega⟩) =
          ∑ i : Fin n, if x i then 2 ^ (i.val * w) else 0 := by
        unfold bitsToNat
        let e : Fin (2 * M / 2) ≃ Fin M := finCongr hhalf
        have he_sum :
            (∑ i : Fin (2 * M / 2), if y ⟨i.val, by omega⟩ = true then 2 ^ i.val else 0) =
            ∑ idx : Fin M,
              if y ⟨(e.symm idx).val, by omega⟩ = true then 2 ^ (e.symm idx).val else 0 := by
          symm
          exact Finset.sum_equiv e.symm (s := Finset.univ) (t := Finset.univ) (by simp)
            (fun _ _ => rfl)
        rw [he_sum]
        have hfilt :
            (∑ idx : Fin M,
              if y ⟨(e.symm idx).val, by omega⟩ = true then 2 ^ (e.symm idx).val else 0) =
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin M => idx.val % w = 0),
              if x ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩ = true
              then 2 ^ idx.val else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hval : (e.symm idx).val = idx.val := by simp [e]
          simp only [hval, y, idx.isLt, ↓reduceDIte]
          by_cases hmod : idx.val % w = 0 <;> simp [hmod]
        rw [hfilt]
        symm
        refine Finset.sum_bij
          (fun i _ => (⟨i.val * w, Nat.mul_lt_mul_of_pos_right i.isLt hw_pos⟩ : Fin M))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_left i.val w⟩)
          (fun i₁ _ i₂ _ heq => Fin.ext (Nat.eq_of_mul_eq_mul_right hw_pos (congrArg Fin.val heq)))
          (fun idx hidx => by
            have hmod := (Finset.mem_filter.mp hidx).2
            refine ⟨⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩,
              Finset.mem_univ _, Fin.ext ?_⟩
            have hdm := Nat.div_add_mod idx.val w
            rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm)
          (fun i _ => by
            have hdiv : i.val * w / w = i.val := Nat.mul_div_cancel i.val hw_pos
            simp [hdiv])
      have hB :
          bitsToNat (fun i : Fin (2 * M / 2) => y ⟨2 * M / 2 + i.val, by omega⟩) =
          ∑ j : Fin n, 2 ^ (j.val * w) := by
        unfold bitsToNat
        let e : Fin (2 * M / 2) ≃ Fin M := finCongr hhalf
        have he_sum :
            (∑ i : Fin (2 * M / 2),
              if y ⟨2 * M / 2 + i.val, by omega⟩ = true then 2 ^ i.val else 0) =
            ∑ idx : Fin M,
              if y ⟨2 * M / 2 + (e.symm idx).val, by omega⟩ = true then 2 ^ (e.symm idx).val else 0 := by
          symm
          exact Finset.sum_equiv e.symm (s := Finset.univ) (t := Finset.univ) (by simp)
            (fun _ _ => rfl)
        rw [he_sum]
        have hfilt :
            (∑ idx : Fin M,
              if y ⟨2 * M / 2 + (e.symm idx).val, by omega⟩ = true then 2 ^ (e.symm idx).val else 0) =
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin M => idx.val % w = 0), 2 ^ idx.val := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hval : (e.symm idx).val = idx.val := by simp [e]
          have hge : ¬ (M + idx.val < M) := by omega
          simp only [hval, hhalf, y, hge, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_eq]
        rw [hfilt]
        symm
        refine Finset.sum_bij
          (fun j _ => (⟨j.val * w, Nat.mul_lt_mul_of_pos_right j.isLt hw_pos⟩ : Fin M))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_left j.val w⟩)
          (fun j₁ _ j₂ _ heq => Fin.ext (Nat.eq_of_mul_eq_mul_right hw_pos (congrArg Fin.val heq)))
          (fun idx hidx => by
            have hmod := (Finset.mem_filter.mp hidx).2
            refine ⟨⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm n w ▸ idx.isLt)⟩,
              Finset.mem_univ _, Fin.ext ?_⟩
            have hdm := Nat.div_add_mod idx.val w
            rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm)
          (fun _ _ => rfl)
      rw [hA, hB]
      exact csv84_bitpacking_extract hn (lt_two_pow_bitWidth n) x b
    · have hn0 : n = 0 := by omega
      subst hn0
      have hw0 : hammingWeight x = 0 := Nat.eq_zero_of_le_zero (hammingWeight_le x)
      simp [countFamily, hw0]

/-- `ITER_ADD ≡_{AC⁰} COUNT`. -/
theorem csv84_iterAdd_equiv_count : AC0Equiv iterAddFamily countFamily :=
  ⟨csv84_iterAdd_reduces_to_count,
   ac0Reduces_trans csv84_count_reduces_to_mult csv84_mult_reduces_to_iterAdd⟩

/-- `MULT ≡_{AC⁰} ITER_ADD`. -/
theorem csv84_mult_equiv_iterAdd : AC0Equiv multFamily iterAddFamily :=
  ⟨csv84_mult_reduces_to_iterAdd,
   ac0Reduces_trans csv84_iterAdd_reduces_to_count csv84_count_reduces_to_mult⟩

/-- `MULT ≡_{AC⁰} MAJ`. -/
theorem csv84_mult_equiv_maj : AC0Equiv multFamily majFamily :=
  ac0Equiv_trans csv84_mult_equiv_iterAdd
    (ac0Equiv_trans csv84_iterAdd_equiv_count
      (ac0Equiv_trans csv84_count_equiv_th (ac0Equiv_symm csv84_maj_equiv_th)))

/-- **Chandra–Stockmeyer–Vishkin (1984, §§3–4): Complete `TC⁰` Constant-Depth Equivalence Web.**
All seven fundamental symmetric, comparison, and arithmetic families — `MAJ`, `TH`, `EXACT`,
`SORT`, `COUNT`, `ITER_ADD`, and `MULT` — are pairwise `AC⁰`-equivalent (`≡_{AC⁰}`). -/
theorem csv84_majority_equivalence_web :
    AC0Equiv majFamily thFamily ∧
    AC0Equiv thFamily exactFamily ∧
    AC0Equiv exactFamily sortFamily ∧
    AC0Equiv sortFamily countFamily ∧
    AC0Equiv countFamily iterAddFamily ∧
    AC0Equiv iterAddFamily multFamily ∧
    AC0Equiv multFamily majFamily :=
  ⟨csv84_maj_equiv_th,
   ac0Equiv_symm csv84_exact_equiv_th,
   ac0Equiv_trans csv84_exact_equiv_th (ac0Equiv_symm csv84_sort_equiv_th),
   ac0Equiv_trans csv84_sort_equiv_th (ac0Equiv_symm csv84_count_equiv_th),
   ac0Equiv_symm csv84_iterAdd_equiv_count,
   ac0Equiv_symm csv84_mult_equiv_iterAdd,
   csv84_mult_equiv_maj⟩

end PNP.CSV84CarrySaveMajorityEquivCore

