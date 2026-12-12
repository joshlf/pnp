/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bryant86OBDDCore
import PNP.Woelfel05MulOBDDLowerBoundTheorem

/-!
# Woelfel (`2005`) Direct Constructive OBDD Upper Bounds for Integer Multiplication

This module proves the two constructive upper-bound theorems of Philipp Woelfel, *"New Bounds on
the OBDD-Size of Integer Multiplication via Universal Hashing"* (*ECCC TR00-046*, 2000; *STACS
2001*, LNCS 2010, `doi:10.1007/3-540-44693-1_49`; *Journal of Computer and System Sciences*
71(4):520–534, 2005, `doi:10.1016/j.jcss.2005.05.004`), directly constructing explicit
`PNP.Bryant86OBDDCore.OBDDWithOrder` DAGs (`WellOrdered`) without any Sieling–Wegener black box
(`[W05-E5]`).

## Main Components

1. **Block-Structured Flat Table Infrastructure:**
   - `blockOff`, `flatten_length_eq_sum_lengths`, `flatten_getElem_of_block`, and
     `exists_block_of_lt_flatten` cleanly assemble level-by-level OBDD node tables from explicit
     `List.ofFn` blocks with zero inverse-index decoding.
2. **Schoolbook Multiplication Prefix-State Invariants (`Claim 1`):**
   - `prefixBits x i` and exact schoolbook transitions (`fixedState_succ`, `fixedState_final_bit`,
     `mulState_succ`, `mulState_final_bit`) proving that at level `i`, the suffix subfunction of
     `MUL^a_{n-1,n}` depends only on `((a * y_{<i}) / 2 ^ i) % 2 ^ (n - i)` (`2 ^ (n - i)` states),
     and the suffix subfunction of `MUL_{n-1,n}` depends only on
     `(x % 2 ^ (n - i), ((x * y_{<i}) / 2 ^ i) % 2 ^ (n - i))` (`4 ^ (n - i)` states).
3. **Constructive `Theorem 5` (`MUL^a_{n-1,n}` Fixed-Multiplicand Upper Bound):**
   - `fixedMulOBDD n a`: explicit `OBDDWithOrder n` under LSB-first ordering `Equiv.refl (Fin n)`,
     splitting at `k = (n + 1) / 2` for `n ≥ 2` (and 3-node direct OBDD for `n = 1`).
   - `woelfel05_theorem5_mulFixed_obdd_ub`: `WellOrdered G.order G.bdd`, exact evaluation
     `evalOBDD G.bdd y = mulFixed (n - 1) n a y`, and `G.bdd.size ≤ 3 * 2 ^ ((n + 1) / 2)` for
     every `n ≥ 1` and every `a : Nat` (matching `Theorem 4` up to constant factor).
4. **Constructive `Theorem 2` (`MUL_{n-1,n}` Two-Input Upper Bound):**
   - `mulOBDD n`: explicit `OBDDWithOrder (2 * n)` under variable ordering
     `(x_0, ..., x_{n-1}, y_0, ..., y_{n-1})` (`Equiv.refl (Fin (2 * n))`), splitting at
     `k = (n + 2) / 3` for `n ≥ 2` (and 4-node direct OBDD for `n = 1`).
   - `woelfel05_theorem2_mul_obdd_ub`: `WellOrdered G.order G.bdd`, exact evaluation
     `evalOBDD G.bdd z = mulBit (n - 1) n z`, and the exact denominator-free cubed bound
     `27 * G.bdd.size ^ 3 ≤ 343 * 2 ^ (4 * n)` (`G.bdd.size ≤ (7/3) * 2 ^ (4n/3)`) for ALL `n ≥ 1`.
-/

set_option autoImplicit false

namespace PNP.Woelfel05MulOBDDUpperBoundTheorem

open scoped BigOperators
open PNP.Bryant86OBDDCore
open PNP.Woelfel05MulOBDDLowerBoundTheorem

/-! ## Section 1: Block-Structured Flat Node-Table Infrastructure -/

/-- Starting index of block `i` inside `blocks.flatten`. -/
def blockOff {α : Type*} (blocks : List (List α)) (i : Nat) : Nat :=
  ((blocks.take i).map List.length).sum

/-- Total length of `blocks.flatten` equals the sum of block lengths. -/
theorem flatten_length_eq_sum_lengths {α : Type*} (blocks : List (List α)) :
    blocks.flatten.length = (blocks.map List.length).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih => simp [ih]

/-- Step relation for `blockOff` on `b :: bs`. -/
@[simp] theorem blockOff_zero {α : Type*} (blocks : List (List α)) :
    blockOff blocks 0 = 0 := by
  simp [blockOff]

/-- Step relation for `blockOff` at `i + 1` on `b :: bs`. -/
@[simp] theorem blockOff_cons_succ {α : Type*} (b : List α) (bs : List (List α)) (i : Nat) :
    blockOff (b :: bs) (i + 1) = b.length + blockOff bs i := by
  simp [blockOff]

/-- Indexing inside block `i` at offset `j` stays in bounds of `blocks.flatten` and recovers
`blocks[i][j]`. -/
theorem flatten_getElem_of_block {α : Type*} :
    ∀ (blocks : List (List α)) (i : Nat) (hi : i < blocks.length) (j : Nat)
      (hj : j < blocks[i].length),
      ∃ hlt : blockOff blocks i + j < blocks.flatten.length,
        blocks.flatten[blockOff blocks i + j]'hlt = blocks[i][j]
  | [], i, hi, _, _ => by simp at hi
  | b :: bs, 0, _, j, hj => by
    simp only [blockOff_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero] at hj ⊢
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    exact List.getElem_append_left hj
  | b :: bs, i + 1, hi, j, hj => by
    have hi' : i < bs.length := by simp at hi; omega
    have hj' : j < bs[i].length := by simpa using hj
    obtain ⟨hlt, hget⟩ := flatten_getElem_of_block bs i hi' j hj'
    have hlt_tot : blockOff (b :: bs) (i + 1) + j < (b :: bs).flatten.length := by
      rw [blockOff_cons_succ, List.flatten_cons, List.length_append]; omega
    refine ⟨hlt_tot, ?_⟩
    have hge : b.length ≤ blockOff (b :: bs) (i + 1) + j := by rw [blockOff_cons_succ]; omega
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right hge]
    have hsub : blockOff (b :: bs) (i + 1) + j - b.length = blockOff bs i + j := by
      rw [blockOff_cons_succ]; omega
    simpa only [hsub] using hget

/-- Every valid index `u < blocks.flatten.length` decomposes into a block index `i < blocks.length`
and in-block offset `j < blocks[i].length` with `u = blockOff blocks i + j`. -/
theorem exists_block_of_lt_flatten {α : Type*} :
    ∀ (blocks : List (List α)) (u : Nat), u < blocks.flatten.length →
      ∃ (i : Nat) (hi : i < blocks.length) (j : Nat) (_hj : j < blocks[i].length),
        u = blockOff blocks i + j
  | [], u, hu => by simp at hu
  | b :: bs, u, hu => by
    rw [List.flatten_cons, List.length_append] at hu
    by_cases hlt : u < b.length
    · exact ⟨0, by simp, u, by simpa using hlt, by simp⟩
    · have hu' : u - b.length < bs.flatten.length := by omega
      obtain ⟨i, hi, j, hj, heq⟩ := exists_block_of_lt_flatten bs (u - b.length) hu'
      refine ⟨i + 1, by simp; omega, j, by simpa using hj, ?_⟩
      rw [blockOff_cons_succ]; omega

/-- Closed-form geometric sum `∑_{r < m} 2 ^ r = 2 ^ m - 1`. -/
theorem sum_range_two_pow (m : Nat) :
    (List.ofFn (fun r : Fin m => 2 ^ r.val)).sum = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- Closed-form shifted geometric sum `∑_{d = 1..m} 2 ^ d = 2 ^ (m + 1) - 2`. -/
theorem sum_range_two_pow_succ (m : Nat) :
    (List.ofFn (fun r : Fin m => 2 ^ (r.val + 1))).sum = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 2 ≤ 2 ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    rw [pow_succ]; omega

/-- Closed-form geometric sum `3 * ∑_{d = 1..m} 4 ^ d = 4 ^ (m + 1) - 4`. -/
theorem three_mul_sum_range_four_pow_succ (m : Nat) :
    3 * (List.ofFn (fun r : Fin m => 4 ^ (r.val + 1))).sum = 4 ^ (m + 1) - 4 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.sum_append, Nat.mul_add]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    rw [pow_succ]; omega

/-- Exact division form `∑_{d = 1..m} 4 ^ d = (4 ^ (m + 1) - 4) / 3`. -/
theorem sum_range_four_pow_succ (m : Nat) :
    (List.ofFn (fun r : Fin m => 4 ^ (r.val + 1))).sum = (4 ^ (m + 1) - 4) / 3 := by
  have h := three_mul_sum_range_four_pow_succ m
  omega

/-! ## Section 2: Schoolbook Multiplication Prefix-State Invariants (`Claim 1`) -/

/-- Value of the `i` least significant bits `(x_0, ..., x_{i-1})` of `x : Fin n → Bool`. -/
def prefixBits {n : Nat} (x : Fin n → Bool) (i : Nat) : Nat :=
  ∑ j : Fin n, if j.val < i ∧ x j then 2 ^ j.val else 0

/-- `prefixBits x 0 = 0`. -/
@[simp] theorem prefixBits_zero {n : Nat} (x : Fin n → Bool) : prefixBits x 0 = 0 := by
  simp [prefixBits]

/-- `prefixBits x n = bitsToNat x`. -/
theorem prefixBits_full {n : Nat} (x : Fin n → Bool) : prefixBits x n = bitsToNat x := by
  unfold prefixBits bitsToNat
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

/-- One-bit recurrence: `prefixBits x (i + 1) = prefixBits x i + (if x i then 2 ^ i else 0)`. -/
theorem prefixBits_succ {n : Nat} (x : Fin n → Bool) {i : Nat} (hi : i < n) :
    prefixBits x (i + 1) = prefixBits x i + if x ⟨i, hi⟩ then 2 ^ i else 0 := by
  unfold prefixBits
  have hsingle : (if x ⟨i, hi⟩ then 2 ^ i else 0) =
      ∑ j : Fin n, if j.val = i ∧ x j then 2 ^ j.val else 0 := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hne
      have hnv : j.val ≠ i := fun h => hne (Fin.ext h)
      simp [hnv]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : j.val < i
  · have hlt1 : j.val < i + 1 := by omega
    have hne : j.val ≠ i := by omega
    simp [hlt, hlt1, hne]
  · by_cases heq : j.val = i
    · simp [heq]
    · have hlt1 : ¬ j.val < i + 1 := by omega
      simp [hlt, hlt1, heq]

/-- `prefixBits x i < 2 ^ i` whenever `i ≤ n`. -/
theorem prefixBits_lt {n : Nat} (x : Fin n → Bool) : ∀ {i : Nat}, i ≤ n → prefixBits x i < 2 ^ i
  | 0, _ => by simp
  | i + 1, hi => by
    rw [prefixBits_succ x (by omega), pow_succ]
    have ih := prefixBits_lt x (i := i) (by omega)
    cases x ⟨i, by omega⟩ <;> simp <;> omega

/-- Helper: `prefixBits z n = bitsToNat (low n bits of z)` (clean filter proof). -/
theorem prefixBits_left_half {n : Nat} (z : Fin (2 * n) → Bool) :
    prefixBits z n = bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩) := by
  unfold prefixBits bitsToNat
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
        (p := fun j => j.val < n)]
  have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n) => ¬ j.val < n),
      (if j.val < n ∧ z j = true then 2 ^ j.val else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hhi, Nat.add_zero]
  symm
  refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (2 * n))) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    have hlt : j.val < n := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp [i.isLt]

/-- Schoolbook state `ind(f_{a, y*}) = ((a * prefixBits y i) / 2 ^ i) % 2 ^ (n - i)` for
fixed-multiplicand `MUL^a_{n-1,n}`. -/
def fixedState (n a : Nat) (y : Fin n → Bool) (i : Nat) : Nat :=
  ((a * prefixBits y i) / 2 ^ i) % 2 ^ (n - i)

/-- `fixedState n a y i < 2 ^ (n - i)`. -/
theorem fixedState_lt (n a : Nat) (y : Fin n → Bool) (i : Nat) :
    fixedState n a y i < 2 ^ (n - i) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Exact one-step transition of `fixedState` from level `i` to `i + 1` (`i + 1 < n`). -/
theorem fixedState_succ {n : Nat} (a : Nat) (y : Fin n → Bool) {i : Nat} (hi : i + 1 < n) :
    fixedState n a y (i + 1) =
      ((fixedState n a y i + if y ⟨i, by omega⟩ then a else 0) / 2) % 2 ^ (n - (i + 1)) := by
  unfold fixedState
  set d := n - (i + 1)
  have hd_eq : n - i = d + 1 := by omega
  have h2d : 2 ^ (n - i) = 2 * 2 ^ d := by rw [hd_eq, pow_succ, Nat.mul_comm]
  have hdiv_step : (a * prefixBits y (i + 1)) / 2 ^ (i + 1) =
      ((a * prefixBits y i) / 2 ^ i + if y ⟨i, by omega⟩ then a else 0) / 2 := by
    rw [prefixBits_succ y (by omega), Nat.mul_add, pow_succ, ← Nat.div_div_eq_div_mul]
    congr 1
    cases y ⟨i, by omega⟩
    · simp
    · simp only [↓reduceIte]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
  rw [hdiv_step]
  set M := (a * prefixBits y i) / 2 ^ i
  set b := if y ⟨i, by omega⟩ then a else 0
  have hM_decomp : M = (M / 2 ^ (n - i)) * 2 ^ (n - i) + M % 2 ^ (n - i) := by
    have h := (Nat.div_add_mod M (2 ^ (n - i))).symm
    rw [Nat.mul_comm] at h; exact h
  have hMb : M + b = (M / 2 ^ (n - i)) * 2 ^ d * 2 + (M % 2 ^ (n - i) + b) := by
    calc M + b = ((M / 2 ^ (n - i)) * 2 ^ (n - i) + M % 2 ^ (n - i)) + b := by rw [← hM_decomp]
      _ = (M / 2 ^ (n - i)) * (2 * 2 ^ d) + (M % 2 ^ (n - i) + b) := by rw [h2d]; ring
      _ = (M / 2 ^ (n - i)) * 2 ^ d * 2 + (M % 2 ^ (n - i) + b) := by ring
  rw [hMb, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.add_comm,
      Nat.mul_add_mod_self_right]

/-- Exact final output bit at level `n - 1` (`n ≥ 1`):
`mulFixed (n - 1) n a y = decide ((fixedState n a y (n - 1) + if y_{n-1} then a else 0) % 2 = 1)`. -/
theorem fixedState_final_bit {n : Nat} (hn : 1 ≤ n) (a : Nat) (y : Fin n → Bool) :
    mulFixed (n - 1) n a y =
      decide ((fixedState n a y (n - 1) + if y ⟨n - 1, by omega⟩ then a else 0) % 2 = 1) := by
  unfold mulFixed fixedState
  rw [natBit_eq_decide, ← prefixBits_full y]
  have hsplit : prefixBits y n = prefixBits y (n - 1) +
      if y ⟨n - 1, by omega⟩ then 2 ^ (n - 1) else 0 := by
    have h := prefixBits_succ y (i := n - 1) (by omega)
    simpa [show n - 1 + 1 = n by omega] using h
  rw [hsplit, Nat.mul_add]
  have hdiv : (a * prefixBits y (n - 1) + a * if y ⟨n - 1, by omega⟩ then 2 ^ (n - 1) else 0) /
      2 ^ (n - 1) = (a * prefixBits y (n - 1)) / 2 ^ (n - 1) +
        if y ⟨n - 1, by omega⟩ then a else 0 := by
    cases y ⟨n - 1, by omega⟩
    · simp
    · simp only [↓reduceIte]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
  have hsub : n - (n - 1) = 1 := by omega
  rw [hdiv, hsub, pow_one, Nat.mod_add_mod]

/-- Two-input schoolbook transition (`x_lo = x % 2 ^ (n - i)` replaces full `x` without changing
the modular state `s`!). -/
theorem mulState_succ {n : Nat} (z : Fin (2 * n) → Bool) {i : Nat} (hi : i + 1 < n) :
    let x := bitsToNat (fun r : Fin n => z ⟨r.val, by omega⟩)
    let y : Fin n → Bool := fun r => z ⟨n + r.val, by omega⟩
    let xlo := x % 2 ^ (n - i)
    let s := fixedState n x y i
    x % 2 ^ (n - (i + 1)) = xlo % 2 ^ (n - (i + 1)) ∧
    fixedState n x y (i + 1) =
      ((s + if y ⟨i, by omega⟩ then xlo else 0) / 2) % 2 ^ (n - (i + 1)) := by
  intro x y xlo s
  set d := n - (i + 1)
  have hd_eq : n - i = d + 1 := by omega
  have h2d : 2 ^ (n - i) = 2 * 2 ^ d := by rw [hd_eq, pow_succ, Nat.mul_comm]
  have hdvd : 2 ^ d ∣ 2 ^ (n - i) := ⟨2, by rw [h2d, Nat.mul_comm]⟩
  constructor
  · exact (Nat.mod_mod_of_dvd x hdvd).symm
  · rw [fixedState_succ x y hi]
    cases y ⟨i, by omega⟩
    · rfl
    · simp only [↓reduceIte]
      have hx_decomp : x = (x / 2 ^ (n - i)) * 2 ^ (n - i) + xlo := by
        have h := (Nat.div_add_mod x (2 ^ (n - i))).symm
        rw [Nat.mul_comm] at h; exact h
      have hsum : s + x = (x / 2 ^ (n - i)) * 2 ^ d * 2 + (s + xlo) := by
        calc s + x = s + ((x / 2 ^ (n - i)) * 2 ^ (n - i) + xlo) := by rw [← hx_decomp]
          _ = (x / 2 ^ (n - i)) * (2 * 2 ^ d) + (s + xlo) := by rw [h2d]; ring
          _ = (x / 2 ^ (n - i)) * 2 ^ d * 2 + (s + xlo) := by ring
      rw [hsum, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.add_comm,
          Nat.mul_add_mod_self_right]

/-- Two-input final output bit at level `i = n - 1` (`n ≥ 1`): depends only on `(x % 2, s)`. -/
theorem mulState_final_bit {n : Nat} (hn : 1 ≤ n) (z : Fin (2 * n) → Bool) :
    let x := bitsToNat (fun r : Fin n => z ⟨r.val, by omega⟩)
    let y : Fin n → Bool := fun r => z ⟨n + r.val, by omega⟩
    let xlo := x % 2 ^ (n - (n - 1))
    let s := fixedState n x y (n - 1)
    mulBit (n - 1) n z = decide ((s + if y ⟨n - 1, by omega⟩ then xlo else 0) % 2 = 1) := by
  intro x y xlo s
  have h1 : mulBit (n - 1) n z = mulFixed (n - 1) n x y := rfl
  rw [h1, fixedState_final_bit hn x y]
  have hsub : n - (n - 1) = 1 := by omega
  cases y ⟨n - 1, by omega⟩
  · rfl
  · simp only [↓reduceIte, xlo, hsub, pow_one]
    have hs_lt : s < 2 := by
      have := fixedState_lt n x y (n - 1); simpa [hsub] using this
    congr 1
    rw [Nat.add_mod, Nat.mod_eq_of_lt hs_lt]

/-! ## Section 3: Direct Constructive `Theorem 5` (`MUL^a_{n-1,n}` Upper Bound, `[W05-E5]`) -/

/-- Exact starting index of bottom block `d` (`1 ≤ d ≤ n - k`) in `fixedMulOBDD`:
`2 + (2 ^ d - 2) = 2 ^ d` (for `d ≥ 1`). -/
def fixedBotOff (d : Nat) : Nat :=
  2 ^ d

/-- Exact starting index of upper level `j` (`0 ≤ j < k`) in `fixedMulOBDD`:
`2 ^ (n - k + 1) + (2 ^ j - 1)`. -/
def fixedUpOff (n k j : Nat) : Nat :=
  2 ^ (n - k + 1) + (2 ^ j - 1)

/-- Explicit block list for `fixedMulOBDD` when `2 ≤ n` (`k = (n + 1) / 2`, so `1 ≤ k < n`):
- Block `0`: `[.sink false, .sink true]` (length `2`).
- Blocks `1 .. (n - k)`: bottom level `i = n - d` (`d = 1 .. n - k`), `2 ^ d` nodes testing `y_{n-d}`.
- Blocks `(n - k + 1) .. (n - k + k)`: upper level `j = 0 .. k - 1`, `2 ^ j` nodes testing `y_j`. -/
def fixedMulBlocks (n a : Nat) (hn2 : 2 ≤ n) : List (List (BDDNode n)) :=
  let k := (n + 1) / 2
  let m := n - k
  let sinks : List (BDDNode n) := [.sink false, .sink true]
  let botBlocks : List (List (BDDNode n)) :=
    List.ofFn fun r : Fin m =>
      let d := r.val + 1
      let v : Fin n := ⟨n - d, by omega⟩
      List.ofFn fun s : Fin (2 ^ d) =>
        if hd1 : d = 1 then
          let lo := if s.val % 2 = 1 then 1 else 0
          let hi := if (s.val + a) % 2 = 1 then 1 else 0
          BDDNode.branch v lo hi
        else
          let d' := d - 1
          let lo := fixedBotOff d' + (s.val / 2) % 2 ^ d'
          let hi := fixedBotOff d' + ((s.val + a) / 2) % 2 ^ d'
          BDDNode.branch v lo hi
  let upBlocks : List (List (BDDNode n)) :=
    List.ofFn fun j : Fin k =>
      let v : Fin n := ⟨j.val, by omega⟩
      List.ofFn fun p : Fin (2 ^ j.val) =>
        if hlast : j.val + 1 < k then
          let lo := fixedUpOff n k (j.val + 1) + p.val
          let hi := fixedUpOff n k (j.val + 1) + (p.val + 2 ^ j.val)
          BDDNode.branch v lo hi
        else
          let sLo := ((a * p.val) / 2 ^ k) % 2 ^ m
          let sHi := ((a * (p.val + 2 ^ j.val)) / 2 ^ k) % 2 ^ m
          let lo := fixedBotOff m + sLo
          let hi := fixedBotOff m + sHi
          BDDNode.branch v lo hi
  sinks :: (botBlocks ++ upBlocks)

/-- Direct constructive `OBDDWithOrder n` computing `MUL^a_{n-1,n}` under `Equiv.refl (Fin n)`
for every `n ≥ 1` and `a : Nat`. -/
def fixedMulOBDD (n a : Nat) (hn : 1 ≤ n) : OBDDWithOrder n :=
  if h2 : 2 ≤ n then
    let k := (n + 1) / 2
    ⟨Equiv.refl (Fin n), ⟨(fixedMulBlocks n a h2).flatten, fixedUpOff n k 0⟩⟩
  else
    -- `n = 1`: `MUL^a_{0, 1}(y_0) = (a % 2 = 1) ∧ y_0`.
    let hi := if a % 2 = 1 then 1 else 0
    ⟨Equiv.refl (Fin n), ⟨[.sink false, .sink true, .branch ⟨0, by omega⟩ 0 hi], 2⟩⟩

/-- Exact block offset identity for `fixedMulBlocks`. -/
theorem fixedMulBlocks_offsets (n a : Nat) (hn2 : 2 ≤ n) :
    let k := (n + 1) / 2
    let m := n - k
    let blks := fixedMulBlocks n a hn2
    blks.length = 1 + m + k ∧
    blks.flatten.length = 2 ^ k + 2 ^ (m + 1) - 1 ∧
    (∀ r : Fin m, blockOff blks (1 + r.val) = fixedBotOff (r.val + 1)) ∧
    (∀ j : Fin k, blockOff blks (1 + m + j.val) = fixedUpOff n k j.val) := by
  intro k m blks
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  have hblks_lens : blks.map List.length =
      2 :: ((List.ofFn fun r : Fin m => 2 ^ (r.val + 1)) ++
            (List.ofFn fun j : Fin k => 2 ^ j.val)) := by
    unfold blks fixedMulBlocks
    simp [List.map_append, List.map_ofFn, Function.comp_def, List.length_ofFn]
    rfl
  have hlen : blks.length = 1 + m + k := by
    have := congrArg List.length hblks_lens
    simp at this; omega
  have hflat : blks.flatten.length = 2 ^ k + 2 ^ (m + 1) - 1 := by
    rw [flatten_length_eq_sum_lengths, hblks_lens, List.sum_cons, List.sum_append,
        sum_range_two_pow_succ m, sum_range_two_pow k]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    omega
  have hbot_off : ∀ r : Fin m, blockOff blks (1 + r.val) = fixedBotOff (r.val + 1) := by
    intro r
    unfold blockOff
    rw [List.map_take, hblks_lens]
    have htake : (2 :: ((List.ofFn fun i : Fin m => 2 ^ (i.val + 1)) ++
        List.ofFn fun j : Fin k => 2 ^ j.val)).take (1 + r.val) =
        2 :: (List.ofFn fun i : Fin r.val => 2 ^ (i.val + 1)) := by
      rw [show 1 + r.val = r.val + 1 by omega, List.take_succ_cons]
      congr 1
      rw [List.take_append_of_le_length (by rw [List.length_ofFn]; exact Nat.le_of_lt r.isLt)]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [htake, List.sum_cons, sum_range_two_pow_succ r.val]
    have h2 : 2 ≤ 2 ^ (r.val + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r.val + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    unfold fixedBotOff; omega
  have hup_off : ∀ j : Fin k, blockOff blks (1 + m + j.val) = fixedUpOff n k j.val := by
    intro j
    unfold blockOff
    rw [List.map_take, hblks_lens]
    have htake : (2 :: ((List.ofFn fun i : Fin m => 2 ^ (i.val + 1)) ++
        List.ofFn fun i : Fin k => 2 ^ i.val)).take (1 + m + j.val) =
        2 :: ((List.ofFn fun i : Fin m => 2 ^ (i.val + 1)) ++
              (List.ofFn fun i : Fin j.val => 2 ^ i.val)) := by
      rw [show 1 + m + j.val = (m + j.val) + 1 by omega, List.take_succ_cons]
      congr 1
      have hlm : (List.ofFn fun i : Fin m => 2 ^ (i.val + 1)).length = m := List.length_ofFn
      rw [List.take_append, hlm, List.take_of_length_le (by omega),
          show m + j.val - m = j.val by omega]
      congr 1
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [htake, List.sum_cons, List.sum_append, sum_range_two_pow_succ m, sum_range_two_pow j.val]
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    unfold fixedUpOff
    rw [show n - k = m from rfl]
    omega
  exact ⟨hlen, hflat, hbot_off, hup_off⟩

/-- **Woelfel (`2005`) `Theorem 5` (Zero-Black-Box Constructive `MUL^a_{n-1,n}` OBDD Upper Bound):**
For every `n ≥ 1` and every `a : Nat`, `fixedMulOBDD n a hn` is a strictly `WellOrdered` OBDD under
`Equiv.refl (Fin n)` computing `MUL^a_{n-1,n}` with exact size `≤ 3 * 2 ^ ((n + 1) / 2)`. -/
theorem woelfel05_theorem5_mulFixed_obdd_ub {n : Nat} (hn : 1 ≤ n) (a : Nat) :
    let G := fixedMulOBDD n a hn
    WellOrdered G.order G.bdd ∧
    (∀ y : Fin n → Bool, evalOBDD G.bdd y = mulFixed (n - 1) n a y) ∧
    G.bdd.size ≤ 3 * 2 ^ ((n + 1) / 2) := by
  by_cases h2 : 2 ≤ n
  · -- General case `n ≥ 2` (`k = (n + 1) / 2`, `1 ≤ k < n`, `m = n - k ≥ 1`).
    set k := (n + 1) / 2
    set m := n - k
    have hk1 : 1 ≤ k := by omega
    have hm1 : 1 ≤ m := by omega
    have hkm : k + m = n := by omega
    set blks := fixedMulBlocks n a h2
    set nodes := blks.flatten
    obtain ⟨hlen, hflat, hbot_off, hup_off⟩ := fixedMulBlocks_offsets n a h2
    change blks.length = 1 + m + k at hlen
    change nodes.length = 2 ^ k + 2 ^ (m + 1) - 1 at hflat
    change ∀ r : Fin m, blockOff blks (1 + r.val) = fixedBotOff (r.val + 1) at hbot_off
    change ∀ j : Fin k, blockOff blks (1 + m + j.val) = fixedUpOff n k j.val at hup_off
    -- Helper lookups for sinks, bottom blocks, and upper blocks.
    have hget_sink0 : nodes[0]? = some (.sink false) := by
      have h := flatten_getElem_of_block blks 0 (by omega) 0 (by simp [blks, fixedMulBlocks])
      obtain ⟨hlt, hget⟩ := h
      simp only [blockOff_zero, Nat.zero_add] at hlt hget
      rw [List.getElem?_eq_getElem hlt, hget]; rfl
    have hget_sink1 : nodes[1]? = some (.sink true) := by
      have h := flatten_getElem_of_block blks 0 (by omega) 1 (by simp [blks, fixedMulBlocks])
      obtain ⟨hlt, hget⟩ := h
      simp only [blockOff_zero, Nat.zero_add] at hlt hget
      rw [List.getElem?_eq_getElem hlt, hget]; rfl
    have hblk_bot_eq : ∀ r : Fin m, blks[1 + r.val]'(by omega) =
        List.ofFn fun s' : Fin (2 ^ (r.val + 1)) =>
          if hd1 : r.val + 1 = 1 then
            BDDNode.branch ⟨n - (r.val + 1), by omega⟩ (if s'.val % 2 = 1 then 1 else 0)
              (if (s'.val + a) % 2 = 1 then 1 else 0)
          else
            BDDNode.branch ⟨n - (r.val + 1), by omega⟩
              (fixedBotOff (r.val + 1 - 1) + (s'.val / 2) % 2 ^ (r.val + 1 - 1))
              (fixedBotOff (r.val + 1 - 1) + ((s'.val + a) / 2) % 2 ^ (r.val + 1 - 1)) := by
      intro r
      have hr1 : 1 + r.val = r.val + 1 := by omega
      have hget? : blks[1 + r.val]? = some (blks[1 + r.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      conv_lhs at hget? => rw [hr1]
      have hcalc : blks[r.val + 1]? = some (
          List.ofFn fun s' : Fin (2 ^ (r.val + 1)) =>
            if hd1 : r.val + 1 = 1 then
              BDDNode.branch ⟨n - (r.val + 1), by omega⟩ (if s'.val % 2 = 1 then 1 else 0)
                (if (s'.val + a) % 2 = 1 then 1 else 0)
            else
              BDDNode.branch ⟨n - (r.val + 1), by omega⟩
                (fixedBotOff (r.val + 1 - 1) + (s'.val / 2) % 2 ^ (r.val + 1 - 1))
                (fixedBotOff (r.val + 1 - 1) + ((s'.val + a) / 2) % 2 ^ (r.val + 1 - 1))) := by
        unfold blks fixedMulBlocks
        rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_ofFn]; exact r.isLt),
            List.getElem?_ofFn, dite_eq_left r.isLt]
      rw [hcalc] at hget?
      exact (Option.some.inj hget?).symm
    have hblk_up_eq : ∀ j : Fin k, blks[1 + m + j.val]'(by omega) =
        List.ofFn fun p' : Fin (2 ^ j.val) =>
          if hlast : j.val + 1 < k then
            BDDNode.branch ⟨j.val, by omega⟩
              (fixedUpOff n k (j.val + 1) + p'.val)
              (fixedUpOff n k (j.val + 1) + (p'.val + 2 ^ j.val))
          else
            BDDNode.branch ⟨j.val, by omega⟩
              (fixedBotOff m + ((a * p'.val) / 2 ^ k) % 2 ^ m)
              (fixedBotOff m + ((a * (p'.val + 2 ^ j.val)) / 2 ^ k) % 2 ^ m) := by
      intro j
      have hj1 : 1 + m + j.val = (m + j.val) + 1 := by omega
      have hget? : blks[1 + m + j.val]? = some (blks[1 + m + j.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      conv_lhs at hget? => rw [hj1]
      have hcalc : blks[(m + j.val) + 1]? = some (
          List.ofFn fun p' : Fin (2 ^ j.val) =>
            if hlast : j.val + 1 < k then
              BDDNode.branch ⟨j.val, by omega⟩
                (fixedUpOff n k (j.val + 1) + p'.val)
                (fixedUpOff n k (j.val + 1) + (p'.val + 2 ^ j.val))
            else
              BDDNode.branch ⟨j.val, by omega⟩
                (fixedBotOff m + ((a * p'.val) / 2 ^ k) % 2 ^ m)
                (fixedBotOff m + ((a * (p'.val + 2 ^ j.val)) / 2 ^ k) % 2 ^ m)) := by
        unfold blks fixedMulBlocks
        rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_ofFn]; exact Nat.le_add_right m j.val),
            List.length_ofFn, show m + j.val - (n - (n + 1) / 2) = j.val by omega,
            List.getElem?_ofFn, dite_eq_left j.isLt]
      rw [hcalc] at hget?
      exact (Option.some.inj hget?).symm
    have hget_bot : ∀ (r : Fin m) (s : Fin (2 ^ (r.val + 1))),
        let d := r.val + 1
        fixedBotOff d + s.val < nodes.length ∧
        nodes[fixedBotOff d + s.val]? = some (
          if hd1 : d = 1 then
            BDDNode.branch ⟨n - d, by omega⟩ (if s.val % 2 = 1 then 1 else 0)
              (if (s.val + a) % 2 = 1 then 1 else 0)
          else
            BDDNode.branch ⟨n - d, by omega⟩
              (fixedBotOff (d - 1) + (s.val / 2) % 2 ^ (d - 1))
              (fixedBotOff (d - 1) + ((s.val + a) / 2) % 2 ^ (d - 1))) := by
      intro r s
      have hs_lt : s.val < (blks[1 + r.val]'(by omega)).length := by
        rw [hblk_bot_eq r, List.length_ofFn]; exact s.isLt
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks (1 + r.val) (by omega) s.val hs_lt
      have hget? : nodes[blockOff blks (1 + r.val) + s.val]? =
          some ((blks[1 + r.val]'(by omega))[s.val]'hs_lt) := by
        rw [List.getElem?_eq_getElem hlt, hget]
      rw [hbot_off r] at hlt hget?
      refine ⟨hlt, ?_⟩
      rw [hget?]
      simp [hblk_bot_eq r]
    have hget_up : ∀ (j : Fin k) (p : Fin (2 ^ j.val)),
        fixedUpOff n k j.val + p.val < nodes.length ∧
        nodes[fixedUpOff n k j.val + p.val]? = some (
          if hlast : j.val + 1 < k then
            BDDNode.branch ⟨j.val, by omega⟩
              (fixedUpOff n k (j.val + 1) + p.val)
              (fixedUpOff n k (j.val + 1) + (p.val + 2 ^ j.val))
          else
            BDDNode.branch ⟨j.val, by omega⟩
              (fixedBotOff m + ((a * p.val) / 2 ^ k) % 2 ^ m)
              (fixedBotOff m + ((a * (p.val + 2 ^ j.val)) / 2 ^ k) % 2 ^ m)) := by
      intro j p
      have hp_lt : p.val < (blks[1 + m + j.val]'(by omega)).length := by
        rw [hblk_up_eq j, List.length_ofFn]; exact p.isLt
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks (1 + m + j.val) (by omega) p.val hp_lt
      have hget? : nodes[blockOff blks (1 + m + j.val) + p.val]? =
          some ((blks[1 + m + j.val]'(by omega))[p.val]'hp_lt) := by
        rw [List.getElem?_eq_getElem hlt, hget]
      rw [hup_off j] at hlt hget?
      refine ⟨hlt, ?_⟩
      rw [hget?]
      simp [hblk_up_eq j]
    -- Helper: `idxRank (Equiv.refl (Fin n)) nodes` of sinks, bottom nodes, and upper nodes.
    have hrk_sink0 : idxRank (Equiv.refl (Fin n)) nodes 0 = n := by
      unfold idxRank; rw [hget_sink0]; rfl
    have hrk_sink1 : idxRank (Equiv.refl (Fin n)) nodes 1 = n := by
      unfold idxRank; rw [hget_sink1]; rfl
    have hrk_bot : ∀ (r : Fin m) (s : Fin (2 ^ (r.val + 1))),
        idxRank (Equiv.refl (Fin n)) nodes (fixedBotOff (r.val + 1) + s.val) = n - (r.val + 1) := by
      intro r s
      unfold idxRank
      rw [(hget_bot r s).2]
      split_ifs <;> rfl
    have hrk_up : ∀ (j : Fin k) (p : Fin (2 ^ j.val)),
        idxRank (Equiv.refl (Fin n)) nodes (fixedUpOff n k j.val + p.val) = j.val := by
      intro j p
      unfold idxRank
      rw [(hget_up j p).2]
      split_ifs <;> rfl
    -- Step 1: `WellOrdered (Equiv.refl (Fin n))`.
    have hwo : WellOrdered (Equiv.refl (Fin n)) ⟨nodes, fixedUpOff n k 0⟩ := by
      refine ⟨?_, ?_⟩
      · have := (hget_up ⟨0, hk1⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
        simpa using this
      · intro u hu v lo hi hnd
        obtain ⟨bi, hbi, bj, hbj, rfl⟩ := exists_block_of_lt_flatten blks u hu
        have hget_u : nodes[blockOff blks bi + bj]? = some (.branch v lo hi) := by
          rw [List.getElem?_eq_getElem hu, hnd]
        by_cases hbi0 : bi = 0
        · subst hbi0
          simp only [blockOff_zero, Nat.zero_add] at hget_u
          have hbj2 : bj < 2 := by simpa [blks, fixedMulBlocks] using hbj
          match bj with
          | 0 => rw [hget_sink0] at hget_u; cases hget_u
          | 1 => rw [hget_sink1] at hget_u; cases hget_u
          | _ + 2 => omega
        · by_cases hbot : bi < 1 + m
          · set r : Fin m := ⟨bi - 1, by omega⟩
            have hbi_eq : bi = 1 + r.val := by dsimp [r]; omega
            rw [hbi_eq, hbot_off r] at hget_u
            have hbj_lt : bj < 2 ^ (r.val + 1) := by
              have hgetb : blks[bi]? = some (blks[bi]'hbi) := List.getElem?_eq_getElem hbi
              conv_lhs at hgetb => rw [hbi_eq]
              rw [List.getElem?_eq_getElem (by omega), hblk_bot_eq r] at hgetb
              have hblen : (blks[bi]'hbi).length = 2 ^ (r.val + 1) := by
                rw [← Option.some.inj hgetb, List.length_ofFn]
              omega
            have hspec := (hget_bot r ⟨bj, hbj_lt⟩).2
            rw [hspec] at hget_u
            by_cases hr0 : r.val + 1 = 1
            · simp only [hr0, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              have h0lt : 0 < nodes.length := by
                have := (hget_bot ⟨0, hm1⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
                unfold fixedBotOff at this; omega
              have h1lt : 1 < nodes.length := by
                have := (hget_bot ⟨0, hm1⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
                unfold fixedBotOff at this; omega
              refine ⟨by split_ifs <;> assumption, by split_ifs <;> assumption, ?_, ?_⟩
              · change n - 1 < _; split_ifs <;> [rw [hrk_sink1]; rw [hrk_sink0]] <;> omega
              · change n - 1 < _; split_ifs <;> [rw [hrk_sink1]; rw [hrk_sink0]] <;> omega
            · simp only [hr0, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              set r' : Fin m := ⟨r.val - 1, by omega⟩
              have hr'_eq : r'.val + 1 = r.val := by dsimp [r']; omega
              have hlo_lt := (hget_bot r' ⟨(bj / 2) % 2 ^ r.val, by
                rw [hr'_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).1
              have hhi_lt := (hget_bot r' ⟨((bj + a) / 2) % 2 ^ r.val, by
                rw [hr'_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).1
              have hlo_rk := hrk_bot r' ⟨(bj / 2) % 2 ^ r.val, by
                rw [hr'_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
              have hhi_rk := hrk_bot r' ⟨((bj + a) / 2) % 2 ^ r.val, by
                rw [hr'_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
              simp only [hr'_eq, show r.val + 1 - 1 = r.val by omega] at hlo_lt hhi_lt hlo_rk hhi_rk ⊢
              exact ⟨hlo_lt, hhi_lt, by change n - (r.val + 1) < _; rw [hlo_rk]; omega,
                     by change n - (r.val + 1) < _; rw [hhi_rk]; omega⟩
          · set j : Fin k := ⟨bi - (1 + m), by omega⟩
            have hbi_eq : bi = 1 + m + j.val := by dsimp [j]; omega
            rw [hbi_eq, hup_off j] at hget_u
            have hbj_lt : bj < 2 ^ j.val := by
              have hgetb : blks[bi]? = some (blks[bi]'hbi) := List.getElem?_eq_getElem hbi
              conv_lhs at hgetb => rw [hbi_eq]
              rw [List.getElem?_eq_getElem (by omega), hblk_up_eq j] at hgetb
              have hblen : (blks[bi]'hbi).length = 2 ^ j.val := by
                rw [← Option.some.inj hgetb, List.length_ofFn]
              omega
            have hspec := (hget_up j ⟨bj, hbj_lt⟩).2
            rw [hspec] at hget_u
            by_cases hj_last : j.val + 1 < k
            · simp only [hj_last, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              have hp0 : bj < 2 ^ (j.val + 1) := by rw [pow_succ]; omega
              have hp1 : bj + 2 ^ j.val < 2 ^ (j.val + 1) := by rw [pow_succ]; omega
              have hlo_lt := (hget_up ⟨j.val + 1, hj_last⟩ ⟨bj, hp0⟩).1
              have hhi_lt := (hget_up ⟨j.val + 1, hj_last⟩ ⟨bj + 2 ^ j.val, hp1⟩).1
              have hlo_rk := hrk_up ⟨j.val + 1, hj_last⟩ ⟨bj, hp0⟩
              have hhi_rk := hrk_up ⟨j.val + 1, hj_last⟩ ⟨bj + 2 ^ j.val, hp1⟩
              exact ⟨hlo_lt, hhi_lt, by change j.val < _; rw [hlo_rk]; dsimp only; omega,
                     by change j.val < _; rw [hhi_rk]; dsimp only; omega⟩
            · simp only [hj_last, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              set rTop : Fin m := ⟨m - 1, by omega⟩
              have hrTop_eq : rTop.val + 1 = m := by dsimp [rTop]; omega
              have hlo_lt := (hget_bot rTop ⟨((a * bj) / 2 ^ k) % 2 ^ m, by
                rw [hrTop_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).1
              have hhi_lt := (hget_bot rTop ⟨((a * (bj + 2 ^ j.val)) / 2 ^ k) % 2 ^ m, by
                rw [hrTop_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).1
              have hlo_rk := hrk_bot rTop ⟨((a * bj) / 2 ^ k) % 2 ^ m, by
                rw [hrTop_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
              have hhi_rk := hrk_bot rTop ⟨((a * (bj + 2 ^ j.val)) / 2 ^ k) % 2 ^ m, by
                rw [hrTop_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
              simp only [hrTop_eq] at hlo_lt hhi_lt hlo_rk hhi_rk
              exact ⟨hlo_lt, hhi_lt, by change j.val < _; rw [hlo_rk]; omega,
                     by change j.val < _; rw [hhi_rk]; omega⟩
    -- Step 2: Exact evaluation `evalOBDD G.bdd y = mulFixed (n - 1) n a y`.
    have heval_bot : ∀ (y : Fin n → Bool) (r : Nat) (hr : r < m),
        evalNode nodes (fixedBotOff (r + 1) + fixedState n a y (n - (r + 1))) y =
          mulFixed (n - 1) n a y := by
      intro y r
      induction r with
      | zero =>
        intro hr
        have hst_lt : fixedState n a y (n - 1) < 2 ^ 1 := by
          simpa [show n - (n - 1) = 1 by omega] using fixedState_lt n a y (n - 1)
        have hget := (hget_bot ⟨0, hr⟩ ⟨fixedState n a y (n - 1), hst_lt⟩).2
        simp only [Nat.zero_add, ↓reduceDIte] at hget
        rw [evalNode_branch hwo.nodes_wo hget y, fixedState_final_bit hn a y]
        cases hy : y ⟨n - 1, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases h1 : fixedState n a y (n - 1) % 2 = 1
          · simp only [h1, ↓reduceIte]; exact evalNode_sink nodes 1 true hget_sink1 y
          · simp only [h1, ↓reduceIte]; exact evalNode_sink nodes 0 false hget_sink0 y
        · simp only [↓reduceIte]
          by_cases h1 : (fixedState n a y (n - 1) + a) % 2 = 1
          · simp only [h1, ↓reduceIte]; exact evalNode_sink nodes 1 true hget_sink1 y
          · simp only [h1, ↓reduceIte]; exact evalNode_sink nodes 0 false hget_sink0 y
      | succ r' ih =>
        intro hr
        set d := r' + 2
        have hst_lt : fixedState n a y (n - d) < 2 ^ d := by
          have : n - (n - d) = d := by omega
          simpa [this] using fixedState_lt n a y (n - d)
        have hget := (hget_bot ⟨r' + 1, hr⟩ ⟨fixedState n a y (n - d), hst_lt⟩).2
        have hne1 : r' + 1 + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceDIte, show r' + 1 + 1 - 1 = r' + 1 by omega] at hget
        rw [evalNode_branch hwo.nodes_wo hget y]
        have hstep_raw := fixedState_succ a y (i := n - d) (by omega)
        have hstep : fixedState n a y (n - (r' + 1)) =
            ((fixedState n a y (n - d) + if y ⟨n - d, by omega⟩ then a else 0) / 2) %
              2 ^ (r' + 1) := by
          simpa only [show n - d + 1 = n - (r' + 1) by omega,
                      show n - (n - (r' + 1)) = r' + 1 by omega] using hstep_raw
        have hih := ih (by omega)
        cases hy : y ⟨n - d, by omega⟩
        · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep ⊢
          rw [← hstep]; exact hih
        · simp only [hy, ↓reduceIte] at hstep ⊢
          rw [← hstep]; exact hih
    have heval_up : ∀ (y : Fin n → Bool) (rem : Nat) (j : Nat) (hj : j < k),
        k - j ≤ rem →
        evalNode nodes (fixedUpOff n k j + prefixBits y j) y = mulFixed (n - 1) n a y := by
      intro y rem
      induction rem with
      | zero => intro j hj hle; omega
      | succ rem' ih =>
        intro j hj hle
        have hp_lt : prefixBits y j < 2 ^ j := prefixBits_lt y (by omega)
        have hget := (hget_up ⟨j, hj⟩ ⟨prefixBits y j, hp_lt⟩).2
        by_cases hlast : j + 1 < k
        · simp only [hlast, ↓reduceDIte] at hget
          rw [evalNode_branch hwo.nodes_wo hget y]
          have hp_next := prefixBits_succ y (i := j) (by omega)
          cases hy : y ⟨j, by omega⟩
          · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp_next ⊢
            rw [← hp_next]; exact ih (j + 1) hlast (by omega)
          · simp only [hy, ↓reduceIte] at hp_next ⊢
            rw [← hp_next]; exact ih (j + 1) hlast (by omega)
        · simp only [hlast, ↓reduceDIte] at hget
          rw [evalNode_branch hwo.nodes_wo hget y]
          have hjk : j + 1 = k := by omega
          have hp_next := prefixBits_succ y (i := j) (by omega)
          rw [hjk] at hp_next
          have hbot_top := heval_bot y (m - 1) (by omega)
          have htop1 : m - 1 + 1 = m := by omega
          have htop2 : n - m = k := by omega
          rw [htop1, htop2] at hbot_top
          cases hy : y ⟨j, by omega⟩
          · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp_next ⊢
            rw [← hp_next]; exact hbot_top
          · simp only [hy, ↓reduceIte] at hp_next ⊢
            rw [← hp_next]; exact hbot_top
    -- Step 3: Exact size bound `2 ^ k + 2 ^ (m + 1) - 1 ≤ 3 * 2 ^ ((n + 1) / 2)`.
    have hsz : nodes.length ≤ 3 * 2 ^ ((n + 1) / 2) := by
      change nodes.length ≤ 3 * 2 ^ k
      rw [hflat]
      have hm_le_k : m ≤ k := by omega
      have hpow : 2 ^ (m + 1) ≤ 2 * 2 ^ k := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hm_le_k)
      omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [fixedMulOBDD, h2, blks, nodes, k] using hwo
    · intro y
      have hroot := heval_up y k 0 hk1 (by omega)
      simp only [prefixBits_zero, Nat.add_zero] at hroot
      simpa [fixedMulOBDD, h2, evalOBDD, blks, nodes, k] using hroot
    · simpa [fixedMulOBDD, h2, OBDD.size, blks, nodes, k] using hsz
  · -- Small case `n = 1`: 3-node OBDD (`size = 3 ≤ 6 = 3 * 2 ^ 1`).
    have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨?_, ?_, ?_⟩
    · simp only [fixedMulOBDD, show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
      refine ⟨by simp, ?_⟩
      intro u hu v lo hi hnd
      match u with
      | 0 => simp at hnd
      | 1 => simp at hnd
      | 2 =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, BDDNode.branch.injEq] at hnd
        rcases hnd with ⟨rfl, rfl, rfl⟩
        refine ⟨by simp, by split_ifs <;> simp, ?_, ?_⟩
        · simp [idxRank, nodeRank]
        · split_ifs <;> simp [idxRank, nodeRank]
      | _ + 3 => simp at hu
    · intro y
      simp only [fixedMulOBDD, show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
      unfold evalOBDD evalNode evalNodeFuel mulFixed bitsToNat
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero]
      rw [natBit_eq_decide]
      cases hy : y 0
      · simp [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, hy, evalNodeFuel]
      · by_cases hodd : a % 2 = 1 <;>
          simp [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, hy, hodd, evalNodeFuel]
    · simp [fixedMulOBDD, OBDD.size]

/-! ## Section 4: Direct Constructive `Theorem 2` (`MUL_{n-1,n}` Upper Bound, `[W05-E5]`) -/

/-- Exact starting index of bottom block `d` (`1 ≤ d ≤ n - k`) in `mulOBDD`:
`2 + (4 ^ d - 4) / 3`. -/
def mulBotOff (d : Nat) : Nat :=
  2 + (4 ^ d - 4) / 3

/-- Exact starting index of upper level `j` (`0 ≤ j < n + k`) in `mulOBDD`:
`mulBotOff (n - k + 1) + (2 ^ j - 1)`. -/
def mulUpOff (n k j : Nat) : Nat :=
  mulBotOff (n - k + 1) + (2 ^ j - 1)

/-- Explicit block list for `mulOBDD` when `2 ≤ n` (`k = (n + 2) / 3`, so `1 ≤ k < n`):
- Block `0`: `[.sink false, .sink true]` (length `2`).
- Blocks `1 .. (n - k)`: bottom level `n + (n - d)` (`d = 1 .. n - k`), `4 ^ d` nodes indexed by
  `idx = xlo * 2 ^ d + s` (`xlo, s < 2 ^ d`), testing variable `y_{n - d}` (`⟨2 * n - d, _⟩`).
- Blocks `(n - k + 1) .. (n - k + n + k)`: upper level `j = 0 .. n + k - 1`, `2 ^ j` nodes
  testing variable `⟨j, _⟩`. -/
def mulBlocks (n : Nat) (hn2 : 2 ≤ n) : List (List (BDDNode (2 * n))) :=
  let k := (n + 2) / 3
  let m := n - k
  let sinks : List (BDDNode (2 * n)) := [.sink false, .sink true]
  let botBlocks : List (List (BDDNode (2 * n))) :=
    List.ofFn fun r : Fin m =>
      let d := r.val + 1
      let v : Fin (2 * n) := ⟨2 * n - d, by omega⟩
      List.ofFn fun idx : Fin (4 ^ d) =>
        let xlo := idx.val / 2 ^ d
        let s := idx.val % 2 ^ d
        if hd1 : d = 1 then
          let lo := if s % 2 = 1 then 1 else 0
          let hi := if (s + xlo) % 2 = 1 then 1 else 0
          BDDNode.branch v lo hi
        else
          let d' := d - 1
          let xlo' := xlo % 2 ^ d'
          let sLo := (s / 2) % 2 ^ d'
          let sHi := ((s + xlo) / 2) % 2 ^ d'
          let lo := mulBotOff d' + (xlo' * 2 ^ d' + sLo)
          let hi := mulBotOff d' + (xlo' * 2 ^ d' + sHi)
          BDDNode.branch v lo hi
  let upBlocks : List (List (BDDNode (2 * n))) :=
    List.ofFn fun j : Fin (n + k) =>
      let v : Fin (2 * n) := ⟨j.val, by omega⟩
      List.ofFn fun p : Fin (2 ^ j.val) =>
        if hlast : j.val + 1 < n + k then
          let lo := mulUpOff n k (j.val + 1) + p.val
          let hi := mulUpOff n k (j.val + 1) + (p.val + 2 ^ j.val)
          BDDNode.branch v lo hi
        else
          let p0 := p.val
          let p1 := p.val + 2 ^ j.val
          let x0 := p0 % 2 ^ n
          let y0 := p0 / 2 ^ n
          let x1 := p1 % 2 ^ n
          let y1 := p1 / 2 ^ n
          let lo := mulBotOff m + ((x0 % 2 ^ m) * 2 ^ m + ((x0 * y0) / 2 ^ k) % 2 ^ m)
          let hi := mulBotOff m + ((x1 % 2 ^ m) * 2 ^ m + ((x1 * y1) / 2 ^ k) % 2 ^ m)
          BDDNode.branch v lo hi
  sinks :: (botBlocks ++ upBlocks)

/-- Direct constructive `OBDDWithOrder (2 * n)` computing `MUL_{n-1,n}` under variable ordering
`(x_0, ..., x_{n-1}, y_0, ..., y_{n-1})` (`Equiv.refl (Fin (2 * n))`) for every `n ≥ 1`. -/
def mulOBDD (n : Nat) (hn : 1 ≤ n) : OBDDWithOrder (2 * n) :=
  if h2 : 2 ≤ n then
    let k := (n + 2) / 3
    ⟨Equiv.refl (Fin (2 * n)), ⟨(mulBlocks n h2).flatten, mulUpOff n k 0⟩⟩
  else
    -- `n = 1`: `MUL_{0, 1}(x_0, y_0) = x_0 ∧ y_0`, explicit 4-node OBDD.
    ⟨Equiv.refl (Fin (2 * n)),
      ⟨[.sink false, .sink true,
        .branch ⟨1, by omega⟩ 0 1,
        .branch ⟨0, by omega⟩ 0 2], 3⟩⟩

/-- Exact block offset and total size identities for `mulBlocks`. -/
theorem mulBlocks_offsets (n : Nat) (hn2 : 2 ≤ n) :
    let k := (n + 2) / 3
    let m := n - k
    let blks := mulBlocks n hn2
    blks.length = 1 + m + (n + k) ∧
    3 * blks.flatten.length = 3 * 2 ^ (n + k) + 4 ^ (m + 1) - 1 ∧
    (∀ r : Fin m, blockOff blks (1 + r.val) = mulBotOff (r.val + 1)) ∧
    (∀ j : Fin (n + k), blockOff blks (1 + m + j.val) = mulUpOff n k j.val) := by
  intro k m blks
  have hm1 : 1 ≤ m := by omega
  have hblks_lens : blks.map List.length =
      2 :: ((List.ofFn fun r : Fin m => 4 ^ (r.val + 1)) ++
            (List.ofFn fun j : Fin (n + k) => 2 ^ j.val)) := by
    unfold blks mulBlocks
    simp [List.map_append, List.map_ofFn, Function.comp_def, List.length_ofFn]
    rfl
  have hlen : blks.length = 1 + m + (n + k) := by
    have := congrArg List.length hblks_lens
    simp at this; omega
  have hflat : 3 * blks.flatten.length = 3 * 2 ^ (n + k) + 4 ^ (m + 1) - 1 := by
    rw [flatten_length_eq_sum_lengths, hblks_lens, List.sum_cons, List.sum_append,
        Nat.mul_add, Nat.mul_add, three_mul_sum_range_four_pow_succ m,
        sum_range_two_pow (n + k)]
    have h1 : 1 ≤ 2 ^ (n + k) := Nat.one_le_two_pow
    have h4 : 4 ≤ 4 ^ (m + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    omega
  have hbot_off : ∀ r : Fin m, blockOff blks (1 + r.val) = mulBotOff (r.val + 1) := by
    intro r
    unfold blockOff
    rw [List.map_take, hblks_lens]
    have htake : (2 :: ((List.ofFn fun i : Fin m => 4 ^ (i.val + 1)) ++
        List.ofFn fun j : Fin (n + k) => 2 ^ j.val)).take (1 + r.val) =
        2 :: (List.ofFn fun i : Fin r.val => 4 ^ (i.val + 1)) := by
      rw [show 1 + r.val = r.val + 1 by omega, List.take_succ_cons]
      congr 1
      rw [List.take_append_of_le_length (by rw [List.length_ofFn]; exact Nat.le_of_lt r.isLt)]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [htake, List.sum_cons, sum_range_four_pow_succ r.val]
    rfl
  have hup_off : ∀ j : Fin (n + k), blockOff blks (1 + m + j.val) = mulUpOff n k j.val := by
    intro j
    unfold blockOff
    rw [List.map_take, hblks_lens]
    have htake : (2 :: ((List.ofFn fun i : Fin m => 4 ^ (i.val + 1)) ++
        List.ofFn fun i : Fin (n + k) => 2 ^ i.val)).take (1 + m + j.val) =
        2 :: ((List.ofFn fun i : Fin m => 4 ^ (i.val + 1)) ++
              (List.ofFn fun i : Fin j.val => 2 ^ i.val)) := by
      rw [show 1 + m + j.val = (m + j.val) + 1 by omega, List.take_succ_cons]
      congr 1
      have hlm : (List.ofFn fun i : Fin m => 4 ^ (i.val + 1)).length = m := List.length_ofFn
      rw [List.take_append, hlm, List.take_of_length_le (by omega),
          show m + j.val - m = j.val by omega]
      congr 1
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [htake, List.sum_cons, List.sum_append, sum_range_four_pow_succ m, sum_range_two_pow j.val]
    unfold mulUpOff mulBotOff
    rw [show n - k = m from rfl, ← Nat.add_assoc]
  exact ⟨hlen, hflat, hbot_off, hup_off⟩

/-- Pure-`Nat` cubed bound `(3 * S) ^ 3 ≤ 343 * 2 ^ (4 * n)` whenever
`3 * S ≤ 3 * 2 ^ (n + k) + 4 ^ (n - k + 1)` with `k = (n + 2) / 3` and `2 ≤ n`. -/
theorem cubed_size_bound_aux {n S : Nat} (hn2 : 2 ≤ n)
    (hS : 3 * S ≤ 3 * 2 ^ (n + (n + 2) / 3) + 4 ^ (n - (n + 2) / 3 + 1)) :
    27 * S ^ 3 ≤ 343 * 2 ^ (4 * n) := by
  set k := (n + 2) / 3
  set τ := 3 * k - n
  have hτ_lt : τ < 3 := by omega
  have hn_eq : n + τ = 3 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have h4pow : 4 ^ (n - k + 1) = 4 * 2 ^ (4 * k - 2 * τ) := by
    have h4 : 4 ^ (n - k + 1) = 4 * 4 ^ (n - k) := by rw [pow_succ, Nat.mul_comm]
    have h2 : 4 ^ (n - k) = 2 ^ (2 * (n - k)) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [h4, h2]
    congr 2; omega
  have h2pow : 2 ^ (n + k) = 2 ^ τ * 2 ^ (4 * k - 2 * τ) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hS_fac : 3 * S ≤ (3 * 2 ^ τ + 4) * 2 ^ (4 * k - 2 * τ) := by
    have hR : 3 * 2 ^ (n + k) + 4 ^ (n - k + 1) = (3 * 2 ^ τ + 4) * 2 ^ (4 * k - 2 * τ) := by
      rw [h2pow, h4pow]; ring
    linarith
  have hcube_coeff : (3 * 2 ^ τ + 4) ^ 3 ≤ 343 * 2 ^ (2 * τ) := by
    match hτ : τ with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  have h27 : 27 * S ^ 3 = (3 * S) ^ 3 := by ring
  rw [h27]
  calc (3 * S) ^ 3
      ≤ ((3 * 2 ^ τ + 4) * 2 ^ (4 * k - 2 * τ)) ^ 3 := Nat.pow_le_pow_left hS_fac 3
    _ = (3 * 2 ^ τ + 4) ^ 3 * (2 ^ (4 * k - 2 * τ)) ^ 3 := Nat.mul_pow _ _ 3
    _ ≤ (343 * 2 ^ (2 * τ)) * (2 ^ (4 * k - 2 * τ)) ^ 3 := Nat.mul_le_mul_right _ hcube_coeff
    _ = 343 * (2 ^ (2 * τ) * 2 ^ (3 * (4 * k - 2 * τ))) := by
        rw [← Nat.pow_mul, Nat.mul_comm (4 * k - 2 * τ) 3]; ring
    _ = 343 * 2 ^ (4 * n) := by
        rw [← Nat.pow_add]; congr 2; omega

/-- Helper: `xlo * 2 ^ d + s < 4 ^ d` whenever `xlo < 2 ^ d` and `s < 2 ^ d`, with exact
quotient/remainder recovery. -/
theorem pair_idx_lt_four_pow {d xlo s : Nat} (hx : xlo < 2 ^ d) (hs : s < 2 ^ d) :
    xlo * 2 ^ d + s < 4 ^ d ∧ (xlo * 2 ^ d + s) / 2 ^ d = xlo ∧ (xlo * 2 ^ d + s) % 2 ^ d = s := by
  have h4 : 4 ^ d = 2 ^ d * 2 ^ d := by
    rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
  have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hlt : xlo * 2 ^ d + s < 4 ^ d := by
    rw [h4]
    have h1 : xlo * 2 ^ d + s < (xlo + 1) * 2 ^ d := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (xlo + 1) * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ hx
    omega
  refine ⟨hlt, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]

/-- **Woelfel (`2005`) `Theorem 2` (Zero-Black-Box Constructive `MUL_{n-1,n}` OBDD Upper Bound):**
For every `n ≥ 1`, `mulOBDD n hn` is a strictly `WellOrdered` OBDD under `Equiv.refl (Fin (2 * n))`
computing `MUL_{n-1,n}` whose size satisfies `27 * G.bdd.size ^ 3 ≤ 343 * 2 ^ (4 * n)`
(i.e. `G.bdd.size ≤ (7 / 3) * 2 ^ (4 * n / 3)`). -/
theorem woelfel05_theorem2_mul_obdd_ub {n : Nat} (hn : 1 ≤ n) :
    let G := mulOBDD n hn
    WellOrdered G.order G.bdd ∧
    (∀ z : Fin (2 * n) → Bool, evalOBDD G.bdd z = mulBit (n - 1) n z) ∧
    27 * G.bdd.size ^ 3 ≤ 343 * 2 ^ (4 * n) := by
  by_cases h2 : 2 ≤ n
  · set k := (n + 2) / 3
    set m := n - k
    have hk1 : 1 ≤ k := by omega
    have hm1 : 1 ≤ m := by omega
    set blks := mulBlocks n h2
    set nodes := blks.flatten
    obtain ⟨hlen, hflat, hbot_off, hup_off⟩ := mulBlocks_offsets n h2
    change blks.length = 1 + m + (n + k) at hlen
    change 3 * nodes.length = 3 * 2 ^ (n + k) + 4 ^ (m + 1) - 1 at hflat
    change ∀ r : Fin m, blockOff blks (1 + r.val) = mulBotOff (r.val + 1) at hbot_off
    change ∀ j : Fin (n + k), blockOff blks (1 + m + j.val) = mulUpOff n k j.val at hup_off
    have hget_sink0 : nodes[0]? = some (.sink false) := by
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks 0 (by omega) 0 (by simp [blks, mulBlocks])
      simp only [blockOff_zero, Nat.zero_add] at hlt hget
      rw [List.getElem?_eq_getElem hlt, hget]; rfl
    have hget_sink1 : nodes[1]? = some (.sink true) := by
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks 0 (by omega) 1 (by simp [blks, mulBlocks])
      simp only [blockOff_zero, Nat.zero_add] at hlt hget
      rw [List.getElem?_eq_getElem hlt, hget]; rfl
    have hblk_bot_eq : ∀ r : Fin m, blks[1 + r.val]'(by omega) =
        List.ofFn fun idx' : Fin (4 ^ (r.val + 1)) =>
          let d := r.val + 1
          let xlo := idx'.val / 2 ^ d
          let s := idx'.val % 2 ^ d
          if hd1 : d = 1 then
            BDDNode.branch ⟨2 * n - d, by omega⟩
              (if s % 2 = 1 then 1 else 0) (if (s + xlo) % 2 = 1 then 1 else 0)
          else
            let d' := d - 1
            BDDNode.branch ⟨2 * n - d, by omega⟩
              (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + (s / 2) % 2 ^ d'))
              (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + ((s + xlo) / 2) % 2 ^ d')) := by
      intro r
      have hr1 : 1 + r.val = r.val + 1 := by omega
      have hget? : blks[1 + r.val]? = some (blks[1 + r.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      conv_lhs at hget? => rw [hr1]
      have hcalc : blks[r.val + 1]? = some (
          List.ofFn fun idx' : Fin (4 ^ (r.val + 1)) =>
            let d := r.val + 1
            let xlo := idx'.val / 2 ^ d
            let s := idx'.val % 2 ^ d
            if hd1 : d = 1 then
              BDDNode.branch ⟨2 * n - d, by omega⟩
                (if s % 2 = 1 then 1 else 0) (if (s + xlo) % 2 = 1 then 1 else 0)
            else
              let d' := d - 1
              BDDNode.branch ⟨2 * n - d, by omega⟩
                (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + (s / 2) % 2 ^ d'))
                (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + ((s + xlo) / 2) % 2 ^ d'))) := by
        unfold blks mulBlocks
        rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_ofFn]; exact r.isLt),
            List.getElem?_ofFn, dite_eq_left r.isLt]
      rw [hcalc] at hget?
      exact (Option.some.inj hget?).symm
    have hblk_up_eq : ∀ j : Fin (n + k), blks[1 + m + j.val]'(by omega) =
        List.ofFn fun p' : Fin (2 ^ j.val) =>
          if hlast : j.val + 1 < n + k then
            BDDNode.branch ⟨j.val, by omega⟩
              (mulUpOff n k (j.val + 1) + p'.val)
              (mulUpOff n k (j.val + 1) + (p'.val + 2 ^ j.val))
          else
            let x0 := p'.val % 2 ^ n
            let y0 := p'.val / 2 ^ n
            let x1 := (p'.val + 2 ^ j.val) % 2 ^ n
            let y1 := (p'.val + 2 ^ j.val) / 2 ^ n
            BDDNode.branch ⟨j.val, by omega⟩
              (mulBotOff m + ((x0 % 2 ^ m) * 2 ^ m + ((x0 * y0) / 2 ^ k) % 2 ^ m))
              (mulBotOff m + ((x1 % 2 ^ m) * 2 ^ m + ((x1 * y1) / 2 ^ k) % 2 ^ m)) := by
      intro j
      have hj1 : 1 + m + j.val = (m + j.val) + 1 := by omega
      have hget? : blks[1 + m + j.val]? = some (blks[1 + m + j.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      conv_lhs at hget? => rw [hj1]
      have hcalc : blks[(m + j.val) + 1]? = some (
          List.ofFn fun p' : Fin (2 ^ j.val) =>
            if hlast : j.val + 1 < n + k then
              BDDNode.branch ⟨j.val, by omega⟩
                (mulUpOff n k (j.val + 1) + p'.val)
                (mulUpOff n k (j.val + 1) + (p'.val + 2 ^ j.val))
            else
              let x0 := p'.val % 2 ^ n
              let y0 := p'.val / 2 ^ n
              let x1 := (p'.val + 2 ^ j.val) % 2 ^ n
              let y1 := (p'.val + 2 ^ j.val) / 2 ^ n
              BDDNode.branch ⟨j.val, by omega⟩
                (mulBotOff m + ((x0 % 2 ^ m) * 2 ^ m + ((x0 * y0) / 2 ^ k) % 2 ^ m))
                (mulBotOff m + ((x1 % 2 ^ m) * 2 ^ m + ((x1 * y1) / 2 ^ k) % 2 ^ m))) := by
        unfold blks mulBlocks
        rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_ofFn]; exact Nat.le_add_right m j.val),
            List.length_ofFn, show m + j.val - (n - (n + 2) / 3) = j.val by omega,
            List.getElem?_ofFn, dite_eq_left j.isLt]
      rw [hcalc] at hget?
      exact (Option.some.inj hget?).symm
    have hget_bot : ∀ (r : Fin m) (idx : Fin (4 ^ (r.val + 1))),
        let d := r.val + 1
        let xlo := idx.val / 2 ^ d
        let s := idx.val % 2 ^ d
        mulBotOff d + idx.val < nodes.length ∧
        nodes[mulBotOff d + idx.val]? = some (
          if hd1 : d = 1 then
            BDDNode.branch ⟨2 * n - d, by omega⟩
              (if s % 2 = 1 then 1 else 0) (if (s + xlo) % 2 = 1 then 1 else 0)
          else
            let d' := d - 1
            BDDNode.branch ⟨2 * n - d, by omega⟩
              (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + (s / 2) % 2 ^ d'))
              (mulBotOff d' + ((xlo % 2 ^ d') * 2 ^ d' + ((s + xlo) / 2) % 2 ^ d'))) := by
      intro r idx
      have hi_lt : idx.val < (blks[1 + r.val]'(by omega)).length := by
        rw [hblk_bot_eq r, List.length_ofFn]; exact idx.isLt
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks (1 + r.val) (by omega) idx.val hi_lt
      have hget? : nodes[blockOff blks (1 + r.val) + idx.val]? =
          some ((blks[1 + r.val]'(by omega))[idx.val]'hi_lt) := by
        rw [List.getElem?_eq_getElem hlt, hget]
      rw [hbot_off r] at hlt hget?
      refine ⟨hlt, ?_⟩
      rw [hget?]
      simp [hblk_bot_eq r]
    have hget_up : ∀ (j : Fin (n + k)) (p : Fin (2 ^ j.val)),
        mulUpOff n k j.val + p.val < nodes.length ∧
        nodes[mulUpOff n k j.val + p.val]? = some (
          if hlast : j.val + 1 < n + k then
            BDDNode.branch ⟨j.val, by omega⟩
              (mulUpOff n k (j.val + 1) + p.val)
              (mulUpOff n k (j.val + 1) + (p.val + 2 ^ j.val))
          else
            let x0 := p.val % 2 ^ n
            let y0 := p.val / 2 ^ n
            let x1 := (p.val + 2 ^ j.val) % 2 ^ n
            let y1 := (p.val + 2 ^ j.val) / 2 ^ n
            BDDNode.branch ⟨j.val, by omega⟩
              (mulBotOff m + ((x0 % 2 ^ m) * 2 ^ m + ((x0 * y0) / 2 ^ k) % 2 ^ m))
              (mulBotOff m + ((x1 % 2 ^ m) * 2 ^ m + ((x1 * y1) / 2 ^ k) % 2 ^ m))) := by
      intro j p
      have hp_lt : p.val < (blks[1 + m + j.val]'(by omega)).length := by
        rw [hblk_up_eq j, List.length_ofFn]; exact p.isLt
      obtain ⟨hlt, hget⟩ := flatten_getElem_of_block blks (1 + m + j.val) (by omega) p.val hp_lt
      have hget? : nodes[blockOff blks (1 + m + j.val) + p.val]? =
          some ((blks[1 + m + j.val]'(by omega))[p.val]'hp_lt) := by
        rw [List.getElem?_eq_getElem hlt, hget]
      rw [hup_off j] at hlt hget?
      refine ⟨hlt, ?_⟩
      rw [hget?]
      simp [hblk_up_eq j]
    have hrk_sink0 : idxRank (Equiv.refl (Fin (2 * n))) nodes 0 = 2 * n := by
      unfold idxRank; rw [hget_sink0]; rfl
    have hrk_sink1 : idxRank (Equiv.refl (Fin (2 * n))) nodes 1 = 2 * n := by
      unfold idxRank; rw [hget_sink1]; rfl
    have hrk_bot : ∀ (r : Fin m) (idx : Fin (4 ^ (r.val + 1))),
        idxRank (Equiv.refl (Fin (2 * n))) nodes (mulBotOff (r.val + 1) + idx.val) =
          2 * n - (r.val + 1) := by
      intro r idx; unfold idxRank; rw [(hget_bot r idx).2]; split_ifs <;> rfl
    have hrk_up : ∀ (j : Fin (n + k)) (p : Fin (2 ^ j.val)),
        idxRank (Equiv.refl (Fin (2 * n))) nodes (mulUpOff n k j.val + p.val) = j.val := by
      intro j p; unfold idxRank; rw [(hget_up j p).2]; split_ifs <;> rfl
    -- Step 1: `WellOrdered (Equiv.refl (Fin (2 * n)))`.
    have hwo : WellOrdered (Equiv.refl (Fin (2 * n))) ⟨nodes, mulUpOff n k 0⟩ := by
      refine ⟨?_, ?_⟩
      · have := (hget_up ⟨0, by omega⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
        simpa using this
      · intro u hu v lo hi hnd
        obtain ⟨bi, hbi, bj, hbj, rfl⟩ := exists_block_of_lt_flatten blks u hu
        have hget_u : nodes[blockOff blks bi + bj]? = some (.branch v lo hi) := by
          rw [List.getElem?_eq_getElem hu, hnd]
        by_cases hbi0 : bi = 0
        · subst hbi0
          simp only [blockOff_zero, Nat.zero_add] at hget_u
          have hbj2 : bj < 2 := by simpa [blks, mulBlocks] using hbj
          match bj with
          | 0 => rw [hget_sink0] at hget_u; cases hget_u
          | 1 => rw [hget_sink1] at hget_u; cases hget_u
          | _ + 2 => omega
        · by_cases hbot : bi < 1 + m
          · set r : Fin m := ⟨bi - 1, by omega⟩
            have hbi_eq : bi = 1 + r.val := by dsimp [r]; omega
            rw [hbi_eq, hbot_off r] at hget_u
            have hbj_lt : bj < 4 ^ (r.val + 1) := by
              have hgetb : blks[bi]? = some (blks[bi]'hbi) := List.getElem?_eq_getElem hbi
              conv_lhs at hgetb => rw [hbi_eq]
              rw [List.getElem?_eq_getElem (by omega), hblk_bot_eq r] at hgetb
              have hblen : (blks[bi]'hbi).length = 4 ^ (r.val + 1) := by
                rw [← Option.some.inj hgetb, List.length_ofFn]
              omega
            have hspec := (hget_bot r ⟨bj, hbj_lt⟩).2
            rw [hspec] at hget_u
            by_cases hr0 : r.val + 1 = 1
            · simp only [hr0, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              have h0lt : 0 < nodes.length := by
                have := (hget_bot ⟨0, hm1⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
                unfold mulBotOff at this; omega
              have h1lt : 1 < nodes.length := by
                have := (hget_bot ⟨0, hm1⟩ ⟨0, Nat.pow_pos (by decide)⟩).1
                unfold mulBotOff at this; omega
              refine ⟨by split_ifs <;> assumption, by split_ifs <;> assumption, ?_, ?_⟩
              · change 2 * n - 1 < _; split_ifs <;> [rw [hrk_sink1]; rw [hrk_sink0]] <;> omega
              · change 2 * n - 1 < _; split_ifs <;> [rw [hrk_sink1]; rw [hrk_sink0]] <;> omega
            · simp only [hr0, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              set r' : Fin m := ⟨r.val - 1, by omega⟩
              have hr'_eq : r'.val + 1 = r.val := by dsimp [r']; omega
              let xlo := bj / 2 ^ (r.val + 1)
              let s := bj % 2 ^ (r.val + 1)
              have hlo_idx := (pair_idx_lt_four_pow
                (Nat.mod_lt xlo (Nat.pow_pos (by decide : 0 < 2) (n := r.val)))
                (Nat.mod_lt (s / 2) (Nat.pow_pos (by decide : 0 < 2) (n := r.val)))).1
              have hhi_idx := (pair_idx_lt_four_pow
                (Nat.mod_lt xlo (Nat.pow_pos (by decide : 0 < 2) (n := r.val)))
                (Nat.mod_lt ((s + xlo) / 2) (Nat.pow_pos (by decide : 0 < 2) (n := r.val)))).1
              have hlo_lt := (hget_bot r' ⟨_, by rw [hr'_eq]; exact hlo_idx⟩).1
              have hhi_lt := (hget_bot r' ⟨_, by rw [hr'_eq]; exact hhi_idx⟩).1
              have hlo_rk := hrk_bot r' ⟨_, by rw [hr'_eq]; exact hlo_idx⟩
              have hhi_rk := hrk_bot r' ⟨_, by rw [hr'_eq]; exact hhi_idx⟩
              simp only [hr'_eq, show r.val + 1 - 1 = r.val by omega] at hlo_lt hhi_lt hlo_rk hhi_rk ⊢
              exact ⟨hlo_lt, hhi_lt, by change 2 * n - (r.val + 1) < _; rw [hlo_rk]; omega,
                     by change 2 * n - (r.val + 1) < _; rw [hhi_rk]; omega⟩
          · set j : Fin (n + k) := ⟨bi - (1 + m), by omega⟩
            have hbi_eq : bi = 1 + m + j.val := by dsimp [j]; omega
            rw [hbi_eq, hup_off j] at hget_u
            have hbj_lt : bj < 2 ^ j.val := by
              have hgetb : blks[bi]? = some (blks[bi]'hbi) := List.getElem?_eq_getElem hbi
              conv_lhs at hgetb => rw [hbi_eq]
              rw [List.getElem?_eq_getElem (by omega), hblk_up_eq j] at hgetb
              have hblen : (blks[bi]'hbi).length = 2 ^ j.val := by
                rw [← Option.some.inj hgetb, List.length_ofFn]
              omega
            have hspec := (hget_up j ⟨bj, hbj_lt⟩).2
            rw [hspec] at hget_u
            by_cases hj_last : j.val + 1 < n + k
            · simp only [hj_last, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              have hp0 : bj < 2 ^ (j.val + 1) := by rw [pow_succ]; omega
              have hp1 : bj + 2 ^ j.val < 2 ^ (j.val + 1) := by rw [pow_succ]; omega
              have hlo_lt := (hget_up ⟨j.val + 1, hj_last⟩ ⟨bj, hp0⟩).1
              have hhi_lt := (hget_up ⟨j.val + 1, hj_last⟩ ⟨bj + 2 ^ j.val, hp1⟩).1
              have hlo_rk := hrk_up ⟨j.val + 1, hj_last⟩ ⟨bj, hp0⟩
              have hhi_rk := hrk_up ⟨j.val + 1, hj_last⟩ ⟨bj + 2 ^ j.val, hp1⟩
              exact ⟨hlo_lt, hhi_lt, by change j.val < _; rw [hlo_rk]; dsimp only; omega,
                     by change j.val < _; rw [hhi_rk]; dsimp only; omega⟩
            · simp only [hj_last, ↓reduceDIte, Option.some.injEq, BDDNode.branch.injEq] at hget_u
              rcases hget_u with ⟨rfl, rfl, rfl⟩
              set rTop : Fin m := ⟨m - 1, by omega⟩
              have hrTop_eq : rTop.val + 1 = m := by dsimp [rTop]; omega
              let x0 := bj % 2 ^ n
              let y0 := bj / 2 ^ n
              let x1 := (bj + 2 ^ j.val) % 2 ^ n
              let y1 := (bj + 2 ^ j.val) / 2 ^ n
              have hlo_idx := (pair_idx_lt_four_pow
                (Nat.mod_lt x0 (Nat.pow_pos (by decide : 0 < 2) (n := m)))
                (Nat.mod_lt ((x0 * y0) / 2 ^ k) (Nat.pow_pos (by decide : 0 < 2) (n := m)))).1
              have hhi_idx := (pair_idx_lt_four_pow
                (Nat.mod_lt x1 (Nat.pow_pos (by decide : 0 < 2) (n := m)))
                (Nat.mod_lt ((x1 * y1) / 2 ^ k) (Nat.pow_pos (by decide : 0 < 2) (n := m)))).1
              have hlo_lt := (hget_bot rTop ⟨_, by rw [hrTop_eq]; exact hlo_idx⟩).1
              have hhi_lt := (hget_bot rTop ⟨_, by rw [hrTop_eq]; exact hhi_idx⟩).1
              have hlo_rk := hrk_bot rTop ⟨_, by rw [hrTop_eq]; exact hlo_idx⟩
              have hhi_rk := hrk_bot rTop ⟨_, by rw [hrTop_eq]; exact hhi_idx⟩
              simp only [hrTop_eq] at hlo_lt hhi_lt hlo_rk hhi_rk
              exact ⟨hlo_lt, hhi_lt, by change j.val < _; rw [hlo_rk]; omega,
                     by change j.val < _; rw [hhi_rk]; omega⟩
    -- Step 2: Exact evaluation `evalOBDD G.bdd z = mulBit (n - 1) n z`.
    have heval_bot : ∀ (z : Fin (2 * n) → Bool) (r : Nat) (hr : r < m),
        let x := bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩)
        let y : Fin n → Bool := fun i => z ⟨n + i.val, by omega⟩
        let d := r + 1
        let idx := (x % 2 ^ d) * 2 ^ d + fixedState n x y (n - d)
        evalNode nodes (mulBotOff d + idx) z = mulBit (n - 1) n z := by
      intro z r
      set x := bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩)
      set y : Fin n → Bool := fun i => z ⟨n + i.val, by omega⟩
      induction r with
      | zero =>
        intro hr
        dsimp only
        have hx_lt : x % 2 ^ 1 < 2 ^ 1 := Nat.mod_lt _ (by decide)
        have hs_lt : fixedState n x y (n - 1) < 2 ^ 1 := by
          simpa [show n - (n - 1) = 1 by omega] using fixedState_lt n x y (n - 1)
        obtain ⟨hidx_lt, hidx_div, hidx_mod⟩ := pair_idx_lt_four_pow hx_lt hs_lt
        have hget := (hget_bot ⟨0, hr⟩ ⟨_, hidx_lt⟩).2
        simp only [Nat.zero_add, ↓reduceDIte, hidx_div, hidx_mod] at hget
        rw [evalNode_branch hwo.nodes_wo hget z]
        have hfin : mulBit (n - 1) n z =
            decide ((fixedState n x y (n - 1) +
              if y ⟨n - 1, by omega⟩ then x % 2 ^ 1 else 0) % 2 = 1) := by
          have h := mulState_final_bit hn z
          simpa only [show n - (n - 1) = 1 by omega] using h
        rw [hfin]
        have hz_eq : z ⟨2 * n - 1, by omega⟩ = y ⟨n - 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hz_eq]
        cases hy : y ⟨n - 1, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases h1 : fixedState n x y (n - 1) % 2 = 1
          · simp only [h1, ↓reduceIte, decide_true]; exact evalNode_sink nodes 1 true hget_sink1 z
          · simp only [h1, ↓reduceIte, decide_false]; exact evalNode_sink nodes 0 false hget_sink0 z
        · simp only [↓reduceIte]
          by_cases h1 : (fixedState n x y (n - 1) + x % 2 ^ 1) % 2 = 1
          · simp only [h1, ↓reduceIte, decide_true]; exact evalNode_sink nodes 1 true hget_sink1 z
          · simp only [h1, ↓reduceIte, decide_false]; exact evalNode_sink nodes 0 false hget_sink0 z
      | succ r' ih =>
        intro hr
        dsimp only
        set d := r' + 2
        have hx_lt : x % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hs_lt : fixedState n x y (n - d) < 2 ^ d := by
          simpa [show n - (n - d) = d by omega] using fixedState_lt n x y (n - d)
        obtain ⟨hidx_lt, hidx_div, hidx_mod⟩ := pair_idx_lt_four_pow hx_lt hs_lt
        have hget := (hget_bot ⟨r' + 1, hr⟩ ⟨_, hidx_lt⟩).2
        dsimp only at hget
        have hd_eq : r' + 1 + 1 = d := by omega
        have hd_ne1 : d ≠ 1 := by omega
        simp only [hd_eq, hd_ne1, ↓reduceDIte, show d - 1 = r' + 1 by omega, hidx_div, hidx_mod] at hget
        rw [evalNode_branch hwo.nodes_wo hget z]
        obtain ⟨hx_step_raw, hs_step_raw⟩ := mulState_succ z (i := n - d) (by omega)
        have hx_step : x % 2 ^ (r' + 1) = (x % 2 ^ d) % 2 ^ (r' + 1) := by
          simpa only [show n - (n - d + 1) = r' + 1 by omega, show n - (n - d) = d by omega] using hx_step_raw
        have hs_step : fixedState n x y (n - (r' + 1)) =
            ((fixedState n x y (n - d) + if y ⟨n - d, by omega⟩ then x % 2 ^ d else 0) / 2) %
              2 ^ (r' + 1) := by
          simpa only [show n - d + 1 = n - (r' + 1) by omega,
                      show n - (n - (r' + 1)) = r' + 1 by omega,
                      show n - (n - d) = d by omega] using hs_step_raw
        have hz_eq : z ⟨2 * n - d, by omega⟩ = y ⟨n - d, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hz_eq]
        have hih := ih (by omega)
        dsimp only at hih
        cases hy : y ⟨n - d, by omega⟩
        · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs_step ⊢
          rw [← hx_step, ← hs_step]; exact hih
        · simp only [hy, ↓reduceIte] at hs_step ⊢
          rw [← hx_step, ← hs_step]; exact hih
    have heval_up : ∀ (z : Fin (2 * n) → Bool) (rem j : Nat) (hj : j < n + k),
        n + k - j ≤ rem →
        evalNode nodes (mulUpOff n k j + prefixBits z j) z = mulBit (n - 1) n z := by
      intro z rem
      induction rem with
      | zero => intro j hj hle; omega
      | succ rem' ih =>
        intro j hj hle
        have hp_lt : prefixBits z j < 2 ^ j := prefixBits_lt z (by omega)
        have hget := (hget_up ⟨j, hj⟩ ⟨prefixBits z j, hp_lt⟩).2
        by_cases hlast : j + 1 < n + k
        · simp only [hlast, ↓reduceDIte] at hget
          rw [evalNode_branch hwo.nodes_wo hget z]
          have hp_next := prefixBits_succ z (i := j) (by omega)
          cases hz : z ⟨j, by omega⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp_next ⊢
            rw [← hp_next]; exact ih (j + 1) hlast (by omega)
          · simp only [hz, ↓reduceIte] at hp_next ⊢
            rw [← hp_next]; exact ih (j + 1) hlast (by omega)
        · simp only [hlast, ↓reduceDIte] at hget
          rw [evalNode_branch hwo.nodes_wo hget z]
          have hjk : j + 1 = n + k := by omega
          have hp_next := prefixBits_succ z (i := j) (by omega)
          rw [hjk] at hp_next
          set x := bitsToNat (fun i : Fin n => z ⟨i.val, by omega⟩)
          set y : Fin n → Bool := fun i => z ⟨n + i.val, by omega⟩
          have hsplit : prefixBits z (n + k) = x + 2 ^ n * prefixBits y k := by
            have h0 := prefixBits_left_half z
            -- Induct directly from `n` to `n + k`.
            suffices haux : ∀ t, t ≤ k → prefixBits z (n + t) = x + 2 ^ n * prefixBits y t by
              exact haux k (Nat.le_refl k)
            intro t
            induction t with
            | zero => intro _; simpa [x] using h0
            | succ t' iht =>
              intro ht
              rw [show n + (t' + 1) = (n + t') + 1 by omega, prefixBits_succ z (by omega),
                  iht (by omega), prefixBits_succ y (by omega), Nat.mul_add]
              have hbit : z ⟨n + t', by omega⟩ = y ⟨t', by omega⟩ := rfl
              rw [hbit]
              cases y ⟨t', by omega⟩
              · simp
              · simp only [↓reduceIte, Nat.pow_add]; ring
          have hx_lt_2n : x < 2 ^ n := bitsToNat_lt _
          have hP_mod : prefixBits z (n + k) % 2 ^ n = x := by
            rw [hsplit, Nat.add_comm, Nat.mul_comm (2 ^ n), Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hx_lt_2n]
          have hP_div : prefixBits z (n + k) / 2 ^ n = prefixBits y k := by
            rw [hsplit, Nat.mul_comm (2 ^ n), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt hx_lt_2n, Nat.zero_add]
          have hbot_top := heval_bot z (m - 1) (by omega)
          have htop1 : m - 1 + 1 = m := by omega
          have htop2 : n - m = k := by omega
          dsimp only at hbot_top
          rw [htop1, htop2] at hbot_top
          cases hz : z ⟨j, by omega⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp_next ⊢
            rw [← hp_next, hP_mod, hP_div]
            exact hbot_top
          · simp only [hz, ↓reduceIte] at hp_next ⊢
            rw [← hp_next, hP_mod, hP_div]
            exact hbot_top
    -- Step 3: Exact cubed size bound `27 * nodes.length ^ 3 ≤ 343 * 2 ^ (4 * n)`.
    have hcube : 27 * nodes.length ^ 3 ≤ 343 * 2 ^ (4 * n) :=
      cubed_size_bound_aux h2 (by
        change 3 * nodes.length ≤ 3 * 2 ^ (n + k) + 4 ^ (m + 1)
        rw [hflat]; exact Nat.sub_le _ _)
    refine ⟨?_, ?_, ?_⟩
    · simpa [mulOBDD, h2, blks, nodes, k] using hwo
    · intro z
      have hroot := heval_up z (n + k) 0 (by omega) (by omega)
      simp only [prefixBits_zero, Nat.add_zero] at hroot
      simpa [mulOBDD, h2, evalOBDD, blks, nodes, k] using hroot
    · simpa [mulOBDD, h2, OBDD.size, blks, nodes, k] using hcube
  · -- Small case `n = 1`: explicit 4-node OBDD (`27 * 64 = 1728 ≤ 5488 = 343 * 16`).
    have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨?_, ?_, ?_⟩
    · simp only [mulOBDD, show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
      refine ⟨by simp, ?_⟩
      intro u hu v lo hi hnd
      match u with
      | 0 => simp at hnd
      | 1 => simp at hnd
      | 2 =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, BDDNode.branch.injEq] at hnd
        rcases hnd with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp, by simp, by simp [idxRank, nodeRank], by simp [idxRank, nodeRank]⟩
      | 3 =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, BDDNode.branch.injEq] at hnd
        rcases hnd with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp, by simp, by simp [idxRank, nodeRank], by simp [idxRank, nodeRank]⟩
      | _ + 4 => simp at hu
    · intro z
      simp only [mulOBDD, show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
      unfold evalOBDD evalNode evalNodeFuel mulBit bitsToNat
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero]
      cases hz0 : z 0 <;> cases hz1 : z 1 <;>
        simp [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
              show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
              hz0, hz1, evalNodeFuel, natBit]
    · simp [mulOBDD, show ¬ (2 ≤ 1) by omega, OBDD.size]

end PNP.Woelfel05MulOBDDUpperBoundTheorem
