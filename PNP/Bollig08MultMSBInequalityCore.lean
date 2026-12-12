/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Bryant86OrderingSeparationTheorem

/-!
# Bollig (`2008`) Multiplication-MSB Arithmetic, Constant-Multiplicand Collapse, & Division Bounds

This module develops the arithmetic and OBDD foundations for Beate Bollig, *"On the OBDD
complexity of the most significant bit of integer multiplication"*, *TAMC 2008*, LNCS Vol. 4978,
pp. 306–317 (`doi:10.1007/978-3-540-79228-4_27`) / *Theoretical Computer Science*
412(18):1686–1695, 2011 (`doi:10.1016/j.tcs.2010.12.043`) / *ECCC TR08-056*.

## Main Components

1. **Binary Integer Encoding, `mulBit`, `mulMSB`, & Odd-to-Even LSB Restriction (`[BOLLIG08-E5]`):**
   - Little-endian bit-vector valuation `natOfBits`, exact bit extraction `bitsOfNat`, monotonicity,
     bit-window splitting `natOfBits_add`, and carry-free two's-complement representation with a
     pinned lowest `1`-bit (`natOfBits_two_complement`).
   - `mulBit n k` and `mulMSB n : (Fin (2 * n) → Bool) → Bool`, symmetry, monotonicity, and
     odd-to-even LSB restriction (`liftEvenToOdd`, `liftEvenToOddEmb`, `mulMSB_liftEvenToOdd`).
2. **Constant-Multiplicand Collapse (Why Single-Vector Restriction Fails):**
   - Compiles any Boolean function `f : (Fin n → Bool) → Bool` into a canonical `IsReduced π G`
     and bounds `G.size ≤ 2 + ∑ k : Fin n, (essentialCofactors π f k).card` via
     `Bryant86CanonicityAndApplyCore.robdd_size_eq_sinks_add_sum_essential`.
   - For every fixed `n`-bit multiplicand `a`, `y ↦ mulMSB n (a, y)` collapses to a univariate
     threshold `T_a ≤ y` admitting reduced ROBDDs of size:
     - `≤ n + 2` under MSB-first ordering (`revOrder n`),
     - `≤ 2 * n + 2` under `interleavedOrder n` (fixing `x = a`),
     - `≤ n * (n + 1) / 2 + 2` (`O(n²)`) under **every** variable ordering `π : Equiv.Perm (Fin n)`.
3. **Exact Reciprocal Division Threshold (`Claim 1`, `Claim 2`), `[BOLLIG08-E5]`, & Cubic Gap:**
   - Via the sum-of-cubes identity `(H + ℓ)(4H² - 4Hℓ + 4ℓ²) = 4H³ + 4ℓ³` for even `n = 2h`
     (`H = 2^{h - 1}`), proves the exact threshold equivalence
     `a * b ≥ 2^{4h - 1} ↔ b ≥ 2^{2h} - ℓ · 2^{h + 1} + 4ℓ² - ⌊4ℓ³ / (2^{h - 1} + ℓ)⌋`,
     yielding `Claim 1` (`ℓ ≤ 2^{h / 3 - 1}`) and `Claim 2` (`1 ≤ ℓ < 2^{h / 2 - 1}`).
   - Explicitly refutes applying the even-`n` `+ 4ℓ²` formula to odd `n` (`[BOLLIG08-E5]`,
     witnessed at `n = 25, h = 12, ℓ = 3`: exact threshold `33529874 ≠ 33529892`).
   - Proves the analytic-number-theory-free cubic gap
     `4 * (ℓ - 1) ^ 2 < bolligLowOffset h ℓ < 2 ^ h` (`bollig08_cubic_gap_gt_prev_sq`) and strict
     monotonicity `bolligLowOffset_strictMono` for `1 ≤ ℓ ≤ 2 ^ (h / 2 - 1)`.
-/

set_option autoImplicit false

namespace PNP.Bollig08MultMSBInequalityCore

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem

/-! ## Section 1: Binary Valuation, Bit Extraction, & Carry-Free Two's Complement -/

/-- Little-endian natural-number value `∑_{i < n} b_i · 2^i` of an `n`-bit Boolean vector. -/
def natOfBits (n : Nat) (b : Fin n → Bool) : Nat :=
  ∑ i : Fin n, if b i then 2 ^ i.val else 0

/-- Little-endian `n`-bit binary representation `i ↦ Nat.testBit a i` of a natural number `a`. -/
def bitsOfNat (n a : Nat) : Fin n → Bool :=
  fun i => Nat.testBit a i.val

/-- Recurrence splitting `natOfBits (n + 1)` at its least significant bit `0`. -/
theorem natOfBits_succ (n : Nat) (b : Fin (n + 1) → Bool) :
    natOfBits (n + 1) b = (if b 0 then 1 else 0) + 2 * natOfBits n (fun i => b i.succ) := by
  unfold natOfBits
  rw [Fin.sum_univ_succ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i.succ <;> simp [hb, Nat.pow_succ, Nat.mul_comm]

/-- Recurrence splitting `natOfBits (n + 1)` at its most significant bit `Fin.last n`. -/
theorem natOfBits_succ_last (n : Nat) (b : Fin (n + 1) → Bool) :
    natOfBits (n + 1) b =
      natOfBits n (fun i => b i.castSucc) + (if b (Fin.last n) then 2 ^ n else 0) := by
  unfold natOfBits
  rw [Fin.sum_univ_castSucc]
  simp

/-- `natOfBits 0 b = 0`. -/
@[simp] theorem natOfBits_zero (b : Fin 0 → Bool) : natOfBits 0 b = 0 := by simp [natOfBits]
/-- Every `n`-bit binary vector has value strictly less than `2 ^ n`. -/
theorem natOfBits_lt (n : Nat) (b : Fin n → Bool) : natOfBits n b < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [natOfBits_succ, Nat.pow_succ]; have hlt := ih (fun i => b i.succ)
    cases b 0 <;> simp <;> omega
/-- Every `n`-bit binary vector has value at most `2 ^ n - 1`. -/
theorem natOfBits_le_pred_pow (n : Nat) (b : Fin n → Bool) : natOfBits n b ≤ 2 ^ n - 1 := by
  have h := natOfBits_lt n b; omega
/-- All-false bit vector evaluates to `0`. -/
@[simp] theorem natOfBits_false (n : Nat) : natOfBits n (fun _ => false) = 0 := by simp [natOfBits]
/-- All-true bit vector evaluates to `2 ^ n - 1`. -/
theorem natOfBits_true (n : Nat) : natOfBits n (fun _ => true) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [natOfBits_succ, ih, Nat.pow_succ]; have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [↓reduceIte]; omega
/-- Bitwise monotonicity of `natOfBits`. -/
theorem natOfBits_mono {n : Nat} {b₁ b₂ : Fin n → Bool}
    (hle : ∀ i : Fin n, b₁ i = true → b₂ i = true) : natOfBits n b₁ ≤ natOfBits n b₂ := by
  unfold natOfBits; refine Finset.sum_le_sum fun i _ => ?_
  cases h1 : b₁ i with
  | false => simp
  | true => simp [hle i h1]

/-- Exact bit test of `natOfBits n b` at every bit index `k : Nat`. -/
theorem testBit_natOfBits (n : Nat) (b : Fin n → Bool) (k : Nat) :
    Nat.testBit (natOfBits n b) k = if h : k < n then b ⟨k, h⟩ else false := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [natOfBits_succ]
    cases k with
    | zero =>
      cases hb : b 0 <;> simp [Nat.testBit_zero, hb]
    | succ k' =>
      have hdiv : ((if b 0 then 1 else 0) + 2 * natOfBits n (fun i => b i.succ)) / 2 =
          natOfBits n (fun i => b i.succ) := by
        cases b 0
        · simp
        · simp; omega
      rw [Nat.testBit_succ, hdiv, ih (fun i => b i.succ) k']
      by_cases hk : k' < n
      · have hk1 : k' + 1 < n + 1 := by omega
        simp [hk, hk1]
      · have hk1 : ¬ (k' + 1 < n + 1) := by omega
        simp [hk, hk1]

/-- Round-trip: `natOfBits n (bitsOfNat n a) = a % 2 ^ n`. -/
theorem natOfBits_bitsOfNat_mod (n a : Nat) : natOfBits n (bitsOfNat n a) = a % 2 ^ n := by
  induction n generalizing a with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [natOfBits_succ]
    have htail : (fun i : Fin n => bitsOfNat (n + 1) a i.succ) = bitsOfNat n (a / 2) := by
      funext i
      simp [bitsOfNat, Nat.testBit_succ]
    rw [htail, ih (a / 2)]
    have h0 : bitsOfNat (n + 1) a 0 = decide (a % 2 = 1) := by
      simp [bitsOfNat, Nat.testBit_zero]
    rw [h0]
    have hdm1 : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
    have hdm2 : 2 ^ n * (a / 2 / 2 ^ n) + (a / 2) % 2 ^ n = a / 2 := Nat.div_add_mod (a / 2) (2 ^ n)
    have hlt1 : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hlt2 : (a / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (a / 2) (Nat.two_pow_pos n)
    have hlt : a % 2 + 2 * ((a / 2) % 2 ^ n) < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    have ha_eq : a = a % 2 + 2 * ((a / 2) % 2 ^ n) + 2 ^ (n + 1) * (a / 2 / 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]; omega
    have hmod : a % 2 ^ (n + 1) = a % 2 + 2 * ((a / 2) % 2 ^ n) := by
      conv_lhs => rw [ha_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    by_cases hodd : a % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte]; omega
    · have hev : a % 2 = 0 := by omega
      have hdec : decide (a % 2 = 1) = false := decide_eq_false (by omega)
      rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Round-trip for numbers `< 2 ^ n`: `natOfBits n (bitsOfNat n a) = a`. -/
theorem natOfBits_bitsOfNat {n a : Nat} (ha : a < 2 ^ n) : natOfBits n (bitsOfNat n a) = a := by
  rw [natOfBits_bitsOfNat_mod, Nat.mod_eq_of_lt ha]
/-- Injectivity of `natOfBits n`. -/
theorem natOfBits_injective (n : Nat) : Function.Injective (natOfBits n) := by
  intro b₁ b₂ heq; funext i
  have h1 := testBit_natOfBits n b₁ i.val; have h2 := testBit_natOfBits n b₂ i.val
  rw [heq] at h1; simp only [i.isLt, ↓reduceDIte] at h1 h2; exact h1.symm.trans h2

/-- Strict lexicographic comparison: if `b₁` and `b₂` agree on all bits above `p`, and
`b₁ p = false`, `b₂ p = true`, then `natOfBits n b₁ < natOfBits n b₂`. -/
theorem natOfBits_lt_of_highest_diff {n : Nat} {b₁ b₂ : Fin n → Bool} (p : Fin n)
    (hhi : ∀ i : Fin n, p.val < i.val → b₁ i = b₂ i)
    (hp1 : b₁ p = false) (hp2 : b₂ p = true) :
    natOfBits n b₁ < natOfBits n b₂ := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [natOfBits_succ_last, natOfBits_succ_last]
    by_cases hplast : p.val = n
    · have hp_eq : p = Fin.last n := Fin.ext hplast
      rw [hp_eq] at hp1 hp2
      simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hlt := natOfBits_lt n (fun i => b₁ i.castSucc)
      omega
    · have hplt : p.val < n := by omega
      have hlast_eq : b₁ (Fin.last n) = b₂ (Fin.last n) := hhi (Fin.last n) hplt
      rw [hlast_eq]
      have hrec := ih (b₁ := fun i => b₁ i.castSucc) (b₂ := fun i => b₂ i.castSucc)
        ⟨p.val, hplt⟩ (fun i hi => hhi i.castSucc hi) hp1 hp2
      omega

/-- Splitting `natOfBits (a + b)` into lower `a` bits and `2 ^ a *` upper `b` bits. -/
theorem natOfBits_add (a b : Nat) (f : Fin (a + b) → Bool) :
    natOfBits (a + b) f =
      natOfBits a (fun i => f ⟨i.val, by omega⟩) +
      2 ^ a * natOfBits b (fun i => f ⟨a + i.val, by omega⟩) := by
  unfold natOfBits
  rw [Finset.mul_sum]
  have hpart : (∑ i : Fin (a + b), if f i then 2 ^ i.val else 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (a + b) => i.val < a), if f i then 2 ^ i.val else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (a + b) => ¬ (i.val < a)), if f i then 2 ^ i.val else 0) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin (a + b)) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x _ y _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv)
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.sum_bij (fun (i : Fin (a + b)) hi => ⟨i.val - a, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy heq => by
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨a + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ (a + j.val < a) by omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi => by
        have hi' := (Finset.mem_filter.mp hi).2
        have hfin : (⟨a + (i.val - a), by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp only; omega)
        have hfv : f ⟨a + (i.val - a), by omega⟩ = f i := congrArg f hfin
        dsimp only
        rw [congrArg (fun x => if x = true then 2 ^ (i.val - a) else 0) hfv]
        cases f i
        · simp
        · simp [← Nat.pow_add, show a + (i.val - a) = i.val by omega])

/-- **Carry-Free Two's Complement with a Pinned Lowest `1`-Bit:**
If `b : Fin W → Bool` has `b j₀ = true` and `b j = false` for all `j < j₀`, then the flipped
vector `b'` (`false` below `j₀`, `true` at `j₀`, `!b j` above `j₀`) satisfies
`natOfBits W b + natOfBits W b' = 2 ^ W`. -/
theorem natOfBits_two_complement (W : Nat) (j₀ : Fin W) (b b' : Fin W → Bool)
    (hlo : ∀ j : Fin W, j.val < j₀.val → b j = false ∧ b' j = false)
    (hpiv : b j₀ = true ∧ b' j₀ = true)
    (hhi : ∀ j : Fin W, j₀.val < j.val → b' j = !b j) :
    natOfBits W b + natOfBits W b' = 2 ^ W := by
  unfold natOfBits
  rw [← Finset.sum_add_distrib]
  have hsum : ∀ k : Nat, k ≤ W →
      (∑ j : Fin W, if j.val < k then
        ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0) =
      if k ≤ j₀.val then 0 else 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hstep : (∑ j : Fin W, if j.val < k + 1 then
            ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0) =
          (∑ j : Fin W, if j.val < k then
            ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0) +
          ((if b ⟨k, hk_lt⟩ then 2 ^ k else 0) + (if b' ⟨k, hk_lt⟩ then 2 ^ k else 0)) := by
        let fk : Fin W := ⟨k, hk_lt⟩
        have hpt : ∀ j : Fin W,
            (if j.val < k + 1 then
              ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0) =
            (if j.val < k then
              ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0) +
            (if j = fk then
              ((if b fk then 2 ^ k else 0) + (if b' fk then 2 ^ k else 0)) else 0) := by
          intro j
          by_cases hjeq : j = fk
          · subst hjeq; simp [fk]
          · have hne : j.val ≠ k := fun h => hjeq (Fin.ext h)
            have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp [hjeq, hiff]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [fk]
      rw [hstep, ih (by omega)]
      by_cases hlt : k < j₀.val
      · have hle1 : k ≤ j₀.val := by omega
        have hle2 : k + 1 ≤ j₀.val := by omega
        have h0 := hlo ⟨k, hk_lt⟩ hlt
        simp [hle1, hle2, h0.1, h0.2]
      · by_cases heq : k = j₀.val
        · have hfk : (⟨k, hk_lt⟩ : Fin W) = j₀ := Fin.ext heq
          have hle1 : k ≤ j₀.val := by omega
          have hgt : ¬ (k + 1 ≤ j₀.val) := by omega
          rw [hfk]
          simp only [hle1, hgt, ↓reduceIte, hpiv.1, hpiv.2, Nat.zero_add, Nat.pow_succ]
          omega
        · have hgt1 : j₀.val < k := by omega
          have hnot1 : ¬ (k ≤ j₀.val) := by omega
          have hnot2 : ¬ (k + 1 ≤ j₀.val) := by omega
          have hflip := hhi ⟨k, hk_lt⟩ hgt1
          simp only [hnot1, hnot2, ↓reduceIte, hflip, Nat.pow_succ]
          cases b ⟨k, hk_lt⟩ <;> simp <;> omega
  have hfull := hsum W (Nat.le_refl W)
  have hW_gt : ¬ (W ≤ j₀.val) := by omega
  simp only [hW_gt, ↓reduceIte] at hfull
  calc ∑ j : Fin W, ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0))
      = ∑ j : Fin W, if j.val < W then
          ((if b j then 2 ^ j.val else 0) + (if b' j then 2 ^ j.val else 0)) else 0 := by
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    _ = 2 ^ W := hfull

/-! ## Section 2: `mulBit`, `mulMSB`, Symmetry, Monotonicity, & Embedding Cofactor Reduction -/

/-- Index of input bit `x_i` (`0 ≤ i < n`) inside `Fin (2 * n)`. -/
def xVar (n i : Nat) (hi : i < n) : Fin (2 * n) := ⟨i, by omega⟩
/-- Index of input bit `y_i` (`0 ≤ i < n`) inside `Fin (2 * n)`. -/
def yVar (n i : Nat) (hi : i < n) : Fin (2 * n) := ⟨n + i, by omega⟩
/-- The `n`-bit multiplicand `x` decoded from `z : Fin (2 * n) → Bool`. -/
def xVal (n : Nat) (z : Fin (2 * n) → Bool) : Nat := natOfBits n (fun i => z ⟨i.val, by omega⟩)
/-- The `n`-bit multiplicand `y` decoded from `z : Fin (2 * n) → Bool`. -/
def yVal (n : Nat) (z : Fin (2 * n) → Bool) : Nat := natOfBits n (fun i => z ⟨n + i.val, by omega⟩)
/-- Concatenates two `n`-bit vectors `x, y : Fin n → Bool` into `Fin (2 * n) → Bool`. -/
def joinXY {n : Nat} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else y ⟨j.val - n, by omega⟩
/-- `xVal n (joinXY x y) = natOfBits n x`. -/
@[simp] theorem xVal_joinXY {n : Nat} (x y : Fin n → Bool) :
    xVal n (joinXY x y) = natOfBits n x := by
  unfold xVal natOfBits; refine Finset.sum_congr rfl fun i _ => by simp [joinXY, i.isLt]
/-- Reindexing helper for `natOfBits` along equal bit-widths. -/
theorem natOfBits_cast {a b : Nat} (h : a = b) (f : Fin a → Bool) :
    natOfBits a f = natOfBits b (fun i => f ⟨i.val, by omega⟩) := by subst h; rfl
/-- `yVal n (joinXY x y) = natOfBits n y`. -/
@[simp] theorem yVal_joinXY {n : Nat} (x y : Fin n → Bool) :
    yVal n (joinXY x y) = natOfBits n y := by
  unfold yVal natOfBits; refine Finset.sum_congr rfl fun i _ => ?_
  have hge : ¬ (n + i.val < n) := by omega
  simp [joinXY, hge]
/-- Bit `k` (`MUL_{k,n}`) of the `2n`-bit integer product `xVal n z * yVal n z`. -/
def mulBit (n k : Nat) (z : Fin (2 * n) → Bool) : Bool := Nat.testBit (xVal n z * yVal n z) k
/-- The most significant bit `MUL_{2n-1,n}` of `n`-bit integer multiplication:
`true` iff `n ≥ 1` and `xVal n z * yVal n z ≥ 2 ^ (2 * n - 1)`. -/
def mulMSB (n : Nat) (z : Fin (2 * n) → Bool) : Bool :=
  if n = 0 then false else decide (2 ^ (2 * n - 1) ≤ xVal n z * yVal n z)

/-- For every `n ≥ 1`, `mulMSB n z` coincides exactly with `mulBit n (2 * n - 1) z`. -/
theorem mulMSB_eq_mulBit {n : Nat} (hn : 1 ≤ n) (z : Fin (2 * n) → Bool) :
    mulMSB n z = mulBit n (2 * n - 1) z := by
  have hx : xVal n z < 2 ^ n := natOfBits_lt n _
  have hy : yVal n z < 2 ^ n := natOfBits_lt n _
  have hprod : xVal n z * yVal n z < 2 ^ (2 * n) := by
    have h1 : xVal n z * yVal n z < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hx hy
    rwa [← Nat.pow_add, show n + n = 2 * n by omega] at h1
  have hpow : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv_lt : xVal n z * yVal n z / 2 ^ (2 * n - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  unfold mulMSB mulBit
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hge : 2 ^ (2 * n - 1) ≤ xVal n z * yVal n z
  · have hq : xVal n z * yVal n z / 2 ^ (2 * n - 1) = 1 := by
      have hge1 : 1 ≤ xVal n z * yVal n z / 2 ^ (2 * n - 1) :=
        Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by simpa using hge)
      omega
    simp [hge, hq]
  · have hq : xVal n z * yVal n z / 2 ^ (2 * n - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

/-- Swaps the two `n`-bit multiplicands `x` and `y`. -/
def swapXY {n : Nat} (z : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.val < n then z ⟨n + j.val, by omega⟩ else z ⟨j.val - n, by omega⟩
/-- Commutativity symmetry of `mulMSB`: swapping `x` and `y` leaves `mulMSB` unchanged. -/
theorem mulMSB_swapXY (n : Nat) (z : Fin (2 * n) → Bool) : mulMSB n (swapXY z) = mulMSB n z := by
  have hx : xVal n (swapXY z) = yVal n z := by
    unfold xVal yVal natOfBits; refine Finset.sum_congr rfl fun i _ => by simp [swapXY, i.isLt]
  have hy : yVal n (swapXY z) = xVal n z := by
    unfold xVal yVal natOfBits; refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ (n + i.val < n) := by omega
    have hfin : (⟨n + i.val - n, by omega⟩ : Fin (2 * n)) = ⟨i.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [swapXY, hge, ↓reduceDIte, hfin]
  unfold mulMSB; rw [hx, hy, Nat.mul_comm (yVal n z) (xVal n z)]
/-- Monotonicity of `mulMSB`: flipping any input bit from `false` to `true` can only turn `mulMSB`
from `false` to `true`. -/
theorem mulMSB_mono {n : Nat} {z₁ z₂ : Fin (2 * n) → Bool}
    (hle : ∀ j : Fin (2 * n), z₁ j = true → z₂ j = true) (h1 : mulMSB n z₁ = true) :
    mulMSB n z₂ = true := by
  unfold mulMSB at h1 ⊢
  by_cases hn0 : n = 0
  · simp [hn0] at h1
  · simp only [hn0, ↓reduceIte, decide_eq_true_eq] at h1 ⊢
    exact Nat.le_trans h1 (Nat.mul_le_mul (natOfBits_mono fun i hi => hle ⟨i.val, by omega⟩ hi)
      (natOfBits_mono fun i hi => hle ⟨n + i.val, by omega⟩ hi))

/-- Lifts a `2 * (2 * h)`-variable assignment for even `2 * h` into a `2 * (2 * h + 1)`-variable
assignment by pinning both least-significant bits `x_0 = y_0 = false` (`[BOLLIG08-E5]`). -/
def liftEvenToOdd (h : Nat) (z : Fin (2 * (2 * h)) → Bool) : Fin (2 * (2 * h + 1)) → Bool :=
  fun j =>
    if hj1 : j.val = 0 then false
    else if hj2 : j.val < 2 * h + 1 then z ⟨j.val - 1, by omega⟩
    else if hj3 : j.val = 2 * h + 1 then false
    else z ⟨2 * h + (j.val - (2 * h + 2)), by omega⟩

/-- Exact odd-to-even LSB restriction identity (`[BOLLIG08-E5]`): for every `h ≥ 1`, pinning
`x_0 = y_0 = false` reduces `mulMSB (2 * h + 1)` identically to `mulMSB (2 * h)`. -/
theorem mulMSB_liftEvenToOdd {h : Nat} (hh : 1 ≤ h) (z : Fin (2 * (2 * h)) → Bool) :
    mulMSB (2 * h + 1) (liftEvenToOdd h z) = mulMSB (2 * h) z := by
  have hx : xVal (2 * h + 1) (liftEvenToOdd h z) = 2 * xVal (2 * h) z := by
    unfold xVal
    rw [natOfBits_succ]
    have h0 : liftEvenToOdd h z ⟨(0 : Fin (2 * h + 1)).val, by omega⟩ = false := by
      simp [liftEvenToOdd]
    have htail : (fun i : Fin (2 * h) => liftEvenToOdd h z ⟨i.succ.val, by omega⟩) =
        (fun i : Fin (2 * h) => z ⟨i.val, by omega⟩) := by
      funext i
      have hne0 : i.succ.val ≠ 0 := by simp
      have hlt : i.succ.val < 2 * h + 1 := i.succ.isLt
      simp only [liftEvenToOdd, hne0, hlt, ↓reduceDIte]
      rfl
    rw [h0, htail]; simp
  have hy : yVal (2 * h + 1) (liftEvenToOdd h z) = 2 * yVal (2 * h) z := by
    unfold yVal
    rw [natOfBits_succ]
    have h0 : liftEvenToOdd h z ⟨2 * h + 1 + (0 : Fin (2 * h + 1)).val, by omega⟩ = false := by
      unfold liftEvenToOdd
      have h3 : 2 * h + 1 + (0 : Fin (2 * h + 1)).val = 2 * h + 1 := by simp
      have h1 : 2 * h + 1 ≠ 0 := by omega
      have h2 : ¬ (2 * h + 1 < 2 * h + 1) := by omega
      simp only [h3, h1, h2, ↓reduceDIte]
    have htail : (fun i : Fin (2 * h) => liftEvenToOdd h z ⟨2 * h + 1 + i.succ.val, by omega⟩) =
        (fun i : Fin (2 * h) => z ⟨2 * h + i.val, by omega⟩) := by
      funext i
      have h1 : 2 * h + 1 + i.succ.val ≠ 0 := by simp
      have h2 : ¬ (2 * h + 1 + i.succ.val < 2 * h + 1) := by omega
      have h3 : 2 * h + 1 + i.succ.val ≠ 2 * h + 1 := by simp
      simp only [liftEvenToOdd, h1, h2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp; omega)
    rw [h0, htail]; simp
  unfold mulMSB
  have h1 : 2 * h + 1 ≠ 0 := by omega
  have h2 : 2 * h ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte, hx, hy]
  have hpow : 2 ^ (2 * (2 * h + 1) - 1) = 4 * 2 ^ (2 * (2 * h) - 1) := by
    rw [show 2 * (2 * h + 1) - 1 = (2 * (2 * h) - 1) + 2 by omega, Nat.pow_add]
    ring
  rw [hpow, show 2 * xVal (2 * h) z * (2 * yVal (2 * h) z) =
      4 * (xVal (2 * h) z * yVal (2 * h) z) by ring]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Variable-embedding map corresponding to `liftEvenToOdd`: maps `x_i ↦ x_{i+1}`, `y_i ↦ y_{i+1}`. -/
def liftEvenToOddEmb (h : Nat) : Fin (2 * (2 * h)) ↪ Fin (2 * (2 * h + 1)) where
  toFun j :=
    if j.val < 2 * h then ⟨j.val + 1, by omega⟩
    else ⟨2 * h + 2 + (j.val - 2 * h), by omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    by_cases ha : a.val < 2 * h <;> by_cases hb : b.val < 2 * h <;>
      simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab <;> omega

/-- Embeds an `N₁`-variable assignment into `N₂` variables along `ι : Fin N₁ ↪ Fin N₂`,
fixing all coordinates outside `range ι` to `c`. -/
noncomputable def embedAssign {N₁ N₂ : Nat} (ι : Fin N₁ ↪ Fin N₂)
    (c : Fin N₂ → Bool) (z : Fin N₁ → Bool) : Fin N₂ → Bool := by
  classical
  exact fun j => if h : ∃ i : Fin N₁, ι i = j then z h.choose else c j

/-- `embedAssign` agrees with `z` on the image of `ι`. -/
theorem embedAssign_apply_emb {N₁ N₂ : Nat} (ι : Fin N₁ ↪ Fin N₂)
    (c : Fin N₂ → Bool) (z : Fin N₁ → Bool) (i : Fin N₁) :
    embedAssign ι c z (ι i) = z i := by
  classical
  have hex : ∃ i' : Fin N₁, ι i' = ι i := ⟨i, rfl⟩
  unfold embedAssign
  simp only [hex, ↓reduceDIte]
  exact congrArg z (ι.injective hex.choose_spec)

/-- `embedAssign` along `liftEvenToOddEmb h` with constant `false` equals `liftEvenToOdd h`. -/
theorem embedAssign_liftEvenToOddEmb (h : Nat) (z : Fin (2 * (2 * h)) → Bool) :
    embedAssign (liftEvenToOddEmb h) (fun _ => false) z = liftEvenToOdd h z := by
  classical
  funext j
  unfold embedAssign liftEvenToOdd
  have hemb_val : ∀ i : Fin (2 * (2 * h)),
      (liftEvenToOddEmb h i).val =
        if i.val < 2 * h then i.val + 1 else 2 * h + 2 + (i.val - 2 * h) := by
    intro i
    change (if i.val < 2 * h then (⟨i.val + 1, by omega⟩ : Fin (2 * (2 * h + 1)))
      else ⟨2 * h + 2 + (i.val - 2 * h), by omega⟩).val = _
    split_ifs <;> rfl
  by_cases hj1 : j.val = 0
  · simp only [hj1, ↓reduceDIte]
    have hno : ¬ ∃ i : Fin (2 * (2 * h)), liftEvenToOddEmb h i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      rw [hemb_val i] at hv
      split_ifs at hv <;> omega
    simp [hno]
  · by_cases hj2 : j.val < 2 * h + 1
    · simp only [hj1, hj2, ↓reduceDIte]
      let i0 : Fin (2 * (2 * h)) := ⟨j.val - 1, by omega⟩
      have hi0 : liftEvenToOddEmb h i0 = j := by
        apply Fin.ext; rw [hemb_val i0]; dsimp only [i0]
        have hlt : j.val - 1 < 2 * h := by omega
        simp only [hlt, ↓reduceIte]; omega
      have hex : ∃ i : Fin (2 * (2 * h)), liftEvenToOddEmb h i = j := ⟨i0, hi0⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg z ((liftEvenToOddEmb h).injective (hex.choose_spec.trans hi0.symm))
    · by_cases hj3 : j.val = 2 * h + 1
      · have hne0 : 2 * h + 1 ≠ 0 := by omega
        have hnlt : ¬ (2 * h + 1 < 2 * h + 1) := by omega
        simp only [hj3, hne0, hnlt, ↓reduceDIte]
        have hno : ¬ ∃ i : Fin (2 * (2 * h)), liftEvenToOddEmb h i = j := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          rw [hemb_val i] at hv
          split_ifs at hv <;> omega
        simp [hno]
      · simp only [hj1, hj2, hj3, ↓reduceDIte]
        let i0 : Fin (2 * (2 * h)) := ⟨2 * h + (j.val - (2 * h + 2)), by omega⟩
        have hi0 : liftEvenToOddEmb h i0 = j := by
          apply Fin.ext; rw [hemb_val i0]; dsimp only [i0]
          have hge : ¬ (2 * h + (j.val - (2 * h + 2)) < 2 * h) := by omega
          simp only [hge, ↓reduceIte]; omega
        have hex : ∃ i : Fin (2 * (2 * h)), liftEvenToOddEmb h i = j := ⟨i0, hi0⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg z ((liftEvenToOddEmb h).injective (hex.choose_spec.trans hi0.symm))

/-! ## Section 3: Constant-Multiplicand Threshold Collapse (Linear & Arbitrary-Order `O(n²)` ROBDDs) -/

/-- Exact integer ceiling-division threshold equivalence: for `a ≥ 1`,
`M ≤ a * y ↔ (M + a - 1) / a ≤ y`. -/
theorem mul_ge_iff_ceilDiv_le {a M y : Nat} (ha : 1 ≤ a) :
    M ≤ a * y ↔ (M + a - 1) / a ≤ y := by
  have hpos : 0 < a := by omega
  have hdm := Nat.div_add_mod (M + a - 1) a
  have hmod := Nat.mod_lt (M + a - 1) hpos
  constructor
  · intro hle
    have h1 : a * ((M + a - 1) / a) < a * (y + 1) := by rw [Nat.mul_succ]; omega
    have h2 : (M + a - 1) / a < y + 1 := Nat.lt_of_mul_lt_mul_left h1
    omega
  · intro hq
    have h1 : a * ((M + a - 1) / a) ≤ a * y := Nat.mul_le_mul_left a hq
    omega

/-- Univariate threshold function `y ↦ decide (T ≤ natOfBits n y)`. -/
def threshFn (n T : Nat) (y : Fin n → Bool) : Bool :=
  decide (T ≤ natOfBits n y)

/-- Fixing the left multiplicand `x` to `a < 2 ^ n` collapses `mulMSB n` to either constant `false`
(when `a = 0`) or the univariate threshold `threshFn n ((2^(2n-1) + a - 1) / a)`. -/
theorem mulMSB_const_left_eq_threshold {n a : Nat} (hn : 1 ≤ n) (ha : a < 2 ^ n)
    (y : Fin n → Bool) :
    mulMSB n (joinXY (bitsOfNat n a) y) =
      if a = 0 then false else threshFn n ((2 ^ (2 * n - 1) + a - 1) / a) y := by
  unfold mulMSB threshFn
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte, xVal_joinXY, yVal_joinXY, natOfBits_bitsOfNat ha]
  by_cases ha0 : a = 0
  · subst ha0
    have hpos : 0 < 2 ^ (2 * n - 1) := Nat.two_pow_pos _
    simp [show ¬ (2 ^ (2 * n - 1) ≤ 0) by omega]
  · simp only [ha0, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact mul_ge_iff_ceilDiv_le (by omega)

/-- Symbolic if-then-else `ite v G1 G0` built directly from `Bryant86` reduced `APPLY` primitives. -/
def bddIteVar {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) (G0 G1 : OBDD n) : OBDD n :=
  bddOr π (bddAnd π (bddNot π (OBDD.var n v)) G0) (bddAnd π (OBDD.var n v) G1)

/-- Recursive Shannon-expansion compiler constructing a canonical reduced `ROBDD` for any
Boolean function `f : (Fin n → Bool) → Bool` under arbitrary variable ordering `π`. -/
def compileROBDDRec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    (rem : Nat) → rem ≤ n → (Fin n → Bool) → OBDD n
  | 0, _, x => reduceOBDD π (OBDD.const n (f x))
  | rem + 1, hrem, x =>
    let v := π ⟨n - (rem + 1), by omega⟩
    let G0 := compileROBDDRec π f rem (by omega) (Function.update x v false)
    let G1 := compileROBDDRec π f rem (by omega) (Function.update x v true)
    bddIteVar π v G0 G1

/-- Canonical reduced `ROBDD` for any `f : (Fin n → Bool) → Bool` under `π : Equiv.Perm (Fin n)`. -/
def compileROBDD {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : OBDD n :=
  compileROBDDRec π f n (Nat.le_refl n) (fun _ => false)

/-- Specification of `compileROBDDRec`: always reduced and exact on assignments agreeing with `x`
on the first `n - rem` variables under `π`. -/
theorem compileROBDDRec_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    ∀ (rem : Nat) (hrem : rem ≤ n) (x : Fin n → Bool),
      IsReduced π (compileROBDDRec π f rem hrem x) ∧
      ∀ y : Fin n → Bool,
        (∀ j : Fin n, (π.symm j).val < n - rem → y j = x j) →
        evalOBDD (compileROBDDRec π f rem hrem x) y = f y
  | 0, _, x => by
    unfold compileROBDDRec
    refine ⟨reduceOBDD_isReduced (wellOrdered_const π _), fun y hy => ?_⟩
    rw [reduceOBDD_eval (wellOrdered_const π _), evalOBDD_const]
    have hxy : y = x := funext fun j => hy j (by have := (π.symm j).isLt; omega)
    rw [hxy]
  | rem + 1, hrem, x => by
    unfold compileROBDDRec bddIteVar bddOr bddAnd bddNot
    set v := π ⟨n - (rem + 1), by omega⟩
    have ih0 := compileROBDDRec_spec π f rem (by omega) (Function.update x v false)
    have ih1 := compileROBDDRec_spec π f rem (by omega) (Function.update x v true)
    have hvar : WellOrdered π (OBDD.var n v) := wellOrdered_var π v
    have hnot : IsReduced π (bddApply (fun a _ => !a) π (OBDD.var n v) (OBDD.const n false)) :=
      bddApply_isReduced _ π _ _ hvar (wellOrdered_const π false)
    have h0 : IsReduced π (bddApply (· && ·) π _ _) :=
      bddApply_isReduced _ π _ _ hnot.wellOrdered ih0.1.wellOrdered
    have h1 : IsReduced π (bddApply (· && ·) π _ _) :=
      bddApply_isReduced _ π _ _ hvar ih1.1.wellOrdered
    refine ⟨bddApply_isReduced _ π _ _ h0.wellOrdered h1.wellOrdered, fun y hy => ?_⟩
    rw [bddApply_eval _ π _ _ h0.wellOrdered h1.wellOrdered y,
        bddApply_eval _ π _ _ hnot.wellOrdered ih0.1.wellOrdered y,
        bddApply_eval _ π _ _ hvar ih1.1.wellOrdered y,
        bddApply_eval _ π _ _ hvar (wellOrdered_const π false) y,
        evalOBDD_var]
    have hagree : ∀ (b : Bool), y v = b →
        ∀ j : Fin n, (π.symm j).val < n - rem → y j = Function.update x v b j := by
      intro b hyb j hj
      by_cases hjv : j = v
      · subst hjv; simp [hyb]
      · rw [Function.update_of_ne hjv]
        have hne : (π.symm j).val ≠ n - (rem + 1) := by
          intro heq
          apply hjv
          have h1 : π.symm j = ⟨n - (rem + 1), by omega⟩ := Fin.ext heq
          simpa [v] using congrArg π h1
        exact hy j (by omega)
    cases hyv : y v
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
      exact ih0.2 y (hagree false hyv)
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
      exact ih1.2 y (hagree true hyv)

/-- Every reduced `ROBDD` has at most `2` terminal sinks (`false` and `true`). -/
theorem sinkNodes_card_le_two {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) : (sinkNodes G).card ≤ 2 := by
  classical
  let lbl : Fin G.size → Bool := fun u =>
    match G.nodes[u.val]? with
    | some (.sink b) => b
    | _ => false
  have hinj : Set.InjOn lbl (sinkNodes G) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hs : ∀ u : Fin G.size, u ∈ sinkNodes G → ∃ b, G.nodes[u.val]? = some (.sink b) := by
      intro u hu
      have hm := (Finset.mem_filter.mp hu).2
      cases hg : G.nodes[u.val]? with
      | none => simp [hg] at hm
      | some nd => cases nd with
        | sink b => exact ⟨b, rfl⟩
        | branch _ _ _ => simp [hg] at hm
    obtain ⟨b₁, hb1⟩ := hs u₁ hu₁
    obtain ⟨b₂, hb2⟩ := hs u₂ hu₂
    dsimp only [lbl] at heq
    rw [hb1, hb2] at heq
    subst heq
    rw [List.getElem?_eq_getElem u₁.isLt] at hb1
    rw [List.getElem?_eq_getElem u₂.isLt] at hb2
    injection hb1 with h1
    injection hb2 with h2
    exact Fin.ext (hred.noDuplicate u₁.val u₂.val u₁.isLt u₂.isLt (h1.trans h2.symm))
  calc (sinkNodes G).card
      = ((sinkNodes G).image lbl).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

/-- **Universal ROBDD Size Upper Bound from Essential Cofactor Counts:**
For every `f : (Fin n → Bool) → Bool` and every ordering `π : Equiv.Perm (Fin n)`, `compileROBDD π f`
is reduced, computes `f`, and has size at most `2 + ∑ k : Fin n, (essentialCofactors π f k).card`. -/
theorem compileROBDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    IsReduced π (compileROBDD π f) ∧
    (∀ x, evalOBDD (compileROBDD π f) x = f x) ∧
    (compileROBDD π f).size ≤ 2 + ∑ k : Fin n, (essentialCofactors π f k).card := by
  have hrec := compileROBDDRec_spec π f n (Nat.le_refl n) (fun _ => false)
  have hev : ∀ x, evalOBDD (compileROBDD π f) x = f x :=
    fun x => hrec.2 x (fun j hj => by omega)
  have hfn : evalOBDD (compileROBDD π f) = f := funext hev
  have hsize := robdd_size_eq_sinks_add_sum_essential (G := compileROBDD π f) hrec.1
  rw [hfn] at hsize
  have hsinks := sinkNodes_card_le_two (G := compileROBDD π f) hrec.1
  exact ⟨hrec.1, hev, by omega⟩

/-- Reversed (MSB-first) variable ordering `k ↦ n - 1 - k` on `Fin n`. -/
def revOrder (n : Nat) : Equiv.Perm (Fin n) where
  toFun k := ⟨n - 1 - k.val, by omega⟩
  invFun k := ⟨n - 1 - k.val, by omega⟩
  left_inv k := Fin.ext (by dsimp only; omega)
  right_inv k := Fin.ext (by dsimp only; omega)

/-- Under an arbitrary ordering `π : Equiv.Perm (Fin n)`, the highest bit index among
`{π 0, ..., π (k - 1)}` where prefix `α` differs from `T` uniquely determines the cofactor of
`threshFn n T` (giving `≤ k + 1` distinct cofactors at cut `k`). -/
theorem threshFn_allCofactors_card_le {n T : Nat} (hT : T < 2 ^ n)
    (π : Equiv.Perm (Fin n)) {k : Nat} (_hk : k ≤ n) :
    (allCofactors π (threshFn n T) k).card ≤ k + 1 := by
  classical
  -- Classify each prefix `α : Fin k → Bool` into `Option (Fin k)` via the highest bit `p : Fin n`
  -- among `{π 0, ..., π (k - 1)}` where `α` differs from `T`.
  let diffBits (α : Fin k → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i =>
      ∃ h : (π.symm i).val < k, α ⟨(π.symm i).val, h⟩ ≠ Nat.testBit T i.val
  let keyOf (α : Fin k → Bool) : Option (Fin k) :=
    if h : (diffBits α).Nonempty then
      have hp : (diffBits α).max' h ∈ diffBits α := Finset.max'_mem _ h
      some ⟨(π.symm ((diffBits α).max' h)).val, (Finset.mem_filter.mp hp).2.1⟩
    else none
  have hkey_eq : ∀ α₁ α₂ : Fin k → Bool, keyOf α₁ = keyOf α₂ →
      cofactor π (threshFn n T) k α₁ = cofactor π (threshFn n T) k α₂ := by
    intro α₁ α₂ hkeq
    funext x
    unfold cofactor threshFn
    have hTbits : natOfBits n (bitsOfNat n T) = T := natOfBits_bitsOfNat hT
    rw [← hTbits]
    set y₁ := patchPrefix π k α₁ x
    set y₂ := patchPrefix π k α₂ x
    have hsuf_eq : ∀ i : Fin n, k ≤ (π.symm i).val → y₁ i = y₂ i := by
      intro i hi
      simp [y₁, y₂, patchPrefix, show ¬ ((π.symm i).val < k) by omega]
    have hcmp_eq : (natOfBits n (bitsOfNat n T) ≤ natOfBits n y₁ ↔
        natOfBits n (bitsOfNat n T) ≤ natOfBits n y₂) := by
      by_cases h1 : (diffBits α₁).Nonempty
      · have h2 : (diffBits α₂).Nonempty := by
          by_contra h2n
          dsimp only [keyOf] at hkeq
          simp only [h1, h2n, ↓reduceDIte] at hkeq
          cases hkeq
        dsimp only [keyOf] at hkeq
        simp only [h1, h2, ↓reduceDIte] at hkeq
        injection hkeq with hreq
        set p := (diffBits α₁).max' h1
        have hp_eq : p = (diffBits α₂).max' h2 := by
          apply π.symm.injective
          have hv : (π.symm p).val = (π.symm ((diffBits α₂).max' h2)).val :=
            congrArg (Fin.val (n := k)) hreq
          exact Fin.ext hv
        have hp1_mem : p ∈ diffBits α₁ := Finset.max'_mem _ h1
        have hp2_mem : p ∈ diffBits α₂ := hp_eq ▸ Finset.max'_mem _ h2
        have hhi_y : ∀ i : Fin n, p.val < i.val → y₁ i = y₂ i := by
          intro i hi
          by_cases hlt : (π.symm i).val < k
          · have hnot1 : i ∉ diffBits α₁ := fun hm =>
              absurd hi (not_lt.mpr (Finset.le_max' (diffBits α₁) i hm))
            have hnot2 : i ∉ diffBits α₂ := fun hm =>
              absurd hi (not_lt.mpr (hp_eq ▸ Finset.le_max' (diffBits α₂) i hm))
            have he1 : α₁ ⟨(π.symm i).val, hlt⟩ = Nat.testBit T i.val := by
              by_contra hne
              exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
            have he2 : α₂ ⟨(π.symm i).val, hlt⟩ = Nat.testBit T i.val := by
              by_contra hne
              exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
            simp [y₁, y₂, patchPrefix, hlt, he1, he2]
          · exact hsuf_eq i (by omega)
        have hp_y1 : y₁ p = !Nat.testBit T p.val := by
          obtain ⟨hlt, hne⟩ := (Finset.mem_filter.mp hp1_mem).2
          simp only [y₁, patchPrefix, hlt, ↓reduceDIte]
          cases hα : α₁ ⟨(π.symm p).val, hlt⟩ <;> cases ht : Nat.testBit T p.val <;> simp_all
        have hp_y2 : y₂ p = !Nat.testBit T p.val := by
          obtain ⟨hlt, hne⟩ := (Finset.mem_filter.mp hp2_mem).2
          simp only [y₂, patchPrefix, hlt, ↓reduceDIte]
          cases hα : α₂ ⟨(π.symm p).val, hlt⟩ <;> cases ht : Nat.testBit T p.val <;> simp_all
        let hiDiff := Finset.univ.filter fun i : Fin n => p.val < i.val ∧ y₁ i ≠ bitsOfNat n T i
        by_cases hhd : hiDiff.Nonempty
        · let q := hiDiff.max' hhd
          have hq_mem : q ∈ hiDiff := Finset.max'_mem hiDiff hhd
          have hq_gt : p.val < q.val := (Finset.mem_filter.mp hq_mem).2.1
          have hq_ne1 : y₁ q ≠ bitsOfNat n T q := (Finset.mem_filter.mp hq_mem).2.2
          have hq_eq12 : y₁ q = y₂ q := hhi_y q hq_gt
          have habove1 : ∀ i : Fin n, q.val < i.val → y₁ i = bitsOfNat n T i := by
            intro i hi; by_contra hne
            exact absurd hi (not_lt.mpr (Finset.le_max' hiDiff i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hne⟩)))
          have habove2 : ∀ i : Fin n, q.val < i.val → y₂ i = bitsOfNat n T i :=
            fun i hi => (hhi_y i (by omega)).symm.trans (habove1 i hi)
          cases hyq : y₁ q
          · have htq : bitsOfNat n T q = true := by cases ht : bitsOfNat n T q <;> simp_all
            have hlt1 := natOfBits_lt_of_highest_diff q habove1 hyq htq
            have hlt2 := natOfBits_lt_of_highest_diff q habove2 (hq_eq12.symm.trans hyq) htq
            omega
          · have htq : bitsOfNat n T q = false := by cases ht : bitsOfNat n T q <;> simp_all
            have hlt1 := natOfBits_lt_of_highest_diff q (fun i hi => (habove1 i hi).symm) htq hyq
            have hlt2 := natOfBits_lt_of_highest_diff q (fun i hi => (habove2 i hi).symm) htq
              (hq_eq12.symm.trans hyq)
            omega
        · have hall_hi1 : ∀ i : Fin n, p.val < i.val → y₁ i = bitsOfNat n T i := by
            intro i hi; by_contra hne
            exact hhd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hne⟩⟩
          have hall_hi2 : ∀ i : Fin n, p.val < i.val → y₂ i = bitsOfNat n T i :=
            fun i hi => (hhi_y i hi).symm.trans (hall_hi1 i hi)
          cases ht : Nat.testBit T p.val
          · have ht' : bitsOfNat n T p = false := ht
            have hlt1 := natOfBits_lt_of_highest_diff p (fun i hi => (hall_hi1 i hi).symm) ht'
              (by simpa [ht] using hp_y1)
            have hlt2 := natOfBits_lt_of_highest_diff p (fun i hi => (hall_hi2 i hi).symm) ht'
              (by simpa [ht] using hp_y2)
            omega
          · have ht' : bitsOfNat n T p = true := ht
            have hlt1 := natOfBits_lt_of_highest_diff p hall_hi1 (by simpa [ht] using hp_y1) ht'
            have hlt2 := natOfBits_lt_of_highest_diff p hall_hi2 (by simpa [ht] using hp_y2) ht'
            omega
      · have h2 : ¬ (diffBits α₂).Nonempty := by
          intro h2e
          dsimp only [keyOf] at hkeq
          simp only [h1, h2e, ↓reduceDIte] at hkeq
          cases hkeq
        have hy_eq : y₁ = y₂ := by
          funext i
          by_cases hlt : (π.symm i).val < k
          · have h1q : α₁ ⟨(π.symm i).val, hlt⟩ = Nat.testBit T i.val := by
              by_contra hne
              exact h1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩⟩
            have h2q : α₂ ⟨(π.symm i).val, hlt⟩ = Nat.testBit T i.val := by
              by_contra hne
              exact h2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩⟩
            simp [y₁, y₂, patchPrefix, hlt, h1q, h2q]
          · exact hsuf_eq i (by omega)
        rw [hy_eq]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hcmp_eq)
  -- Since `cofactor` factors through `keyOf : (Fin k → Bool) → Option (Fin k)`, `card ≤ k + 1`.
  have hex_pref : ∀ g ∈ allCofactors π (threshFn n T) k,
      ∃ α : Fin k → Bool, cofactor π (threshFn n T) k α = g := by
    intro g hg; unfold allCofactors at hg; rw [Finset.mem_image] at hg
    obtain ⟨α, _, rfl⟩ := hg; exact ⟨α, rfl⟩
  choose prefOf hprefOf using hex_pref
  have hinj : Set.InjOn (fun x : {g // g ∈ allCofactors π (threshFn n T) k} => keyOf (prefOf x.1 x.2))
      (allCofactors π (threshFn n T) k).attach := by
    intro x _ y _ heq
    apply Subtype.ext
    rw [← hprefOf x.1 x.2, ← hprefOf y.1 y.2]
    exact hkey_eq _ _ heq
  calc (allCofactors π (threshFn n T) k).card
      = (allCofactors π (threshFn n T) k).attach.card := Finset.card_attach.symm
    _ = ((allCofactors π (threshFn n T) k).attach.image
          (fun x => keyOf (prefOf x.1 x.2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Option (Fin k))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k + 1 := by simp

/-- Closed-form triangular sum `∑ k : Fin n, (k.val + 1) = n * (n + 1) / 2`. -/
theorem sum_fin_succ_eq (n : Nat) : ∑ k : Fin n, (k.val + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h2e : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have heq : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    omega

/-- **Arbitrary-Order Quadratic ROBDD Upper Bound (`≤ n * (n + 1) / 2 + 2`, Bollig p. 4):**
For EVERY `n`, EVERY threshold `T`, and EVERY variable ordering `π : Equiv.Perm (Fin n)`,
`threshFn n T` has a reduced ROBDD under `π` of size `≤ n * (n + 1) / 2 + 2`. -/
theorem threshFn_arbitrary_order_robdd_size_le (n T : Nat) (π : Equiv.Perm (Fin n)) :
    ∃ G : OBDD n, IsReduced π G ∧
      (∀ y, evalOBDD G y = threshFn n T y) ∧ G.size ≤ n * (n + 1) / 2 + 2 := by
  by_cases hT : 2 ^ n ≤ T
  · refine ⟨reduceOBDD π (OBDD.const n false), reduceOBDD_isReduced (wellOrdered_const _ _),
      fun y => ?_, Nat.le_trans (reduceOBDD_size_le (wellOrdered_const _ _)) (by simp)⟩
    rw [reduceOBDD_eval (wellOrdered_const _ _), evalOBDD_const]
    unfold threshFn; have := natOfBits_lt n y; symm; exact decide_eq_false (by omega)
  · have hTlt : T < 2 ^ n := by omega
    obtain ⟨hred, hev, hsize⟩ := compileROBDD_spec π (threshFn n T)
    refine ⟨compileROBDD π (threshFn n T), hred, hev, ?_⟩
    have hsum : ∑ k : Fin n, (essentialCofactors π (threshFn n T) k).card ≤ n * (n + 1) / 2 := by
      have h1 : ∑ k : Fin n, (essentialCofactors π (threshFn n T) k).card ≤
          ∑ k : Fin n, (k.val + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        classical
        have hsub : (essentialCofactors π (threshFn n T) k).card ≤
            (allCofactors π (threshFn n T) k.val).card := Finset.card_filter_le _ _
        exact Nat.le_trans hsub (threshFn_allCofactors_card_le hTlt π (Nat.le_of_lt k.isLt))
      rw [sum_fin_succ_eq] at h1
      exact h1
    omega

/-- **Linear MSB-First ROBDD Upper Bound (`≤ n + 2`):**
Under `revOrder n`, at every cut `k : Fin n`, at most `1` cofactor of `threshFn n T` depends
essentially on `revOrder n k` (any prefix already differing from `T` is constant), giving a
reduced ROBDD of size `≤ n + 2`. -/
theorem threshFn_msb_robdd_size_le (n T : Nat) :
    ∃ G : OBDD n, IsReduced (revOrder n) G ∧
      (∀ y, evalOBDD G y = threshFn n T y) ∧ G.size ≤ n + 2 := by
  by_cases hT : 2 ^ n ≤ T
  · refine ⟨reduceOBDD (revOrder n) (OBDD.const n false),
      reduceOBDD_isReduced (wellOrdered_const _ _),
      fun y => ?_, Nat.le_trans (reduceOBDD_size_le (wellOrdered_const _ _)) (by simp)⟩
    rw [reduceOBDD_eval (wellOrdered_const _ _), evalOBDD_const]
    unfold threshFn; have := natOfBits_lt n y; symm; exact decide_eq_false (by omega)
  · have hTlt : T < 2 ^ n := by omega
    obtain ⟨hred, hev, hsize⟩ := compileROBDD_spec (revOrder n) (threshFn n T)
    refine ⟨compileROBDD (revOrder n) (threshFn n T), hred, hev, ?_⟩
    have hlev : ∀ k : Fin n, (essentialCofactors (revOrder n) (threshFn n T) k).card ≤ 1 := by
      intro k
      classical
      let αMatch : Fin k.val → Bool := fun r => Nat.testBit T (n - 1 - r.val)
      have hsub : essentialCofactors (revOrder n) (threshFn n T) k ⊆
          {cofactor (revOrder n) (threshFn n T) k.val αMatch} := by
        intro g hg
        simp only [essentialCofactors, Finset.mem_filter, allCofactors, Finset.mem_image,
          Finset.mem_univ, true_and] at hg
        obtain ⟨⟨α, rfl⟩, hdep⟩ := hg
        rw [Finset.mem_singleton]
        suffices hα : α = αMatch by rw [hα]
        by_contra hne
        -- If `α ≠ αMatch`, pick the smallest `r < k` (highest bit `n - 1 - r`) where `α r ≠ T_{n-1-r}`:
        -- then `cofactor ... α` is constant, contradicting `DependsOn`.
        let D := Finset.univ.filter fun r : Fin k.val => α r ≠ αMatch r
        have hD : D.Nonempty := by
          by_contra hempty
          apply hne; funext r; by_contra hnr
          exact hempty ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr⟩⟩
        let r₀ := D.min' hD
        have hr₀_mem : r₀ ∈ D := Finset.min'_mem D hD
        have hr₀_ne : α r₀ ≠ αMatch r₀ := (Finset.mem_filter.mp hr₀_mem).2
        let p : Fin n := ⟨n - 1 - r₀.val, by omega⟩
        have hconst : ∀ y : Fin n → Bool,
            cofactor (revOrder n) (threshFn n T) k.val α y = α r₀ := by
          intro y
          unfold cofactor threshFn
          rw [← natOfBits_bitsOfNat hTlt]
          have hhi : ∀ i : Fin n, p.val < i.val →
              patchPrefix (revOrder n) k.val α y i = bitsOfNat n T i := by
            intro i hi
            have hrk : ((revOrder n).symm i).val < r₀.val := by simp [revOrder, p] at hi ⊢; omega
            have hlt : ((revOrder n).symm i).val < k.val := Nat.lt_trans hrk r₀.isLt
            simp only [patchPrefix, hlt, ↓reduceDIte]
            let q : Fin k.val := ⟨((revOrder n).symm i).val, hlt⟩
            have hq_not : q ∉ D := fun hm => absurd hrk (not_lt.mpr (Finset.min'_le D q hm))
            have hq_eq : α q = αMatch q := by
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq_not
              exact hq_not
            rw [hq_eq]
            simp [αMatch, bitsOfNat, revOrder, q, show n - 1 - (n - 1 - i.val) = i.val by omega]
          have hp_val : patchPrefix (revOrder n) k.val α y p = α r₀ := by
            have hrp : ((revOrder n).symm p).val = r₀.val := by simp [revOrder, p]; omega
            have hlt : ((revOrder n).symm p).val < k.val := by rw [hrp]; exact r₀.isLt
            simp only [patchPrefix, hlt, ↓reduceDIte]
            congr 1; exact Fin.ext hrp
          cases hαr : α r₀
          · have hTp : bitsOfNat n T p = true := by
              cases ht : Nat.testBit T (n - 1 - r₀.val) <;> simp_all [αMatch, bitsOfNat, p]
            have hlt := natOfBits_lt_of_highest_diff p hhi (hp_val.trans hαr) hTp
            exact decide_eq_false (by omega)
          · have hTp : bitsOfNat n T p = false := by
              cases ht : Nat.testBit T (n - 1 - r₀.val) <;> simp_all [αMatch, bitsOfNat, p]
            have hlt := natOfBits_lt_of_highest_diff p (fun i hi => (hhi i hi).symm) hTp
              (hp_val.trans hαr)
            exact decide_eq_true (by omega)
        obtain ⟨x, hx⟩ := hdep
        rw [hconst, hconst] at hx
        exact hx rfl
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
    have hsum : ∑ k : Fin n, (essentialCofactors (revOrder n) (threshFn n T) k).card ≤ n := by
      calc ∑ k : Fin n, (essentialCofactors (revOrder n) (threshFn n T) k).card
          ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ => hlev k
        _ = n := by simp
    omega

/-- **Linear LSB-First & `interleavedOrder n` Constant-Multiplicand ROBDD Upper Bound (`≤ 2 * n + 2`):**
Under `interleavedOrder n`, fixing the left multiplicand `x = a` eliminates every `x_i`-variable
(`0` essential cofactors at even levels) and leaves at most `2` borrow cofactors at each `y_i`
(odd level), yielding a reduced ROBDD of size `≤ 2 * n + 2`. -/
theorem mulMSB_const_left_interleaved_robdd_size_le (n a : Nat) (ha : a < 2 ^ n) :
    ∃ G : OBDD (2 * n), IsReduced (interleavedOrder n) G ∧
      (∀ z, evalOBDD G z = mulMSB n (joinXY (bitsOfNat n a) (fun i => z ⟨n + i.val, by omega⟩))) ∧
      G.size ≤ 2 * n + 2 := by
  let f : (Fin (2 * n) → Bool) → Bool :=
    fun z => mulMSB n (joinXY (bitsOfNat n a) (fun i => z ⟨n + i.val, by omega⟩))
  obtain ⟨hred, hev, hsize⟩ := compileROBDD_spec (interleavedOrder n) f
  refine ⟨compileROBDD (interleavedOrder n) f, hred, hev, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simpa using hsize
  · by_cases ha0 : a = 0
    · have hf_false : ∀ z, f z = false := fun z => by
        dsimp [f]; rw [mulMSB_const_left_eq_threshold (by omega) ha]; simp [ha0]
      have h0 : ∀ k : Fin (2 * n), (essentialCofactors (interleavedOrder n) f k).card = 0 := by
        intro k
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro g hg
        simp only [essentialCofactors, Finset.mem_filter, allCofactors, Finset.mem_image,
          Finset.mem_univ, true_and] at hg
        obtain ⟨⟨α, rfl⟩, ⟨x, hx⟩⟩ := hg
        simp [cofactor, hf_false] at hx
      simp only [h0, Finset.sum_const_zero, Nat.add_zero] at hsize
      omega
    · set T := (2 ^ (2 * n - 1) + a - 1) / a
      have hf_eq : ∀ z, f z = threshFn n T (fun i => z ⟨n + i.val, by omega⟩) := fun z => by
        dsimp [f]; rw [mulMSB_const_left_eq_threshold (by omega) ha]; simp [ha0, T]
      -- Even levels `2*i` test `x_i` (`f` doesn't depend on `x_i`, so `0` essential cofactors);
      -- odd levels `2*i + 1` test `y_i` (`allCofactors` has `≤ 2` borrow states).
      have hcard_k : ∀ k : Fin (2 * n),
          (essentialCofactors (interleavedOrder n) f k).card ≤ if k.val % 2 = 0 then 0 else 2 := by
        intro k
        by_cases hev_k : k.val % 2 = 0
        · simp only [hev_k, ↓reduceIte, Nat.le_zero]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro g hg
          simp only [essentialCofactors, Finset.mem_filter, allCofactors, Finset.mem_image,
            Finset.mem_univ, true_and] at hg
          obtain ⟨⟨α, rfl⟩, ⟨x, hx⟩⟩ := hg
          have hv : (interleavedOrder n k).val < n := by
            simp [interleavedOrder, hev_k]; omega
          have hsame : ∀ b : Bool,
              f (patchPrefix (interleavedOrder n) k.val α (Function.update x (interleavedOrder n k) b)) =
              f (patchPrefix (interleavedOrder n) k.val α x) := by
            intro b
            rw [hf_eq, hf_eq]
            congr 1; funext i
            unfold patchPrefix
            by_cases hlt : ((interleavedOrder n).symm ⟨n + i.val, by omega⟩).val < k.val
            · simp only [hlt, ↓reduceDIte]
            · simp only [hlt, ↓reduceDIte]
              have hne : (⟨n + i.val, by omega⟩ : Fin (2 * n)) ≠ interleavedOrder n k := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              simp [Function.update, hne]
          unfold cofactor at hx
          rw [hsame false, hsame true] at hx
          exact hx rfl
        · simp only [hev_k, ↓reduceIte]
          classical
          let m := k.val / 2
          have hm : m < n := by omega
          -- Classify `α : Fin k.val → Bool` by a single `Bool`: `T % 2^m ≤ low_m(α)`!
          let lowVal (α : Fin k.val → Bool) : Nat :=
            natOfBits m (fun i => α ⟨2 * i.val + 1, by omega⟩)
          let key (α : Fin k.val → Bool) : Bool := decide (T % 2 ^ m ≤ lowVal α)
          have hkey_eq : ∀ α₁ α₂ : Fin k.val → Bool, key α₁ = key α₂ →
              cofactor (interleavedOrder n) f k.val α₁ = cofactor (interleavedOrder n) f k.val α₂ := by
            intro α₁ α₂ hkeq
            funext x
            unfold cofactor
            rw [hf_eq, hf_eq]
            unfold threshFn
            have hdecomp : ∀ (α : Fin k.val → Bool),
                natOfBits n (fun i => patchPrefix (interleavedOrder n) k.val α x ⟨n + i.val, by omega⟩) =
                lowVal α + 2 ^ m * natOfBits (n - m) (fun i => x ⟨n + (m + i.val), by omega⟩) := by
              intro α
              have hadd : n = m + (n - m) := by omega
              rw [natOfBits_cast hadd, natOfBits_add]
              congr 1
              · unfold lowVal natOfBits
                refine Finset.sum_congr rfl fun i _ => ?_
                have hrk : ((interleavedOrder n).symm ⟨n + i.val, by omega⟩).val = 2 * i.val + 1 :=
                  interleavedOrder_symm_y n ⟨i.val, by omega⟩
                have hlt : ((interleavedOrder n).symm ⟨n + i.val, by omega⟩).val < k.val := by omega
                have hpt : patchPrefix (interleavedOrder n) k.val α x ⟨n + i.val, by omega⟩ =
                    α ⟨2 * i.val + 1, by omega⟩ := by
                  simp only [patchPrefix, hlt, ↓reduceDIte]
                  congr 1; exact Fin.ext hrk
                exact congrArg (fun b => if b = true then 2 ^ i.val else 0) hpt
              · congr 1; unfold natOfBits
                refine Finset.sum_congr rfl fun i _ => ?_
                have hrk : ((interleavedOrder n).symm ⟨n + (m + i.val), by omega⟩).val =
                    2 * (m + i.val) + 1 :=
                  interleavedOrder_symm_y n ⟨m + i.val, by omega⟩
                have hge : ¬ (((interleavedOrder n).symm ⟨n + (m + i.val), by omega⟩).val < k.val) := by
                  omega
                simp [patchPrefix, hge]
            rw [hdecomp α₁, hdecomp α₂]
            have hTdm : T = T % 2 ^ m + 2 ^ m * (T / 2 ^ m) := by
              have := Nat.div_add_mod T (2 ^ m); omega
            have hlt1 : lowVal α₁ < 2 ^ m := natOfBits_lt m _
            have hlt2 : lowVal α₂ < 2 ^ m := natOfBits_lt m _
            have hmodlt : T % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
            set hiX := natOfBits (n - m) (fun i => x ⟨n + (m + i.val), by omega⟩)
            have hiff : ∀ lo : Nat, lo < 2 ^ m →
                (T ≤ lo + 2 ^ m * hiX ↔
                  (T / 2 ^ m < hiX ∨ (T / 2 ^ m = hiX ∧ T % 2 ^ m ≤ lo))) := by
              intro lo hlo
              constructor
              · intro hle
                by_cases hgt : T / 2 ^ m < hiX
                · exact Or.inl hgt
                · by_cases heq : T / 2 ^ m = hiX
                  · rw [heq] at hTdm; exact Or.inr ⟨heq, by omega⟩
                  · have : hiX + 1 ≤ T / 2 ^ m := by omega
                    have : 2 ^ m * (hiX + 1) ≤ 2 ^ m * (T / 2 ^ m) := Nat.mul_le_mul_left _ this
                    rw [Nat.mul_succ] at this; omega
              · rintro (hgt | ⟨heq, hlo_ge⟩)
                · have : T / 2 ^ m + 1 ≤ hiX := by omega
                  have : 2 ^ m * (T / 2 ^ m + 1) ≤ 2 ^ m * hiX := Nat.mul_le_mul_left _ this
                  rw [Nat.mul_succ] at this; omega
                · rw [heq] at hTdm; omega
            have hkey_iff : T % 2 ^ m ≤ lowVal α₁ ↔ T % 2 ^ m ≤ lowVal α₂ := by
              have := congrArg (· = true) hkeq
              simpa [key, decide_eq_true_eq] using this
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            rw [hiff (lowVal α₁) hlt1, hiff (lowVal α₂) hlt2, hkey_iff]
          have hsub : (essentialCofactors (interleavedOrder n) f k).card ≤
              (allCofactors (interleavedOrder n) f k.val).card := Finset.card_filter_le _ _
          have hex_pref : ∀ g ∈ allCofactors (interleavedOrder n) f k.val,
              ∃ α : Fin k.val → Bool, cofactor (interleavedOrder n) f k.val α = g := by
            intro g hg; unfold allCofactors at hg; rw [Finset.mem_image] at hg
            obtain ⟨α, _, rfl⟩ := hg; exact ⟨α, rfl⟩
          choose prefOf hprefOf using hex_pref
          have hinj : Set.InjOn
              (fun x : {g // g ∈ allCofactors (interleavedOrder n) f k.val} => key (prefOf x.1 x.2))
              (allCofactors (interleavedOrder n) f k.val).attach := by
            intro x _ y _ heq
            apply Subtype.ext; rw [← hprefOf x.1 x.2, ← hprefOf y.1 y.2]; exact hkey_eq _ _ heq
          have h2 : (allCofactors (interleavedOrder n) f k.val).card ≤ 2 := by
            calc (allCofactors (interleavedOrder n) f k.val).card
                = (allCofactors (interleavedOrder n) f k.val).attach.card := Finset.card_attach.symm
              _ = ((allCofactors (interleavedOrder n) f k.val).attach.image
                    (fun x => key (prefOf x.1 x.2))).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
              _ = 2 := by decide
          exact Nat.le_trans hsub h2
      have hsum : ∑ k : Fin (2 * n), (essentialCofactors (interleavedOrder n) f k).card ≤ 2 * n := by
        calc ∑ k : Fin (2 * n), (essentialCofactors (interleavedOrder n) f k).card
            ≤ ∑ k : Fin (2 * n), (if k.val % 2 = 0 then 0 else 2) :=
              Finset.sum_le_sum fun k _ => hcard_k k
          _ = 2 * n := by
            have hpair : ∀ m : Nat, ∑ k : Fin (2 * m), (if k.val % 2 = 0 then 0 else 2) = 2 * m := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Fin.sum_univ_castSucc,
                    Fin.sum_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.val_last]
                have h1 : (2 * m) % 2 = 0 := by omega
                have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
                simp only [h1, h2, ↓reduceIte, ih]
            exact hpair n
      omega

/-- **Constant-Multiplicand Arbitrary-Order Quadratic Collapse (`O(n²)`):**
Fixing the left multiplicand `x = a` collapses `mulMSB n` to a reduced ROBDD of size
`≤ n * (n + 1) / 2 + 2` under **every** variable ordering `π : Equiv.Perm (Fin n)`, formally
explaining why single-multiplicand restriction cannot prove exponential OBDD lower bounds for
`mulMSB n`. -/
theorem mulMSB_const_left_arbitrary_order_robdd_size_le (n a : Nat) (ha : a < 2 ^ n)
    (π : Equiv.Perm (Fin n)) :
    ∃ G : OBDD n, IsReduced π G ∧
      (∀ y, evalOBDD G y = mulMSB n (joinXY (bitsOfNat n a) y)) ∧
      G.size ≤ n * (n + 1) / 2 + 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨reduceOBDD π (OBDD.const 0 false), reduceOBDD_isReduced (wellOrdered_const _ _),
      fun y => by rw [reduceOBDD_eval (wellOrdered_const _ _), evalOBDD_const]; simp [mulMSB],
      Nat.le_trans (reduceOBDD_size_le (wellOrdered_const _ _)) (by simp)⟩
  · by_cases ha0 : a = 0
    · refine ⟨reduceOBDD π (OBDD.const n false), reduceOBDD_isReduced (wellOrdered_const _ _),
        fun y => by
          rw [reduceOBDD_eval (wellOrdered_const _ _), evalOBDD_const,
              mulMSB_const_left_eq_threshold (by omega) ha]; simp [ha0],
        Nat.le_trans (reduceOBDD_size_le (wellOrdered_const _ _)) (by simp)⟩
    · obtain ⟨G, hred, hev, hsize⟩ :=
        threshFn_arbitrary_order_robdd_size_le n ((2 ^ (2 * n - 1) + a - 1) / a) π
      refine ⟨G, hred, fun y => ?_, hsize⟩
      rw [hev, mulMSB_const_left_eq_threshold (by omega) ha]; simp [ha0]

/-! ## Section 4: Reciprocal Division Threshold (`Claim 1`, `Claim 2`) & `[BOLLIG08-E5]` -/

/-- Bollig's exact reciprocal division threshold for even bit-width `n = 2 * h` and
`a = 2 ^ (2 * h - 1) + ℓ * 2 ^ h`:
`2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)`. -/
def bolligThreshold (h ℓ : Nat) : Nat :=
  2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)

/-- Low-half offset `4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)` of `bolligThreshold h ℓ`. -/
def bolligLowOffset (h ℓ : Nat) : Nat :=
  4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)

/-- **Exact Reciprocal Division Threshold Equivalence (Even `n = 2 * h`):**
For every `h ≥ 1`, `ℓ ≤ 2 ^ (h - 1)`, and `b : Nat`,
`(2 ^ (2 * h - 1) + ℓ * 2 ^ h) * b ≥ 2 ^ (4 * h - 1) ↔ bolligThreshold h ℓ ≤ b`. -/
theorem bollig_reciprocal_threshold_iff {h ℓ : Nat} (hh : 1 ≤ h) (hℓ : ℓ ≤ 2 ^ (h - 1)) (b : Nat) :
    2 ^ (4 * h - 1) ≤ (2 ^ (2 * h - 1) + ℓ * 2 ^ h) * b ↔ bolligThreshold h ℓ ≤ b := by
  set H := 2 ^ (h - 1)
  have hH_pos : 1 ≤ H := Nat.one_le_two_pow
  have h2h : 2 ^ h = 2 * H := by
    rw [show h = (h - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2h1 : 2 ^ (h + 1) = 4 * H := by rw [Nat.pow_succ, h2h]; ring
  have h2_2h : 2 ^ (2 * h) = 4 * H ^ 2 := by
    rw [show 2 * h = h + h by omega, Nat.pow_add, h2h]; ring
  have h2_2h_1 : 2 ^ (2 * h - 1) = 2 * H ^ 2 := by
    rw [show 2 * h - 1 = (h - 1) + h by omega, Nat.pow_add, h2h]; ring
  have h2_4h_1 : 2 ^ (4 * h - 1) = 8 * H ^ 4 := by
    rw [show 4 * h - 1 = (2 * h - 1) + (2 * h) by omega, Nat.pow_add, h2_2h_1, h2_2h]; ring
  have ha_fac : 2 ^ (2 * h - 1) + ℓ * 2 ^ h = (H + ℓ) * (2 * H) := by rw [h2_2h_1, h2h]; ring
  have htarget_fac : 2 ^ (4 * h - 1) = (4 * H ^ 3) * (2 * H) := by rw [h2_4h_1]; ring
  have hcancel : 2 ^ (4 * h - 1) ≤ (2 ^ (2 * h - 1) + ℓ * 2 ^ h) * b ↔
      4 * H ^ 3 ≤ (H + ℓ) * b := by
    rw [ha_fac, htarget_fac, show (H + ℓ) * (2 * H) * b = (H + ℓ) * b * (2 * H) by ring]
    exact Nat.mul_le_mul_right_iff (by omega)
  rw [hcancel]
  have hsub1 : ℓ * 2 ^ (h + 1) ≤ 2 ^ (2 * h) := by
    rw [h2h1, h2_2h]; have := Nat.mul_le_mul_right H hℓ; nlinarith
  set B := 2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2
  have hB_eq : B + 4 * H * ℓ = 4 * H ^ 2 + 4 * ℓ ^ 2 := by
    dsimp [B]; rw [h2h1, h2_2h, show ℓ * (4 * H) = 4 * H * ℓ by ring] at hsub1 ⊢; omega
  have hsum_cubes : (H + ℓ) * B = 4 * H ^ 3 + 4 * ℓ ^ 3 := by
    have h1 := congrArg ((H + ℓ) * ·) hB_eq; linarith
  set q := (4 * ℓ ^ 3) / (H + ℓ)
  set r := (4 * ℓ ^ 3) % (H + ℓ)
  have hdm : (H + ℓ) * q + r = 4 * ℓ ^ 3 := Nat.div_add_mod (4 * ℓ ^ 3) (H + ℓ)
  have hr_lt : r < H + ℓ := Nat.mod_lt _ (by omega)
  have hq_le_4l2 : q ≤ 4 * ℓ ^ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm (H + ℓ) (4 * ℓ ^ 2)]
    have : 4 * ℓ ^ 3 ≤ 4 * ℓ ^ 2 * (H + ℓ) := by nlinarith
    omega
  have hq_le_B : q ≤ B := by dsimp [B]; omega
  have hprod_thresh : (H + ℓ) * (B - q) = 4 * H ^ 3 + r := by
    have h1 : (H + ℓ) * (B - q) + (H + ℓ) * q = (H + ℓ) * B := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le_B]
    omega
  change 4 * H ^ 3 ≤ (H + ℓ) * b ↔ B - q ≤ b
  constructor
  · intro hge
    by_contra hlt
    have hmul : (H + ℓ) * (b + 1) ≤ (H + ℓ) * (B - q) := Nat.mul_le_mul_left (H + ℓ) (by omega)
    rw [Nat.mul_succ, hprod_thresh] at hmul; omega
  · intro hle
    have hmul : (H + ℓ) * (B - q) ≤ (H + ℓ) * b := Nat.mul_le_mul_left (H + ℓ) hle
    rw [hprod_thresh] at hmul; omega

/-- **`Bollig08 Claim 1` (Even `n = 2 * h`):**
For `h ≥ 3` and `ℓ ≤ 2 ^ (h / 3 - 1)`, the cubic error term `(4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)`
vanishes identically, so
`2 ^ (4 * h - 1) ≤ (2 ^ (2 * h - 1) + ℓ * 2 ^ h) * b ↔ 2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2 ≤ b`. -/
theorem bollig08_claim1 {h ℓ : Nat} (hh : 3 ≤ h) (hℓ : ℓ ≤ 2 ^ (h / 3 - 1)) (b : Nat) :
    2 ^ (4 * h - 1) ≤ (2 ^ (2 * h - 1) + ℓ * 2 ^ h) * b ↔
      2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2 ≤ b := by
  have hℓ_le_H : ℓ ≤ 2 ^ (h - 1) :=
    Nat.le_trans hℓ (Nat.pow_le_pow_right (by omega) (by omega))
  have hq0 : (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ) = 0 := by
    apply Nat.div_eq_of_lt
    by_cases h0 : ℓ = 0
    · subst h0; simp
    · have hcub : ℓ ^ 3 ≤ (2 ^ (h / 3 - 1)) ^ 3 := Nat.pow_le_pow_left hℓ 3
      have hpow : 4 * (2 ^ (h / 3 - 1)) ^ 3 ≤ 2 ^ (h - 1) := by
        rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
  rw [bollig_reciprocal_threshold_iff (by omega) hℓ_le_H b]
  unfold bolligThreshold; rw [hq0, Nat.sub_zero]

/-- **`Bollig08 Claim 2` (Even `n = 2 * h`, Divisible-by-`2 ^ h` Threshold):**
For `h ≥ 2` and `1 ≤ ℓ < 2 ^ (h / 2 - 1)`, a multiple `k * 2 ^ h` satisfies
`(2 ^ (2 * h - 1) + ℓ * 2 ^ h) * (k * 2 ^ h) ≥ 2 ^ (4 * h - 1)` if and only if
`2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 2 ^ h ≤ k * 2 ^ h`. -/
theorem bollig08_claim2 {h ℓ : Nat} (hh : 2 ≤ h) (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : ℓ < 2 ^ (h / 2 - 1))
    (k : Nat) :
    2 ^ (4 * h - 1) ≤ (2 ^ (2 * h - 1) + ℓ * 2 ^ h) * (k * 2 ^ h) ↔
      2 ^ (2 * h) - ℓ * 2 ^ (h + 1) + 2 ^ h ≤ k * 2 ^ h := by
  have hℓ_le_H : ℓ ≤ 2 ^ (h - 1) :=
    Nat.le_trans (Nat.le_of_lt hℓ_lt) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [bollig_reciprocal_threshold_iff (by omega) hℓ_le_H (k * 2 ^ h)]
  have hq_lt : (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ) < 4 * ℓ ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hH_pos : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow; nlinarith
  have h4l2_lt : 4 * ℓ ^ 2 < 2 ^ h := by
    have hsq : ℓ ^ 2 < (2 ^ (h / 2 - 1)) ^ 2 := Nat.pow_lt_pow_left hℓ_lt (by omega)
    have hpow : 4 * (2 ^ (h / 2 - 1)) ^ 2 ≤ 2 ^ h := by
      rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hbase_eq : 2 ^ (2 * h) - ℓ * 2 ^ (h + 1) = (2 ^ h - 2 * ℓ) * 2 ^ h := by
    have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [show 2 * h = h + h by omega, Nat.pow_add]
    rw [h1, h2, Nat.sub_mul, show ℓ * (2 * 2 ^ h) = 2 * ℓ * 2 ^ h by ring]
  have hthresh_eq : bolligThreshold h ℓ =
      (2 ^ h - 2 * ℓ) * 2 ^ h + (4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)) := by
    unfold bolligThreshold; rw [hbase_eq]; omega
  rw [hthresh_eq, hbase_eq]
  set off := 4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ)
  have htarget_eq : (2 ^ h - 2 * ℓ) * 2 ^ h + 2 ^ h = (2 ^ h - 2 * ℓ + 1) * 2 ^ h := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [htarget_eq]
  constructor
  · intro hle
    have hk_gt : 2 ^ h - 2 * ℓ < k := by
      by_contra hkn
      have hkm : k * 2 ^ h ≤ (2 ^ h - 2 * ℓ) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
      omega
    exact Nat.mul_le_mul_right (2 ^ h) (by omega)
  · intro hle
    have hoff_le : off ≤ 4 * ℓ ^ 2 := Nat.sub_le _ _
    have h1 : (2 ^ h - 2 * ℓ) * 2 ^ h + off ≤ (2 ^ h - 2 * ℓ) * 2 ^ h + 2 ^ h := by omega
    rw [htarget_eq] at h1
    exact Nat.le_trans h1 hle

/-- **Erratum `[BOLLIG08-E5]` Refutation Witness (Odd `n = 25`):**
At odd `n = 25` (`h = 12, ℓ = 3`), `a = 2 ^ 24 + 3 * 2 ^ 12 = 16789504` yields exact threshold
`⌈2 ^ 49 / a⌉ = 33529874 = 2 ^ 25 - 3 * 2 ^ 13 + 2 * 3 ^ 2` (quadratic coefficient `2`, NOT `4`),
strictly contradicting the even-`n` formula `2 ^ 25 - 3 * 2 ^ 13 + 4 * 3 ^ 2 = 33529892`. -/
theorem bollig08_e5_odd_n_refutation :
    let n := 25
    let h := n / 2
    let ℓ := 3
    let a := 2 ^ (n - 1) + ℓ * 2 ^ h
    let bTrue := 33529874
    let bEvenFormula := 2 ^ n - ℓ * 2 ^ (h + 1) + 4 * ℓ ^ 2
    a = 16789504 ∧
    2 ^ (2 * n - 1) ≤ a * bTrue ∧
    a * (bTrue - 1) < 2 ^ (2 * n - 1) ∧
    bTrue = 2 ^ n - ℓ * 2 ^ (h + 1) + 2 * ℓ ^ 2 ∧
    bEvenFormula = 33529892 ∧
    bTrue < bEvenFormula := by
  decide

/-! ## Section 5: Sawitzki-Improving `2 ^ (n / 4 - 1)` LSB-First `interleavedOrder n` Lower Bound -/

/-- **Bollig Section 3 (p. 14) Cubic-Gap Inequality:**
For every `h ≥ 4` and `1 ≤ ℓ ≤ 2 ^ (h / 2 - 1)`,
`4 * (ℓ - 1) ^ 2 < bolligLowOffset h ℓ < 2 ^ h`. -/
theorem bollig08_cubic_gap_gt_prev_sq {h ℓ : Nat} (hh : 4 ≤ h) (hℓ_pos : 1 ≤ ℓ)
    (hℓ_le : ℓ ≤ 2 ^ (h / 2 - 1)) :
    4 * (ℓ - 1) ^ 2 < bolligLowOffset h ℓ ∧ bolligLowOffset h ℓ < 2 ^ h := by
  unfold bolligLowOffset
  have hHpos : 0 < 2 ^ (h - 1) := Nat.two_pow_pos _
  constructor
  · have hq_lt : (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ) < 8 * ℓ - 4 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hsq : ℓ ^ 2 ≤ 2 ^ (h - 2) := by
        calc ℓ ^ 2 ≤ (2 ^ (h / 2 - 1)) ^ 2 := Nat.pow_le_pow_left hℓ_le 2
          _ = 2 ^ (2 * (h / 2 - 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ (h - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2h : 2 ^ (h - 1) = 2 * 2 ^ (h - 2) := by
        conv_lhs => rw [show h - 1 = (h - 2) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsq_lt : ℓ ^ 2 < 2 ^ (h - 1) := by
        have hpos : 1 ≤ 2 ^ (h - 2) := Nat.one_le_two_pow; omega
      have hmul1 : 4 * ℓ ^ 3 < 4 * ℓ * 2 ^ (h - 1) := by
        calc 4 * ℓ ^ 3 = 4 * ℓ * ℓ ^ 2 := by ring
          _ < 4 * ℓ * 2 ^ (h - 1) := Nat.mul_lt_mul_of_pos_left hsq_lt (by omega)
      have hmul2 : 4 * ℓ * 2 ^ (h - 1) ≤ (8 * ℓ - 4) * 2 ^ (h - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul3 : (8 * ℓ - 4) * 2 ^ (h - 1) < (8 * ℓ - 4) * (2 ^ (h - 1) + ℓ) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    have hdiff : 4 * ℓ ^ 2 = 4 * (ℓ - 1) ^ 2 + (8 * ℓ - 4) := by
      cases ℓ with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring_nf; omega
    omega
  · have hsub_le : 4 * ℓ ^ 2 - (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ) ≤ 4 * ℓ ^ 2 := Nat.sub_le _ _
    by_cases hlt : ℓ < 2 ^ (h / 2 - 1)
    · have hsq : ℓ ^ 2 < (2 ^ (h / 2 - 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by omega)
      have hpow : 4 * (2 ^ (h / 2 - 1)) ^ 2 ≤ 2 ^ h := by
        rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h4l2 : 4 * ℓ ^ 2 < 2 ^ h := by nlinarith
      omega
    · have heq : ℓ = 2 ^ (h / 2 - 1) := by omega
      have h4l2_le : 4 * ℓ ^ 2 ≤ 2 ^ h := by
        rw [heq, ← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      by_cases hstrict : 4 * ℓ ^ 2 < 2 ^ h
      · omega
      · have h4eq : 4 * ℓ ^ 2 = 2 ^ h := by omega
        have hq_pos : 1 ≤ (4 * ℓ ^ 3) / (2 ^ (h - 1) + ℓ) := by
          rw [Nat.le_div_iff_mul_le (by omega), Nat.one_mul]
          have h2h : 2 ^ h = 2 * 2 ^ (h - 1) := by
            conv_lhs => rw [show h = (h - 1) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          have hℓ_ge2 : 2 ≤ ℓ := by
            rw [heq]
            have : 2 ^ 1 ≤ 2 ^ (h / 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            simpa using this
          have hcub : 4 * ℓ ^ 3 = ℓ * 2 ^ h := by rw [← h4eq]; ring
          have hℓ_le_H : ℓ ≤ 2 ^ (h - 1) := by
            rw [heq]; exact Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        have hpos_4l2 : 1 ≤ 4 * ℓ ^ 2 := by nlinarith
        omega

/-- Strict monotonicity of `bolligLowOffset h` on `1 ≤ ℓ ≤ 2 ^ (h / 2 - 1)`. -/
theorem bolligLowOffset_strictMono {h ℓ₁ ℓ₂ : Nat} (hh : 4 ≤ h)
    (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ 2 ^ (h / 2 - 1)) :
    bolligLowOffset h ℓ₁ < bolligLowOffset h ℓ₂ := by
  have hle1 : bolligLowOffset h ℓ₁ ≤ 4 * ℓ₁ ^ 2 := Nat.sub_le _ _
  have hsq : 4 * ℓ₁ ^ 2 ≤ 4 * (ℓ₂ - 1) ^ 2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hgap := (bollig08_cubic_gap_gt_prev_sq hh (by omega) h2).1
  omega

end PNP.Bollig08MultMSBInequalityCore
